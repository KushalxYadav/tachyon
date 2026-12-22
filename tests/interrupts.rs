//! The race proof (E4201) and `critical`, tested with real interrupts.
//!
//! Random programs share data between `main`, tasks and interrupt handlers.
//! Those that the compiler accepts run on an emulated Cortex-M4F, where a
//! timer fires after a random number of instructions and pends random
//! handlers, which nest according to the priorities in the generated header
//! macros. Every update keeps an invariant and is counted: a reader must never
//! see half of an update, and in the end none may be missing. The deepest use
//! of the stack must stay within the bound for the whole program (E4007).
//!
//! As a control, the same programs also run with masking switched off, where
//! many of them must fail.
//!
//! `INTERRUPT_CASES=N` sets the number of programs. Skipped without the
//! toolchain, unless `REQUIRE_ARM` is set.

use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

mod common;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }
}

/// A type of shared data: name, type, initial value, one update of `$`,
/// whether `$` is consistent, and how many updates `$` has seen.
type Kind = (&'static str, &'static str, &'static str, &'static str, &'static str, &'static str);

const KINDS: [Kind; 5] = [
    (
        "pack",
        "Pack",
        "Pack { n: 0, m: 0, w: 0, f: 0.0 }",
        "$.n = $.n + 1; $.m = $.m + 3; $.w = $.w + 1; $.f = $.f + 1.0;",
        "$.m == $.n * 3 && $.w == ($.n as i64) && $.f == ($.n as f64)",
        "$.w",
    ),
    (
        "ring",
        "RingBuf<i64, 4>",
        "RingBuf::new()",
        "{ let v = $.latest().unwrap_or(0) + 1; $.push(v); }",
        "$.latest().unwrap_or(0) == $.get(0).unwrap_or(1) + ($.len() as i64) - 1 \
         && $.get(1).unwrap_or($.get(0).unwrap_or(0) + 1) == $.get(0).unwrap_or(0) + 1",
        "$.latest().unwrap_or(0)",
    ),
    (
        "arr",
        "Array<i32, 5>",
        "[0; 5]",
        "for q in 0..5 { $[q] = $[q] + 1; }",
        "$[0] == $[1] && $[1] == $[2] && $[2] == $[3] && $[3] == $[4]",
        "($[4] as i64)",
    ),
    ("wide", "i64", "0", "$ = $ + 1;", "$ >= 0", "$"),
    ("opt", "Option<i64>", "None", "$ = Some($.unwrap_or(0) + 1);", "$.unwrap_or(1) > 0", "$.unwrap_or(0)"),
];

struct Gen<'a> {
    r: &'a mut Rng,
    /// The kind of each static `S0`, `S1`, ..
    statics: Vec<usize>,
    /// The lowest and highest context that uses each static.
    users: Vec<(usize, usize)>,
    /// Of 20 accesses to each static, how many are masked where that may be
    /// needed.
    care: Vec<u64>,
}

impl Gen<'_> {
    /// One access to `S<k>`, and the number of updates it makes.
    fn access(&mut self, k: usize) -> (String, u32) {
        let (name, ty, init, up, ok, _) = KINDS[self.statics[k]];
        let s = format!("S{}", k);
        match self.r.below(8) {
            0 => (format!("{} ", up.replace('$', &s)), 1),
            1 => (format!("up_{}(mut {}); ", name, s), 1),
            2 => (format!("up_s{}(); ", k), 1),
            3 => (format!("{} = next_{}({}); ", s, name, s), 1),
            4 => (format!("if !({}) {{ bad({}); }} ", ok.replace('$', &s), k), 0),
            5 => (format!("if !ok_{}({}) {{ bad({}); }} ", name, s, k), 0),
            6 => (format!("ok_s{}(); ", k), 0),
            // copied in a critical section, looked at outside
            _ => (
                format!(
                    "{{ let mut p: {} = {}; critical {{ p = {}; }} if !ok_{}(p) {{ bad({}); }} }} ",
                    ty, init, s, name, k
                ),
                0,
            ),
        }
    }

    /// The body of a context. `top` contexts mask less often.
    fn body(&mut self, ctx: usize, top: bool) -> String {
        let mut out = String::new();
        let mine: Vec<usize> =
            (0..self.statics.len()).filter(|k| (self.users[*k].0..=self.users[*k].1).contains(&ctx)).collect();
        for _ in 0..if mine.is_empty() { 0 } else { 1 + self.r.below(3) } {
            let k = self.r.pick(&mine);
            let (a, mut n) = self.access(k);
            let masked = self.r.below(20) < if top { 6 } else { self.care[k] };
            let mut s = match self.r.below(4) {
                _ if !masked => a,
                0 => {
                    let (b, m) = self.access(k);
                    n += m;
                    format!("critical {{ critical {{ {}}} {}}} ", b, a)
                }
                1 => {
                    n *= 3;
                    format!("critical {{ for i in 0..3 {{ {}}} }} ", a)
                }
                _ => format!("critical {{ {}}} ", a),
            };
            if self.r.below(4) == 0 {
                let times = self.r.pick(&[2, 20]);
                n *= times;
                s = format!("for j in 0..{} {{ {}}} ", times, s);
            }
            if n > 0 {
                s += &format!("C{}_{} = C{}_{} + {}; ", ctx, k, ctx, k, n);
            }
            out += &if self.r.below(4) == 0 { format!("if coin() {{ {}}} ", s) } else { s };
        }
        out
    }
}

/// An interrupt line: the C handler, and an expression for its NVIC priority.
type Line = (String, String);

fn gen_program(r: &mut Rng) -> (String, Vec<Line>) {
    let mut src = String::from(
        "struct Pack { n: i32, m: i32, w: i64, f: f64 }
@realtime @stack_max(64) @wcet_max(100) extern \"C\" fn bad(k: i32);
@realtime @stack_max(64) @wcet_max(100) extern \"C\" fn coin() -> bool;
@stack_max(64) extern \"C\" fn go() -> bool;\n",
    );
    for (name, ty, _, up, ok, _) in KINDS {
        src += &format!("@realtime fn up_{}(mut p: {}) {{ {} }}\n", name, ty, up.replace('$', "p"));
        src += &format!(
            "@realtime fn next_{n}(p: {t}) -> {t} {{ let mut q = p; up_{n}(mut q); return q; }}\n",
            n = name,
            t = ty
        );
        src += &format!("@realtime fn ok_{}(p: {}) -> bool {{ return {}; }}\n", name, ty, ok.replace('$', "p"));
    }
    let statics: Vec<usize> = (0..1 + r.below(3)).map(|_| r.below(KINDS.len() as u64) as usize).collect();
    for (k, &kind) in statics.iter().enumerate() {
        let (_, ty, init, up, ok, _) = KINDS[kind];
        let s = format!("S{}", k);
        src += &format!("static mut {}: {} = {};\n", s, ty, init);
        src += &format!("@realtime fn up_s{}() {{ {} }}\n", k, up.replace('$', &s));
        src += &format!("@realtime fn ok_s{}() {{ if !({}) {{ bad({}); }} }}\n", k, ok.replace('$', &s), k);
    }
    let tasks: Vec<u64> = (0..r.pick(&[0, 1, 2, 2])).map(|_| r.pick(&[10, 100, 500, 1000])).collect();
    let isrs: Vec<u64> = (0..1 + r.below(3)).map(|_| r.pick(&[1, 40, 120, 255])).collect();
    let top = isrs.iter().max().copied();
    let contexts = 1 + tasks.len() + isrs.len();
    let mut lines = Vec::new();
    let users = statics
        .iter()
        .map(|_| match r.below(3) {
            0 => (0, contexts - 1),
            // neighbours in the order of preemption
            _ => {
                let a = r.below(contexts as u64 - 1) as usize;
                (a, a + 1)
            }
        })
        .collect();
    let care = statics.iter().map(|_| r.pick(&[19, 14, 8])).collect();
    let mut g = Gen { r, statics, users, care };
    src += &format!("fn main() {{ while go() {{ {}}} }}\n", g.body(0, false));
    for (i, rate) in tasks.iter().enumerate() {
        src += &format!("@task(rate = {}[Hz]) fn task{}() {{ {}}}\n", rate, i, g.body(1 + i, false));
        lines.push((format!("ty_task{}", i), format!("250 - (int)TY_TASK_TASK{}_RATE_HZ / 10", i)));
    }
    for (i, prio) in isrs.iter().enumerate() {
        let body = g.body(1 + tasks.len() + i, Some(*prio) == top);
        src += &format!("@isr(priority = {}) fn isr{}() {{ {}}}\n", prio, i, body);
        lines.push((format!("ty_isr{}", i), format!("128 - (int)TY_ISR_ISR{}_PRIORITY / 2", i)));
    }
    let mut end = String::new();
    for (k, &kind) in g.statics.iter().enumerate() {
        let (_, _, _, _, ok, count) = KINDS[kind];
        let mut sum = Vec::new();
        for c in 0..contexts {
            src += &format!("static mut C{}_{}: i64 = 0;\n", c, k);
            sum.push(format!("C{}_{}", c, k));
        }
        let (s, sum) = (format!("S{}", k), sum.join(" + "));
        end += &format!("if !({}) {{ bad({}); }} ", ok.replace('$', &s), k);
        end += &format!("if {} != {} {{ bad({}); }} updates({}); ", count.replace('$', &s), sum, 10 + k, sum);
    }
    src += &format!("extern \"C\" fn updates(n: i64);\nfn finish() {{ critical {{ {}}} }}\n", end);
    (src, lines)
}

/// The platform: masking hooks, interrupt controller and timer.
fn harness(lines: &[Line], seed: usize) -> String {
    let mut s = String::from(common::CORTEX_M_RUNTIME);
    s += &format!(
        "
#define REG(a) (*(volatile uint32_t *)(a))
#define NVIC_MASK {}
static uint32_t seed = {}u, failed, nested, fired, total;
static volatile uint32_t ticks;
static uint32_t rnd(void) {{ seed = seed * 1664525u + 1013904223u; return seed >> 8; }}
/* Neither version is a compiler barrier: the generated fences have to be. */
#if NVIC_MASK
/* a port that disables the lines one by one, by plain device accesses */
uint32_t tyrt_irq_save(void) {{ uint32_t p = REG(0xE000E100);
#ifndef NO_MASK
    REG(0xE000E180) = 0xFFu;
#endif
    return p; }}
void tyrt_irq_restore(uint32_t p) {{ REG(0xE000E100) = p; }}
#else
uint32_t tyrt_irq_save(void) {{ uint32_t p; __asm volatile(\"mrs %0, primask\" : \"=r\"(p));
#ifndef NO_MASK
    __asm volatile(\"cpsid i\");
#endif
    return p; }}
void tyrt_irq_restore(uint32_t p) {{ __asm volatile(\"msr primask, %0\" :: \"r\"(p)); }}
#endif
void bad(int32_t k) {{ failed |= 1u << k; }}
/* now and then lets a handler start while its caller's frames are on the stack */
bool coin(void) {{ uint32_t n = rnd(); if (n % 8u == 0) REG(0xE000E200) = 1u << (n / 8u % {}u); return n & 0x1000u; }}
void updates(int64_t n) {{ total += (uint32_t)n; }}
bool go(void) {{ return ticks < 4000u; }}
",
        seed / 5 % 2,
        seed * 77 + 1,
        lines.len()
    );
    s += "static void tick(void) {\n    ticks++;\n    if (ticks >= 4000u) { REG(0xE000E010) = 0; return; }\n";
    // the exception that the timer interrupted is on the stack frame's xPSR,
    // so nesting shows as two or more active bits
    s += &format!("    if (REG(0xE000E300)) nested++;\n    REG(0xE000E200) = 1u << (rnd() % {}u);\n", lines.len());
    s +=
        "    fired++;\n    REG(0xE000E014) = 20u + rnd() % (rnd() % 4u ? 300u : 3000u);\n    REG(0xE000E018) = 0;\n}\n";
    let mut table: Vec<String> =
        ["&_estack", "Reset", "fault", "fault", "fault", "fault", "fault"].map(String::from).into();
    table.extend(["fault"; 8].map(String::from));
    table.push("tick".into());
    table.extend(lines.iter().map(|l| l.0.clone()));
    s += &format!("__attribute__((aligned(256))) void *const table[] = {{ {} }};\n", table.join(", "));
    s += "int main(void) {\n    REG(0xE000ED08) = (uint32_t)table;\n";
    for (i, (_, prio)) in lines.iter().enumerate() {
        s += &format!("    ((volatile uint8_t *)0xE000E400)[{i}] = (uint8_t)({prio});\n");
        s += &format!("    if (((volatile uint8_t *)0xE000E400)[{i}] != ({prio})) fault();\n");
    }
    s += "    /* paint the free stack; first measure what the timer's own handler needs */
    char *sp; __asm volatile(\"mov %0, sp\" : \"=r\"(sp));
    volatile uint32_t *top = (uint32_t *)sp - 1, *lo = top - 8192;
    for (volatile uint32_t *p = lo; p < top; p++) *p = 0xA5C35A3Cu;
    volatile float x = 1.0f;
    REG(0xE000E014) = 100u; REG(0xE000E018) = 0; REG(0xE000E010) = 7u;
    while (ticks < 50u) x = x * 1.5f;
    REG(0xE000E010) = 0;
    volatile uint32_t *p = lo;
    while (*p == 0xA5C35A3Cu) p++;
    uint32_t timer = (uint32_t)(sp - (char *)p);
    for (p = lo; p < top; p++) *p = 0xA5C35A3Cu;
    REG(0xE000E280) = 0xFFu; ticks = nested = fired = 0;
    REG(0xE000E100) = 0xFFu;\n    REG(0xE000E014) = 100u; REG(0xE000E018) = 0; REG(0xE000E010) = 7u;
    ty_main();
    __asm volatile(\"dsb\\nisb\");
    for (p = lo; *p == 0xA5C35A3Cu;) p++;
    uint32_t used = (uint32_t)(sp - (char *)p);
    ty_finish();
    num(failed); num(nested); num(fired); num(total); num(used); num(timer); put(\"\\n\");
    return 0;\n}\n";
    s
}

struct Outcome {
    failed: u64,
    nested: u64,
    updates: u64,
    /// Deepest use of the stack, and by the timer's handler alone.
    stack: u64,
    timer: u64,
}

fn run(dir: &std::path::Path, c: &str, opt: &str, mask: bool) -> Outcome {
    let mut flags = vec!["-std=gnu11", opt, "-w"];
    if !mask {
        flags.push("-DNO_MASK");
    }
    // one instruction takes 64 ns, one timer tick 40 ns
    let out = common::run_on_cortex_m(dir, c, &flags, &["-icount", "shift=6,sleep=off"]);
    let v: Vec<u64> = out.split_whitespace().map(|w| w.parse().unwrap_or_else(|_| panic!("{}\n{}", out, c))).collect();
    assert_eq!(v.len(), 6, "{}", out);
    Outcome { failed: v[0], nested: v[1], updates: v[3], stack: v[4], timer: v[5] }
}

#[derive(Default)]
struct Stats {
    programs: u64,
    refused: u64,
    nested: u64,
    updates: u64,
    masking: u64,
    caught: u64,
    /// Largest share of the proven stack that was used, in percent.
    stack: u64,
    bad: Vec<String>,
}

fn check(seed: usize, t: &mut Stats) {
    let mut r = Rng(0x1a7e_0001 + seed as u64 * 7919);
    let (src, lines, a) = loop {
        let (src, lines) = gen_program(&mut r);
        let a = analyze("t.ty", &src, &Options::default());
        if a.ok() {
            break (src, lines, a);
        }
        if let Some(d) = a.diags.items.iter().find(|d| d.code != "E4201") {
            panic!("unexpected {}: {}\n{}", d.code, d.message, src);
        }
        t.refused += 1;
    };
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false }) + &harness(&lines, seed);
    let dir = std::env::temp_dir().join(format!("tachyon-irq-{}-{}", std::process::id(), seed));
    std::fs::create_dir_all(&dir).unwrap();
    let opt = ["-O2", "-Os", "-O3", "-O1", "-O0"][seed % 5];
    let got = run(&dir, &c, opt, true);
    t.programs += 1;
    t.nested += got.nested;
    t.updates += got.updates;
    // the C compiler's -O0 is outside the frame model (SPEC §7.1)
    let bound = a.rt.as_ref().unwrap().program.as_ref().unwrap().total.unwrap();
    if opt != "-O0" {
        // one more word if the timer finds the stack unaligned
        let used = got.stack.saturating_sub(got.timer + 4);
        t.stack = t.stack.max(got.stack * 100 / (bound + got.timer + 4));
        if used > bound {
            t.bad.push(format!("seed {} {}: used {} B of stack, bound {}\n{}", seed, opt, used, bound, src));
        }
    }
    if got.failed != 0 {
        t.bad.push(format!("seed {} {}: failures {:#x}\n{}", seed, opt, got.failed, src));
    }
    let contexts = &src[src.find("fn main").unwrap()..src.find("fn finish").unwrap()];
    if contexts.contains("critical") {
        t.masking += 1;
        t.caught += u64::from(run(&dir, &c, opt, false).failed != 0);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn accepted_programs_have_no_races() {
    if !common::cortex_m_tools() {
        return;
    }
    let cases: usize = std::env::var("INTERRUPT_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
    let all: Vec<Stats> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4)
            .map(|w| {
                sc.spawn(move || {
                    let mut t = Stats::default();
                    (w..cases).step_by(4).for_each(|seed| check(seed, &mut t));
                    t
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let sum = |f: fn(&Stats) -> u64| all.iter().map(f).sum::<u64>();
    let (programs, masking, caught) = (sum(|t| t.programs), sum(|t| t.masking), sum(|t| t.caught));
    eprintln!(
        "{} programs ran ({} refused), {} updates, timer fired inside a handler {} times; without masking {} of {} fail; \
         closest to the stack bound: {}%",
        programs,
        sum(|t| t.refused),
        sum(|t| t.updates),
        sum(|t| t.nested),
        caught,
        masking,
        all.iter().map(|t| t.stack).max().unwrap()
    );
    let bad: Vec<&str> = all.iter().flat_map(|t| &t.bad).map(String::as_str).collect();
    assert!(bad.is_empty(), "{} programs broke a promise:\n{}", bad.len(), bad.join("\n"));
    assert!(caught * 4 > masking, "the test does not notice races: {} of {}", caught, masking);
}

/// Without `<stdatomic.h>` the port must supply the fence: a `critical` that
/// lets the C compiler move shared data out of it would be worse than none.
#[test]
fn a_missing_fence_is_an_error() {
    let a = analyze("t.ty", "static mut A: i32 = 0;\nfn main() { critical { A = A + 1; } }", &Options::default());
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false });
    let dir = std::env::temp_dir().join(format!("tachyon-fence-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("t.c");
    std::fs::write(&src, c).unwrap();
    let compiles = |flags: &[&str]| {
        let out = Command::new("cc").args(["-std=c11", "-fsyntax-only"]).args(flags).arg(&src).output().unwrap();
        out.status.success()
    };
    assert!(compiles(&[]));
    assert!(!compiles(&["-D__STDC_NO_ATOMICS__"]));
    assert!(compiles(&["-D__STDC_NO_ATOMICS__", "-DTYRT_FENCE()=__asm__ volatile(\"\" ::: \"memory\")"]));
    let _ = std::fs::remove_dir_all(&dir);
}

/// Every level is preempted by the next inside its deepest call, with
/// floating-point state to save: close to the worst case that E4007 assumes.
#[test]
fn the_program_stack_bound_covers_full_nesting() {
    if !common::cortex_m_tools() {
        return;
    }
    let src = "@realtime @stack_max(16) extern \"C\" fn next(x: f32);
fn main() { next(1.0); }
@task(rate = 10[Hz]) fn t0() { next(2.0); }
@task(rate = 100[Hz]) fn t1() { next(3.0); }
@isr(priority = 1) fn i0() { next(4.0); }
@isr(priority = 2) fn i1() { next(5.0); }
@isr(priority = 9) fn i2() { next(6.0); }";
    let a = analyze("t.ty", src, &Options::default());
    let bound = a.rt.as_ref().unwrap().program.as_ref().unwrap().total.unwrap();
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false })
        + common::CORTEX_M_RUNTIME
        + "
#define REG(a) (*(volatile uint32_t *)(a))
static volatile uint32_t level;
static volatile float sum;
__attribute__((noinline)) void next(float x) {
    sum += x;
    uint32_t l = level++;
    if (l < 5) REG(0xE000E200) = 1u << l;
    __asm volatile(\"dsb\\nisb\" ::: \"memory\");
}
__attribute__((aligned(256))) void *const table[] = { &_estack, Reset, fault, fault, fault, fault, fault, fault,
    fault, fault, fault, fault, fault, fault, fault, fault, ty_t0, ty_t1, ty_i0, ty_i1, ty_i2 };
int main(void) {
    REG(0xE000ED08) = (uint32_t)table;
    for (int i = 0; i < 5; i++) ((volatile uint8_t *)0xE000E400)[i] = (uint8_t)(200 - 32 * i);
    REG(0xE000E100) = 31;
    char *sp; __asm volatile(\"mov %0, sp\" : \"=r\"(sp));
    volatile uint32_t *top = (uint32_t *)sp - 1, *lo = top - 1024, *p;
    for (p = lo; p < top; p++) *p = 0xA5C35A3Cu;
    ty_main();
    for (p = lo; *p == 0xA5C35A3Cu;) p++;
    num(level); num((uint32_t)(sp - (char *)p));
    return 0;
}
";
    let dir = std::env::temp_dir().join(format!("tachyon-nest-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for opt in ["-O1", "-O2", "-Os"] {
        let out = common::run_on_cortex_m(&dir, &c, &["-std=gnu11", opt, "-w"], &[]);
        let v: Vec<u64> = out.split_whitespace().map(|w| w.parse().unwrap_or_else(|_| panic!("{}", out))).collect();
        eprintln!("{}: {} levels used {} B, bound {}", opt, v[0], v[1], bound);
        assert_eq!(v[0], 6);
        // five entries with floating-point registers are really there
        assert!(v[1] <= bound && v[1] > 5 * 100, "{}: used {} B, bound {}", opt, v[1], bound);
    }
    let _ = std::fs::remove_dir_all(&dir);
}

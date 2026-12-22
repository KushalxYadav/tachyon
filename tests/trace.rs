//! `trace`, the ring that it writes to, and `tyc run --trace`.
//!
//! * Random programs trace values of every type that `trace` takes, from
//!   loops, branches and calls, between other output. `tyc run --trace` must
//!   show exactly what a reference interpreter says, `tyc run` must not show
//!   any of it, and the ring must hold the last 64 records bit for bit.
//! * On an emulated Cortex-M4F, `main` and nested interrupt handlers trace at
//!   the same time. No record may be lost, mixed with another or out of order.
//!   As a control, the same programs also run with an increment that is not
//!   atomic, where many must fail.
//!
//! `TRACE_CASES=N` sets the number of programs of each kind. The second part is
//! skipped without the toolchain, unless `REQUIRE_ARM` is set.

use std::fmt::Write;
use std::path::Path;
use std::process::{Command, Output};

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

mod common;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

fn cases(default: usize) -> usize {
    std::env::var("TRACE_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// Runs `check` on the seeds below `n` on four threads.
fn in_parallel<T: Send>(n: usize, check: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let check = &check;
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4).map(|w| sc.spawn(move || (w..n).step_by(4).map(check).collect::<Vec<_>>())).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}

// ------------------------------------------------------------ random programs

/// A number of type `i64`.
enum Src {
    Lit(i64),
    /// Counts its calls: shows when, and how often, a value is evaluated.
    Tick,
    Loop,
    Param,
}

#[derive(Clone, Copy)]
enum To {
    Int(usize),
    /// Divided by this; in `f32` if set.
    Float(bool, i64),
    Metres,
    Bool,
    Hue,
}

enum Step {
    Trace(String, Src, To),
    /// The machine of the function.
    State(String),
    Next(usize),
    Print(String, Option<i64>),
    Loop(usize, Vec<Step>),
    /// If the number is odd.
    If(Src, Vec<Step>, Vec<Step>),
    Call(usize, Src),
}

const INTS: [&str; 8] = ["i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64"];
const STATES: [&str; 3] = ["Idle", "Armed", "Flying"];
const PRELUDE: &str = "enum Hue { Red, Green, Blue }
fsm Mode initial(Idle) { state Idle -> Armed; state Armed -> Flying; state Flying -> Idle; }
static mut N: i64 = 0;
fn tick() -> i64 { N = N + 1; return N; }
fn hue(n: i64) -> Hue { if n % 3 == 0 { return Hue::Red; } if n % 2 == 0 { return Hue::Green; } return Hue::Blue; }
";

/// Text with everything that needs care in Tachyon, in C or in `printf`.
fn gen_text(r: &mut Rng) -> String {
    const PARTS: [&str; 20] = [
        "a", "Z", "7", " ", "\"", "\\", "%", "%s", "%n", "%%d", "??/", "?", "\n", "\t", "\r", "é", "☃", "{", "}",
        "\u{1}",
    ];
    (0..r.below(7)).map(|_| r.pick(&PARTS)).collect()
}

fn quoted(s: &str) -> String {
    let esc = s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");
    format!("\"{}\"", esc.replace('\t', "\\t").replace('\r', "\\r"))
}

struct Gen<'r> {
    r: &'r mut Rng,
    /// Functions that can be called.
    fns: usize,
    prints: bool,
    state: usize,
}

impl Gen<'_> {
    fn src(&mut self, looped: bool) -> Src {
        const EDGES: [i64; 10] =
            [0, 1, -1, 100_000, 1_234_567, 16_777_217, 1 << 53, (1 << 53) + 1, i64::MAX, i64::MIN + 1];
        match self.r.below(6) {
            0 => Src::Lit(self.r.pick(&EDGES)),
            1 => Src::Lit(self.r.below(2000) as i64 - 1000),
            2 if looped => Src::Loop,
            3 => Src::Param,
            _ => Src::Tick,
        }
    }

    /// `top`: not in a loop or a branch, so the state of the machine is known.
    fn steps(&mut self, d: u32, looped: bool, top: bool) -> Vec<Step> {
        let mut out = Vec::new();
        for _ in 0..2 + self.r.below(6) {
            out.push(match self.r.below(12) {
                0 | 1 if d > 0 => Step::Loop(self.r.below(6), self.steps(d - 1, true, false)),
                2 if d > 0 => {
                    let c = self.src(looped);
                    Step::If(c, self.steps(d - 1, looped, false), self.steps(d - 1, looped, false))
                }
                2 | 3 if self.fns > 0 => Step::Call(self.r.below(self.fns), self.src(looped)),
                4 if self.prints => {
                    let n = self.r.below(100) as i64;
                    Step::Print(gen_text(self.r), Some(n).filter(|n| n % 2 == 0))
                }
                5 if top => {
                    self.state = (self.state + 1) % 3;
                    Step::Next(self.state)
                }
                5 => Step::State(gen_text(self.r)),
                _ => {
                    let float = To::Float(self.r.below(2) == 0, self.r.pick(&[0, 1, 3, 7, 1_000_000]));
                    let int = To::Int(self.r.below(8));
                    let to = self.r.pick(&[int, int, int, float, float, To::Metres, To::Bool, To::Hue]);
                    Step::Trace(gen_text(self.r), self.src(looped), to)
                }
            });
        }
        out
    }
}

fn src_text(s: &Src) -> String {
    match s {
        Src::Lit(v) => format!("({} as i64)", v),
        Src::Tick => "tick()".into(),
        Src::Loop => "(i as i64)".into(),
        Src::Param => "p".into(),
    }
}

fn value_text(s: &Src, to: To) -> String {
    let x = src_text(s);
    match to {
        To::Int(k) => format!("({} as {})", x, INTS[k]),
        To::Float(single, by) => format!("({} as {}) / {}.0", x, if single { "f32" } else { "f64" }, by),
        To::Metres => format!("({} as f32) * 0.5[m]", x),
        To::Bool => format!("{} > 3", x),
        To::Hue => format!("hue({})", x),
    }
}

fn text(steps: &[Step]) -> String {
    let mut out = String::new();
    for s in steps {
        out += &match s {
            Step::Trace(tag, s, to) => format!("trace({}, {});", quoted(tag), value_text(s, *to)),
            Step::State(tag) => format!("trace({}, m);", quoted(tag)),
            Step::Next(s) => format!("m -> {};", STATES[*s]),
            Step::Print(t, n) => {
                let t = quoted(t).replace('{', "{{").replace('}', "}}");
                match n {
                    Some(n) => format!("println({}{{}}\", {});", &t[..t.len() - 1], n),
                    None => format!("print({});", t),
                }
            }
            Step::Loop(n, b) => format!("for i in 0..{} {{\n{}}}", n, text(b)),
            Step::If(c, a, b) => format!("if {} % 2 != 0 {{\n{}}} else {{\n{}}}", src_text(c), text(a), text(b)),
            Step::Call(f, s) => format!("f{}({});", f, src_text(s)),
        };
        out.push('\n');
    }
    out
}

#[derive(Default)]
struct Run<'p> {
    fns: &'p [Vec<Step>],
    ticks: i64,
    records: Vec<(String, f64)>,
    /// Standard output with and without `--trace`.
    echoed: String,
    silent: String,
}

impl Run<'_> {
    fn src(&mut self, s: &Src, i: i64, p: i64) -> i64 {
        match s {
            Src::Lit(v) => *v,
            Src::Tick => {
                self.ticks += 1;
                self.ticks
            }
            Src::Loop => i,
            Src::Param => p,
        }
    }

    fn trace(&mut self, tag: &str, v: f64) {
        writeln!(self.echoed, "[trace] {} = {}", tag, shown(v)).unwrap();
        self.records.push((tag.into(), v));
    }

    fn call(&mut self, f: usize, p: i64) {
        let fns = self.fns;
        self.steps(&fns[f], 0, p, &mut 0);
    }

    fn steps(&mut self, steps: &[Step], i: i64, p: i64, state: &mut usize) {
        for s in steps {
            match s {
                Step::Trace(tag, s, to) => {
                    let v = self.src(s, i, p);
                    let v = match to {
                        To::Int(0) => v as i8 as f64,
                        To::Int(1) => v as u8 as f64,
                        To::Int(2) => v as i16 as f64,
                        To::Int(3) => v as u16 as f64,
                        To::Int(4) => v as i32 as f64,
                        To::Int(5) => v as u32 as f64,
                        To::Int(6) => v as f64,
                        To::Int(_) => v as u64 as f64,
                        To::Float(true, by) => (v as f32 / *by as f32) as f64,
                        To::Float(false, by) => v as f64 / *by as f64,
                        To::Metres => (v as f32 * 0.5) as f64,
                        To::Bool => f64::from(v > 3),
                        To::Hue if v % 3 == 0 => 0.0,
                        To::Hue if v % 2 == 0 => 1.0,
                        To::Hue => 2.0,
                    };
                    self.trace(tag, v);
                }
                Step::State(tag) => self.trace(tag, *state as f64),
                Step::Next(s) => *state = *s,
                Step::Print(t, n) => {
                    let line = n.map_or(t.clone(), |n| format!("{}{}\n", t, n));
                    self.echoed += &line;
                    self.silent += &line;
                }
                Step::Loop(n, b) => (0..*n as i64).for_each(|i| self.steps(b, i, p, state)),
                Step::If(c, a, b) => {
                    let odd = self.src(c, i, p) % 2 != 0;
                    self.steps(if odd { a } else { b }, i, p, state);
                }
                Step::Call(f, s) => {
                    let p = self.src(s, i, p);
                    self.call(*f, p);
                }
            }
        }
    }
}

/// How `--trace` shows a value: whole numbers in full, others like `%g`.
fn shown(v: f64) -> String {
    if v.is_nan() {
        return "nan".into();
    }
    if v.fract() == 0.0 && v.abs() <= 2f64.powi(64) {
        return format!("{:.0}", v);
    }
    if v.is_infinite() {
        return if v > 0.0 { "inf".into() } else { "-inf".into() };
    }
    let trim =
        |s: &str| if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.').into() } else { s.to_string() };
    let sci = format!("{:.5e}", v);
    let (m, e) = sci.split_once('e').unwrap();
    let e: i32 = e.parse().unwrap();
    if (-4..6).contains(&e) {
        trim(&format!("{:.*}", (5 - e) as usize, v))
    } else {
        format!("{}e{}{:02}", trim(m), if e < 0 { '-' } else { '+' }, e.abs())
    }
}

fn program(seed: usize) -> (String, Vec<Vec<Step>>) {
    let mut r = Rng(0x7_2ace + seed as u64 * 7919);
    let prints = r.below(3) > 0;
    let mut src = String::from(PRELUDE);
    let mut fns = Vec::new();
    for f in 0..2 + r.below(3) {
        let mut g = Gen { r: &mut r, fns: f, prints, state: 0 };
        let mut steps = g.steps(2, false, true);
        steps.push(Step::State("end".into()));
        writeln!(src, "fn f{}(p: i64) {{\nlet mut m = Mode::new();\n{}}}", f, text(&steps)).unwrap();
        fns.push(steps);
    }
    writeln!(src, "fn main() {{ f{}(5 as i64); }}", fns.len() - 1).unwrap();
    (src, fns)
}

fn stdout(what: &str, o: Output, src: &str) -> String {
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(o.status.success(), "{} failed:\n{}\n{}", what, err, src);
    String::from_utf8(o.stdout).unwrap()
}

const DUMP: &str = r#"
#include <stdio.h>
#include <string.h>
int main(void) {
    ty_main();
    uint32_t n = tyrt_trace_head;
    printf("\nring %u\n", (unsigned)n);
    for (uint32_t i = n > 64u ? n - 64u : 0u; i < n; i++) {
        tyrt_trace_rec r = tyrt_trace_ring[i % 64u];
        uint64_t b;
        memcpy(&b, &r.value, 8);
        printf("%llu ", (unsigned long long)b);
        for (const char *p = r.tag; *p; p++) printf("%02x", (unsigned)(unsigned char)*p);
        printf("\n");
    }
    return 0;
}
"#;

fn check_program(dir: &Path, seed: usize) -> usize {
    let (src, fns) = program(seed);
    let mut run = Run { fns: &fns, ..Run::default() };
    run.call(fns.len() - 1, 5);
    let file = dir.join(format!("p{}.ty", seed));
    std::fs::write(&file, &src).unwrap();

    let clang = seed % 4 > 1 && Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success());
    let cc = if clang { "clang" } else { "cc" };
    for (trace, want) in [(true, &run.echoed), (false, &run.silent)] {
        let mut c = Command::new(env!("CARGO_BIN_EXE_tyc"));
        c.arg("run").arg(&file).args(["--cc", cc]);
        if trace {
            c.arg("--trace");
        }
        let got = stdout("tyc run", c.output().unwrap(), &src);
        assert!(got == *want, "seed {}, --trace = {}:\n{:?}\ninstead of\n{:?}\n{}", seed, trace, got, want, src);
    }

    let a = analyze("t.ty", &src, &Options::default());
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false }) + DUMP;
    let (c_file, exe) = (dir.join(format!("p{}.c", seed)), dir.join(format!("p{}", seed)));
    std::fs::write(&c_file, c).unwrap();
    let built = Command::new("cc")
        .args(["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
        .args([["-O0", "-O2"][seed % 2], "-DTY_HOST", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
        .arg(&c_file)
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    stdout("cc", built, &src);
    let got = stdout("the program", Command::new(&exe).output().unwrap(), &src);
    let mut ring = got[got.rfind("\nring ").unwrap() + 6..].lines();
    let n = run.records.len();
    assert_eq!(ring.next().unwrap(), n.to_string(), "seed {}: number of records\n{}", seed, src);
    let last = &run.records[n.saturating_sub(64)..];
    let ring: Vec<&str> = ring.collect();
    assert_eq!(ring.len(), last.len());
    for (got, (tag, v)) in ring.iter().zip(last) {
        let (bits, hex) = got.split_once(' ').unwrap();
        let bits = f64::from_bits(bits.parse().unwrap());
        let same = bits.to_bits() == v.to_bits() || (bits.is_nan() && v.is_nan());
        let want: String = tag.bytes().map(|b| format!("{:02x}", b)).collect();
        assert!(same && hex == want, "seed {}: record {} instead of {:?} = {:?}\n{}", seed, got, tag, v, src);
    }
    n
}

#[test]
fn records_and_echo_match_the_reference() {
    let dir = std::env::temp_dir().join(format!("tachyon-trace-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let n = in_parallel(cases(60), |seed| check_program(&dir, seed));
    std::fs::remove_dir_all(&dir).unwrap();
    let wrapped = n.iter().filter(|n| **n > 64).count();
    eprintln!("{} programs, {} records; the ring wrapped in {}", n.len(), n.iter().sum::<usize>(), wrapped);
    assert!(n.len() < 60 || wrapped * 10 > n.len(), "too few programs fill the ring");
}

/// The longest texts that C compilers must accept, and one more byte.
#[test]
fn long_texts_are_refused_before_the_c_compiler() {
    let file = std::env::temp_dir().join(format!("tachyon-trace-long-{}.ty", std::process::id()));
    let run = |body: String| {
        std::fs::write(&file, format!("fn main() {{ {} }}", body)).unwrap();
        Command::new(env!("CARGO_BIN_EXE_tyc")).arg("run").arg(&file).arg("--trace").output().unwrap()
    };
    let x = |n: usize| "x".repeat(n);
    for (what, n) in [
        ("trace(\"$\", 1);", 4095),
        ("print(\"$\");", 4095),
        ("println(\"$\");", 4094),
        ("println(\"{}$\", 1);", 4090),
        ("println(\"{}$\", 1.5[m/s]);", 4086),
        ("println(\"{}\", \"$\");", 4095),
    ] {
        let o = run(what.replace('$', &x(n)));
        assert!(o.status.success(), "{}: {}", what, String::from_utf8_lossy(&o.stderr));
        assert!(o.stdout.len() >= n, "{}", what);
        let o = run(what.replace('$', &x(n + 4)));
        assert!(String::from_utf8_lossy(&o.stderr).contains("E2015"), "{} is accepted", what);
    }
    let o = run(format!("println(\"{}\");", "%".repeat(2048)));
    assert!(String::from_utf8_lossy(&o.stderr).contains("E2015"));
    std::fs::remove_file(&file).unwrap();
}

// ------------------------------------------------------------ interrupts

/// `main` and handlers that trace, and the priorities of the handlers.
/// Context `c` records `8 n + c` as its `n`-th value, at most 9 in one run.
fn gen_handlers(r: &mut Rng) -> (String, usize) {
    let handlers = 1 + r.below(4);
    let mut src = String::from(
        "@stack_max(64) extern \"C\" fn go() -> bool;
@realtime @stack_max(200) @wcet_max(20000) extern \"C\" fn check();
@realtime @stack_max(64) @wcet_max(100) extern \"C\" fn total(n: i32);
@realtime fn note(v: i32) { trace(\"any\", v); }\n",
    );
    let body = |r: &mut Rng, c: usize| {
        let one = |r: &mut Rng| {
            let what =
                r.pick(&["trace(\"$\", C$ * 8 + $);", "trace(\"$\", (C$ * 8 + $) as f64);", "note(C$ * 8 + $);"]);
            format!("C$ = C$ + 1; {} ", what)
        };
        let some: String = (0..1 + r.below(3)).map(|_| one(r)).collect();
        let s = if r.below(3) == 0 { format!("for i in 0..{} {{ {}}} ", 1 + r.below(3), some) } else { some };
        s.replace('$', &c.to_string())
    };
    src += &format!("fn main() {{ while go() {{ {}critical {{ check(); }} }} }}\n", body(r, 0));
    for c in 1..=handlers {
        let b = body(r, c);
        src += &format!("@isr(priority = {}) fn h{}() {{ {}}}\n", r.pick(&[1, 40, 120, 255]), c, b);
    }
    let counts: Vec<String> = (0..=handlers).map(|c| format!("C{}", c)).collect();
    counts.iter().for_each(|c| src += &format!("static mut {}: i32 = 0;\n", c));
    src += &format!("fn finish() {{ critical {{ total({}); }} }}\n", counts.join(" + "));
    (src, handlers)
}

/// The platform: masking hooks, interrupt controller, a timer that fires at
/// random and starts random handlers, and the check of the ring.
fn harness(handlers: usize, seed: usize) -> String {
    let mut s = String::from(common::CORTEX_M_RUNTIME);
    s += &format!(
        "
#include <string.h>
#define REG(a) (*(volatile uint32_t *)(a))
#define FIRST {}u
static uint32_t seed = {}u, failed, nested, all;
static volatile uint32_t ticks, mark;
static uint32_t rnd(void) {{ seed = seed * 1664525u + 1013904223u; return seed >> 8; }}
uint32_t tyrt_irq_save(void) {{ uint32_t p; __asm volatile(\"mrs %0, primask\\ncpsid i\" : \"=r\"(p)); return p; }}
void tyrt_irq_restore(uint32_t p) {{ __asm volatile(\"msr primask, %0\" :: \"r\"(p)); }}
bool go(void) {{ mark = tyrt_trace_head; return ticks < 4000u; }}
void total(int32_t n) {{ all = (uint32_t)n; }}
/* main has masked interrupts: no handler is in the middle of a record */
void check(void) {{
    uint32_t n = tyrt_trace_head - FIRST, last[8] = {{0}};
    for (uint32_t i = n > 64u ? n - 64u : 0u; i < n; i++) {{
        tyrt_trace_rec r = tyrt_trace_ring[(FIRST + i) & 63u];
        uint32_t v = (uint32_t)r.value, c = v & 7u;
        char own[2] = {{ (char)('0' + c), 0 }};
        if (!r.tag || (strcmp(r.tag, own) && strcmp(r.tag, \"any\"))) {{ failed |= 1u; continue; }}
        if (last[c] && v / 8u != last[c] + 1u) failed |= 2u;
        last[c] = v / 8u;
    }}
}}
static void tick(void) {{
    ticks++;
    if (ticks >= 4000u) {{ REG(0xE000E010) = 0; return; }}
    if (REG(0xE000E300)) nested++;
    /* a record must not wait while 64 others are written: here at most 16, and 9 for each context */
    if (tyrt_trace_head - mark < 16u) REG(0xE000E200) = 1u << (rnd() % {}u);
    REG(0xE000E014) = 20u + rnd() % 200u;
    REG(0xE000E018) = 0;
}}
",
        // the counter overflows in some of the programs
        if seed % 2 == 1 { 0u32.wrapping_sub(1000) } else { 0 },
        seed * 77 + 1,
        handlers
    );
    let mut table: Vec<String> = ["&_estack", "Reset"].map(String::from).into();
    table.extend(["fault"; 13].map(String::from));
    table.push("tick".into());
    table.extend((1..=handlers).map(|c| format!("ty_h{}", c)));
    s += &format!("__attribute__((aligned(256))) void *const table[] = {{ {} }};\n", table.join(", "));
    s += "int main(void) {\n    REG(0xE000ED08) = (uint32_t)table;\n    tyrt_trace_head = FIRST;\n";
    for c in 1..=handlers {
        s += &format!("    ((volatile uint8_t *)0xE000E400)[{}] = 128 - TY_ISR_H{}_PRIORITY / 2;\n", c - 1, c);
    }
    s + "    mark = FIRST;
    REG(0xE000E100) = 0xFFu; REG(0xE000E014) = 100u; REG(0xE000E018) = 0; REG(0xE000E010) = 7u;
    ty_main();
    __asm volatile(\"dsb\\nisb\");
    check(); ty_finish();
    if (tyrt_trace_head - FIRST != all) failed |= 4u;
    num(failed); num(nested); num(all); put(\"\\n\");
    return 0;\n}\n"
}

/// (failures, times that the timer interrupted a handler, records), and
/// whether the program fails with an increment that is not atomic.
fn check_handlers(dir: &Path, seed: usize) -> ([u32; 3], bool, String) {
    let mut r = Rng(0x15_72ace + seed as u64 * 7919);
    let (src, handlers) = gen_handlers(&mut r);
    let a = analyze("t.ty", &src, &Options::default());
    assert!(a.ok(), "{}\n{}", a.file.render_all(&a.diags), src);
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false }) + &harness(handlers, seed);
    let dir = dir.join(seed.to_string());
    std::fs::create_dir_all(&dir).unwrap();
    let opt = ["-O2", "-Os", "-O3", "-O1", "-O0"][seed % 5];
    let run = |extra: &[&str]| -> [u32; 3] {
        let flags = [&["-std=gnu11", opt, "-w"], extra].concat();
        // one instruction takes 64 ns, one timer tick 40 ns
        let out = common::run_on_cortex_m(&dir, &c, &flags, &["-icount", "shift=6,sleep=off"]);
        let v: Option<Vec<u32>> = out.split_whitespace().map(|w| w.parse().ok()).collect();
        v.and_then(|v| v.try_into().ok()).unwrap_or_else(|| panic!("seed {}: {}\n{}", seed, out, src))
    };
    let good = run(&[]);
    let bad = run(&["-DTYRT_TRACE_NEXT()=(tyrt_trace_head++)"]);
    (good, bad[0] != 0, src)
}

#[test]
fn interrupt_handlers_can_trace_at_any_time() {
    if !common::cortex_m_tools() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("tachyon-trace-irq-{}", std::process::id()));
    let all = in_parallel(cases(40), |seed| check_handlers(&dir, seed));
    std::fs::remove_dir_all(&dir).unwrap();
    let sum = |i: usize| all.iter().map(|a| a.0[i] as u64).sum::<u64>();
    let caught = all.iter().filter(|a| a.1).count();
    eprintln!(
        "{} programs, {} records, handlers interrupted {} times; {} fail without atomics",
        all.len(),
        sum(2),
        sum(1),
        caught
    );
    let bad: Vec<String> = all.iter().filter(|a| a.0[0] != 0).map(|a| format!("{:?}\n{}", a.0, a.2)).collect();
    assert!(bad.is_empty(), "{} programs lost or mixed records:\n{}", bad.len(), bad[0]);
    assert!(caught * 4 > all.len(), "the test does not notice races: {} of {}", caught, all.len());
}

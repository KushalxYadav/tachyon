//! Response times (E4302), tested against measurements.
//!
//! Random tasks and interrupt handlers run on an emulated Cortex-M4F, each
//! started by a hardware timer of its own, together with a `main` that masks
//! interrupts now and then. The time from the timer's expiry to the end of the
//! run must never exceed the proven response time. The work is done by externs
//! that take exactly the time they declare, and one instruction counts as one
//! cycle, so the bound is a tight one.
//!
//! As a control, programs that the proof refuses also run: many must really
//! miss a deadline.
//!
//! `TIMING_CASES=N` sets the number of programs. Skipped without the
//! toolchain, unless `REQUIRE_ARM` is set.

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

/// An instruction takes 64 ns of emulated time, a timer tick 40 ns.
const MHZ: f64 = 15.625;
const WORK: [u64; 5] = [40, 200, 1000, 3000, 8000];

fn body(r: &mut Rng, sizes: &[u64]) -> String {
    let mut s = String::new();
    for _ in 0..1 + r.below(3) {
        let n = r.pick(sizes);
        let work = match r.below(4) {
            0 => format!("loop(max = 3) {{ b{}(); }} ", n),
            1 => format!("helper{}(); ", n),
            _ => format!("b{}(); ", n),
        };
        s += &if r.below(3) == 0 { format!("critical {{ {}}} ", work) } else { work };
    }
    s
}

struct Ctx {
    name: String,
    /// Timer ticks between two starts.
    period: u64,
    /// Order of preemption.
    level: u64,
}

fn gen_program(r: &mut Rng) -> (String, Vec<Ctx>) {
    let mut src = String::from("extern \"C\" fn go() -> bool;\n");
    for n in WORK {
        src += &format!("@realtime @stack_max(32) @wcet_max({n}) extern \"C\" fn b{n}();\n");
        src += &format!("@realtime fn helper{n}() {{ critical {{ b{n}(); }} }}\n");
    }
    let small = &WORK[..2 + r.below(4) as usize];
    src += &format!("fn main() {{ while go() {{ {}}} }}\n", body(r, small));
    let mut ctxs = Vec::new();
    for i in 0..2 + r.below(3) {
        let period = r.pick(&[8_000, 13_000, 20_000, 50_000, 130_000, 400_000]);
        // mostly less work for what comes often
        let sizes = &WORK[..match period {
            8_000 | 13_000 => 3,
            20_000 | 50_000 => 4,
            _ => 5,
        }];
        let (rate, code) = (25e6 / period as f64, body(r, sizes));
        let name = format!("c{}", i);
        let level = if r.below(2) == 0 {
            src += &format!("@task(rate = {rate:?}[Hz]) fn {name}() {{ {code}}}\n");
            500_000 - period
        } else {
            let p = r.pick(&[1, 2, 3]);
            src += &format!("@isr(priority = {p}, rate = {rate:?}[Hz]) fn {name}() {{ {code}}}\n");
            500_000 + p
        };
        ctxs.push(Ctx { name, period, level });
    }
    (src, ctxs)
}

/// How to use each timer: enable it with period `n`, set the period after
/// the running one, read the ticks left, acknowledge, and see if it is due.
const TIMERS: [[&str; 5]; 4] = [
    [
        "REG(0x40000008) = n; REG(0x40000004) = n; REG(0x40000000) = 9;",
        "REG(0x40000008) = n;",
        "REG(0x40000004)",
        "REG(0x4000000C) = 1;",
        "REG(0x4000000C)",
    ],
    [
        "REG(0x40001008) = n; REG(0x40001004) = n; REG(0x40001000) = 9;",
        "REG(0x40001008) = n;",
        "REG(0x40001004)",
        "REG(0x4000100C) = 1;",
        "REG(0x4000100C)",
    ],
    [
        "REG(0x40002000) = n; REG(0x40002008) = 0xE2;",
        "REG(0x40002018) = n;",
        "REG(0x40002004)",
        "REG(0x4000200C) = 1;",
        "REG(0x40002010)",
    ],
    [
        "REG(0xE000E014) = n; REG(0xE000E018) = 0; REG(0xE000E010) = 7;",
        "REG(0xE000E014) = n;",
        "REG(0xE000E018)",
        "",
        "(REG(0xE000ED04) & (1u << 26))",
    ],
];

fn harness(ctxs: &[Ctx], seed: usize) -> String {
    let mut s = String::from(common::CORTEX_M_RUNTIME);
    s += &format!(
        "#define REG(a) (*(volatile uint32_t *)(a))
static uint32_t seed = {}u;
static volatile uint32_t runs;
static uint32_t rnd(void) {{ seed = seed * 1664525u + 1013904223u; return seed >> 8; }}
uint32_t tyrt_irq_save(void) {{ uint32_t p; __asm volatile(\"mrs %0, primask\\ncpsid i\" : \"=r\"(p)); return p; }}
void tyrt_irq_restore(uint32_t p) {{ __asm volatile(\"msr primask, %0\" :: \"r\"(p)); }}
bool go(void) {{ return runs < 3000u; }}
",
        seed * 77 + 1
    );
    for n in WORK {
        s += &format!(
            "__attribute__((naked)) void b{n}(void) {{ __asm volatile(\"movw r0, #{}\\n1: subs r0, #1\\nbne 1b\\nbx lr\"); }}\n",
            n / 2 - 2
        );
    }
    for (i, c) in ctxs.iter().enumerate() {
        let [_, set, left, ack, due] = TIMERS[i];
        // the period that starts with this interrupt was set in the last run
        s += &format!(
            "static uint32_t now{i} = {p}u, max{i}, late{i};
static void irq{i}(void) {{
    {ack}
    uint32_t p = now{i}, n = {p}u + (rnd() % 4u ? 0u : rnd() % {p}u), lag = 0;
#if {restarts}
    if (n != p) {{ lag = p - {left}; {set} p = n; }}
#else
    {set}
#endif
    now{i} = n;
    ty_{name}();
    uint32_t used = lag + p - {left};
    if ({due}) late{i} = 1;
    if (used > max{i}) max{i} = used;
    if (++runs >= 3000u) {{ __asm volatile(\"cpsid i\"); }}
}}\n",
            p = c.period,
            name = c.name,
            // on the first two, a new period starts at once
            restarts = u8::from(i < 2),
        );
    }
    let mut table: Vec<String> = ["&_estack", "Reset"].map(String::from).into();
    table.resize(32, "fault".into());
    let mut start = String::new();
    let mut enable = 0;
    for (i, c) in ctxs.iter().enumerate() {
        // hardware priorities in the order of the levels, equal ones shared
        let mut levels: Vec<u64> = ctxs.iter().map(|c| c.level).collect();
        levels.sort_unstable();
        levels.dedup();
        let prio = 200 - 32 * levels.iter().position(|l| *l == c.level).unwrap();
        let (slot, reg) = if i == 3 { (15, 0xE000_ED23u32) } else { (24 + i, 0xE000_E408 + i as u32) };
        table[slot] = format!("irq{}", i);
        start += &format!("    *(volatile uint8_t *){reg}u = {prio};\n");
        enable |= if i == 3 { 0 } else { 0x100 << i };
    }
    s += &format!("__attribute__((aligned(256))) void *const table[] = {{ {} }};\n", table.join(", "));
    s += &format!(
        "int main(void) {{\n    __asm volatile(\"cpsid i\");\n    REG(0xE000ED08) = (uint32_t)table;\n{}",
        start
    );
    s += &format!("    REG(0xE000E100) = {}u;\n    uint32_t n;\n", enable);
    for (i, c) in ctxs.iter().enumerate() {
        s += &format!("    n = {}u; {}\n", c.period, TIMERS[i][0]);
    }
    s += "    __asm volatile(\"cpsie i\");\n    ty_main();\n";
    for i in 0..ctxs.len() {
        s += &format!("    num(max{i}); num(late{i});\n");
    }
    s + "    return 0;\n}\n"
}

#[derive(Default)]
struct Stats {
    /// Accepted programs: measured share of the bound, in percent.
    shares: Vec<u64>,
    refused: usize,
    missed: usize,
    bad: Vec<String>,
}

/// Runs a program: per context the longest response in cycles, or `None` if a
/// deadline was missed.
fn measure(src: &str, ctxs: &[Ctx], seed: usize) -> Vec<Option<f64>> {
    let a = analyze("t.ty", src, &Options::default());
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false }) + &harness(ctxs, seed);
    let dir = std::env::temp_dir().join(format!("tachyon-timing-{}-{}", std::process::id(), seed));
    std::fs::create_dir_all(&dir).unwrap();
    let out = common::run_on_cortex_m(&dir, &c, &["-std=gnu11", "-O2", "-w"], &["-icount", "shift=6,sleep=off"]);
    let _ = std::fs::remove_dir_all(&dir);
    let v: Vec<u64> =
        out.split_whitespace().map(|w| w.parse().unwrap_or_else(|_| panic!("{}\n{}", out, src))).collect();
    assert_eq!(v.len(), 2 * ctxs.len(), "{}", out);
    v.chunks(2).map(|c| (c[1] == 0).then_some(c[0] as f64 * 40.0 / 64.0)).collect()
}

fn check(seed: usize, t: &mut Stats) {
    let mut r = Rng(0x713e_0001 + seed as u64 * 7919);
    let mut control = true;
    loop {
        let (src, ctxs) = gen_program(&mut r);
        let a = analyze("t.ty", &src, &Options { cpu_mhz: Some(MHZ), ..Options::default() });
        if let Some(d) = a.diags.items.iter().find(|d| d.code != "E4302") {
            panic!("unexpected {}: {}\n{}", d.code, d.message, src);
        }
        if !a.ok() {
            // one refused program per accepted one, if it is not plain overload
            if control && !a.diags.items.iter().any(|d| d.message.starts_with("not schedulable")) {
                control = false;
                t.refused += 1;
                t.missed += usize::from(measure(&src, &ctxs, seed).contains(&None));
            }
            continue;
        }
        let (p, w) = (a.program.as_ref().unwrap(), a.wcet.as_ref().unwrap());
        assert_eq!(w.responses.len(), ctxs.len());
        for (c, got) in ctxs.iter().zip(measure(&src, &ctxs, seed)) {
            let bound = w.responses.iter().find(|x| p.fns[x.func].name == c.name).unwrap().cycles;
            match got {
                // the timer and the bound are both rounded
                Some(got) if got <= bound as f64 + 2.0 => t.shares.push((got * 100.0) as u64 / bound),
                _ => t.bad.push(format!("seed {}: `{}` took {:?} cycles, bound {}\n{}", seed, c.name, got, bound, src)),
            }
        }
        return;
    }
}

#[test]
fn responses_stay_within_the_proven_time() {
    if !common::cortex_m_tools() {
        return;
    }
    let cases: usize = std::env::var("TIMING_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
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
    let bad: Vec<&str> = all.iter().flat_map(|t| &t.bad).map(String::as_str).collect();
    let shares: Vec<u64> = all.iter().flat_map(|t| t.shares.clone()).collect();
    let (refused, missed): (usize, usize) = all.iter().fold((0, 0), |a, t| (a.0 + t.refused, a.1 + t.missed));
    let close = shares.iter().filter(|s| **s >= 90).count();
    eprintln!(
        "{} programs, {} responses measured: closest {}% of the bound, {} above 90%; {} of {} refused programs miss",
        cases,
        shares.len(),
        shares.iter().max().unwrap_or(&0),
        close,
        missed,
        refused
    );
    assert!(bad.is_empty(), "{} responses out of bounds:\n{}", bad.len(), bad.join("\n"));
    assert!(close * 20 > shares.len(), "the bound is not tested closely: {} of {}", close, shares.len());
    assert!(missed * 4 > refused, "refused programs hardly ever miss: {} of {}", missed, refused);
}

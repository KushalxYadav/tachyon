//! The C code around a program on a board: interrupt vectors, clocks, and a
//! hardware timer for each rate of tasks.
//!
//! There is no scheduler. The timer of a rate has the priority of its tasks and
//! calls them itself, so each starts as soon as it is due, which is what the
//! proof of deadlines (E4302) assumes. Priorities follow SPEC §7.2.

use std::fmt::Write as _;

use super::{Board, Config, INTERRUPTS};
use crate::codegen::{self, CNames, CodegenOptions};
use crate::hir::{Program, Type};
use crate::realtime::RtAnalysis;

struct Timer {
    name: &'static str,
    irq: u32,
    base: u32,
    /// Bus 1 or 2, and the bit that switches the timer on.
    bus: u32,
    bit: u32,
    wide: bool,
}

/// TIM1 and TIM3 stay free for motors. The emulator has the first three.
const TIMERS: &[Timer] = &[
    Timer { name: "TIM5", irq: 50, base: 0x4000_0c00, bus: 1, bit: 3, wide: true },
    Timer { name: "TIM2", irq: 28, base: 0x4000_0000, bus: 1, bit: 0, wide: true },
    Timer { name: "TIM4", irq: 30, base: 0x4000_0800, bus: 1, bit: 2, wide: false },
    Timer { name: "TIM9", irq: 24, base: 0x4001_4000, bus: 2, bit: 16, wide: false },
    Timer { name: "TIM10", irq: 25, base: 0x4001_4400, bus: 2, bit: 17, wide: false },
    Timer { name: "TIM11", irq: 26, base: 0x4001_4800, bus: 2, bit: 18, wide: false },
];
pub const EMULATED_TIMERS: usize = 3;
/// In the emulator, the serial port also carries these: 10 ms have passed, and
/// the program has stopped after a fault.
pub const TICK: u8 = 0x16;
pub const STOPPED: u8 = 0x17;
pub const TICKS_PER_SECOND: f64 = 100.0;
/// The timers of the emulator do not follow the clock of the processor.
const EMULATOR_HZ: u64 = 1_000_000_000;
/// The last interrupt of the vector table.
const LAST_IRQ: u32 = 96;
/// For `main` if it has no bound, because it prints for example.
const MAIN_STACK: u64 = 6 * 1024;
/// What the wrappers around tasks and handlers, and the code before `main`, add.
const WRAPPER_STACK: u64 = 32;
const START_STACK: u64 = 128;

struct Task {
    func: usize,
    /// The function that makes its state.
    new: Option<usize>,
}

/// How a program is laid out on a board.
pub struct Plan {
    /// By rate, the fastest first.
    rates: Vec<(f64, Vec<Task>)>,
    /// Handler, interrupt number, lines to acknowledge.
    handlers: Vec<(usize, u32, u32)>,
    pub stack: u64,
    /// `main` has no proven bound, and gets a fixed amount.
    pub main_guessed: bool,
}

impl Plan {
    pub fn rates(&self) -> usize {
        self.rates.len()
    }
}

/// What drives a timer: those of bus 1 have at most 100 MHz.
fn clock(b: &Board, t: &Timer) -> u64 {
    let mhz = if t.bus == 1 && b.mhz > 100 { b.mhz / 2 } else { b.mhz };
    mhz as u64 * 1_000_000
}

/// Counts of a timer for one period, rounded up: prescaler and length.
fn split(t: &Timer, clock: u64, hz: f64) -> Option<(u32, u32)> {
    let ticks = (clock as f64 / hz - 1e-6).ceil().max(2.0);
    let limit = if t.wide { 4294967296.0 } else { 65536.0 };
    let prescaler = (ticks / limit).ceil().max(1.0);
    let length = (ticks / prescaler).ceil();
    (prescaler <= 65536.0).then_some((prescaler as u32, length as u32))
}

pub fn plan(p: &Program, rt: &RtAnalysis, c: &Config) -> Result<Plan, Vec<String>> {
    let mut wrong = Vec::new();
    let mut rates: Vec<(f64, Vec<Task>)> = Vec::new();
    let mut handlers = Vec::new();
    for (i, f) in p.fns.iter().enumerate() {
        if f.attrs.is_task {
            let hz = f.attrs.task_rate_hz.unwrap_or(1.0);
            let new = f.params.first().and_then(|s| {
                let name = match &s.ty {
                    Type::Struct(x) => &p.structs[*x].name,
                    Type::Fsm(_) => return None,
                    _ => "",
                };
                let make = p.fns.iter().position(|g| {
                    g.name == format!("{}::new", name) && g.params.is_empty() && g.ret == s.ty && !g.attrs.test
                });
                if make.is_none() {
                    wrong.push(format!(
                        "nothing says how the state of task `{}` begins: write `fn new() -> {1}` in `impl {1}`",
                        f.name,
                        p.ty_str(&s.ty)
                    ));
                }
                make
            });
            let task = Task { func: i, new };
            match rates.iter_mut().find(|r| r.0 == hz) {
                Some(r) => r.1.push(task),
                None => rates.push((hz, vec![task])),
            }
        }
        if let Some(prio) = f.attrs.isr_priority {
            match c.interrupts.iter().find(|x| x.1 == f.name) {
                Some(x) => {
                    let irq = INTERRUPTS.iter().find(|i| i.0 == x.0).unwrap();
                    handlers.push((prio, (i, irq.1, irq.2)));
                }
                None => wrong.push(format!(
                    "interrupt handler `{0}` is not connected: write for example `interrupts = {{ EXTI0 = \"{0}\" }}` \
                     below `[board]` in tachyon.toml",
                    f.name
                )),
            }
        }
    }
    for (irq, name, _) in &c.interrupts {
        if !p.fns.iter().any(|f| f.name == *name && f.attrs.isr_priority.is_some()) {
            wrong.push(format!("tachyon.toml connects {} to `{}`, which is no `@isr` function here", irq, name));
        }
    }
    rates.sort_by(|a, b| b.0.total_cmp(&a.0));
    if rates.len() > TIMERS.len() {
        let msg = "tasks have {} different rates, but there are {} timers for them";
        wrong.push(msg.replacen("{}", &rates.len().to_string(), 1).replacen("{}", &TIMERS.len().to_string(), 1));
    }
    for ((hz, tasks), t) in rates.iter().zip(TIMERS) {
        if split(t, clock(c.board(), t), *hz).is_none() || split(t, EMULATOR_HZ, *hz).is_none() {
            wrong.push(format!("task `{}` is too slow for a timer", p.fns[tasks[0].func].name));
        }
    }
    // the highest first
    handlers.sort_by_key(|h: &(u32, (usize, u32, u32))| std::cmp::Reverse(h.0));
    let mut levels: Vec<u32> = handlers.iter().map(|h| h.0).collect();
    levels.dedup();
    if levels.len() + rates.len() > 16 {
        wrong.push("the chip has 16 priorities, but tasks and interrupt handlers need more".into());
    }

    let mut stack = START_STACK;
    let mut main_guessed = p.main.is_none();
    for (i, l) in rt.program.iter().flat_map(|s| &s.levels).enumerate() {
        let entry = if i > 0 { rt.program.as_ref().unwrap().entry + WRAPPER_STACK } else { 0 };
        stack += entry
            + match &l.worst {
                Ok(n) => *n,
                Err(_) if Some(l.func) == p.main => {
                    main_guessed = true;
                    MAIN_STACK
                }
                Err(why) => {
                    wrong.push(format!("the stack of `{}` has no bound: {}", p.fns[l.func].name, why));
                    0
                }
            };
    }
    let ram = c.board().ram_kb as u64 * 1024;
    if stack > ram {
        wrong.push(format!("the program needs {} bytes of stack, but the board has {} bytes of memory", stack, ram));
    }
    let handlers = handlers.into_iter().map(|h| h.1).collect();
    match wrong.is_empty() {
        true => Ok(Plan { rates, handlers, stack: stack.next_multiple_of(8), main_guessed }),
        false => Err(wrong),
    }
}

/// The whole program with everything around it, in one C file.
pub fn source(p: &Program, plan: &Plan, c: &Config) -> String {
    let b = c.board();
    let cn = CNames::new(p);
    let mut out = codegen::generate(p, &CodegenOptions { emit_main: false });
    out.push_str("\n/* ==== board ==== */\n#include <stddef.h>\n");
    let crystal = c.crystal.unwrap_or(b.crystal);
    // the PLL makes 336 or 400 MHz from 1 MHz, and divides it by 2 or 4
    let (n, div) = if b.mhz == 100 { (400, 4) } else { (336, 336 / b.mhz) };
    let fast = b.mhz > 100;
    let bus1 = if fast { b.mhz / 4 } else { b.mhz / 2 };
    let bus2 = if fast { b.mhz / 2 } else { b.mhz };
    let _ = writeln!(
        out,
        "#define BOARD_CRYSTAL {}u\n#define BOARD_BYPASS {}u\n#define BOARD_PLL_N {}u\n#define BOARD_PLL_P {}u\n\
         #define BOARD_WAIT_STATES {}u\n#define BOARD_SCALE_1 {}\n#define BOARD_BUS_1 {}u\n#define BOARD_BUS_2 {}u\n\
         const uint32_t board_cpu_hz = {}u, board_bus1_hz = {}u, board_bus2_hz = {}u, board_timer_hz = {}u;",
        crystal,
        u32::from(b.bypass),
        n,
        div / 2 - 1,
        (b.mhz - 1) / 30,
        u32::from(b.mhz == 100),
        if fast { 5 } else { 4 },
        if fast { 4 } else { 0 },
        b.mhz * 1_000_000,
        bus1 * 1_000_000,
        bus2 * 1_000_000,
        bus1 * 2_000_000,
    );
    out.push_str(include_str!("template/start.c"));

    // one function for each rate and each interrupt
    let mut vectors = vec![String::from("board_unexpected"); LAST_IRQ as usize + 1];
    let mut start = String::new();
    let mut level = 0;
    let mut last = None;
    for (func, irq, lines) in &plan.handlers {
        let prio = p.fns[*func].attrs.isr_priority;
        level += u32::from(last.is_some() && last != prio);
        last = prio;
        let name = format!("board_irq_{}", irq);
        let _ = writeln!(out, "static void {}(void) {{", name);
        if *lines != 0 {
            let _ = writeln!(out, "    REG(0x40013c14u) = {:#x}u; /* acknowledge */", lines);
        }
        let _ = writeln!(out, "    {}();\n    __asm volatile(\"dsb\");\n}}", cn.fns[*func]);
        let _ = writeln!(start, "    board_enable({}u, {}u);", irq, level);
        vectors[*irq as usize] = name;
    }
    // TIM3 counts the time for `tyc run`; on a board it is for motors
    let _ = writeln!(
        out,
        "static void board_tick(void) {{\n    REG(0x40000410u) = 0u;\n    board_serial_put({});\n}}",
        TICK
    );
    vectors[29] = "board_tick".into();
    let mut state = String::new();
    let mut go = String::new();
    for ((hz, tasks), t) in plan.rates.iter().zip(TIMERS) {
        level += u32::from(level > 0 || !plan.handlers.is_empty() || !go.is_empty());
        let mut body = String::new();
        for task in tasks {
            let f = &p.fns[task.func];
            let arg = match f.params.first().map(|x| &x.ty) {
                Some(ty) => {
                    let (c_type, make) = match ty {
                        Type::Fsm(x) => (&cn.fsms[*x], cn.states[*x][p.fsms[*x].initial].clone()),
                        Type::Struct(x) => (&cn.structs[*x], format!("{}()", cn.fns[task.new.unwrap()])),
                        _ => unreachable!("refused by `plan`"),
                    };
                    let _ = writeln!(out, "static {} board_state_{};", c_type, task.func);
                    let _ = writeln!(state, "    board_state_{} = {};", task.func, make);
                    format!("&board_state_{}", task.func)
                }
                None => String::new(),
            };
            let _ = writeln!(body, "    {}({});", cn.fns[task.func], arg);
        }
        let (real, emulated) = (split(t, clock(b, t), *hz).unwrap(), split(t, EMULATOR_HZ, *hz).unwrap());
        let _ = writeln!(
            out,
            "/* {} Hz */\nstatic void board_{}(void) {{\n    REG({:#x}u) = 0u;\n    (void)REG({:#x}u);\n{}}}",
            hz,
            t.name,
            t.base + 0x10,
            t.base + 0x10,
            body
        );
        let _ = writeln!(start, "    REG({:#x}u) |= {:#x}u;", 0x4002_3840 + 4 * (t.bus - 1), 1u32 << t.bit);
        let _ = writeln!(
            start,
            "    if (board_emulated) board_timer({base:#x}u, {}u, {}u); else board_timer({base:#x}u, {}u, {}u);",
            emulated.0 - 1,
            emulated.1 - 1,
            real.0 - 1,
            real.1 - 1,
            base = t.base
        );
        let _ = writeln!(start, "    board_enable({}u, {}u);", t.irq, level);
        let _ = writeln!(go, "    REG({:#x}u) = 5u;", t.base);
        vectors[t.irq as usize] = format!("board_{}", t.name);
    }
    let _ = write!(
        out,
        "\nvoid board_start_tasks(void) {{\n    static bool started;\n    if (started) return;\n    started = true;\n\
         {}{}    __asm volatile(\"cpsid i\");\n{}    __asm volatile(\"cpsie i\");\n}}\n",
        state, start, go
    );
    let main = match p.main {
        Some(m) => format!("    (void){}();\n", cn.fns[m]),
        None => String::new(),
    };
    let _ = write!(
        out,
        "\nstatic void board_main(void) {{\n    board_init();\n    if (board_emulated) {{\n        \
         board_timer(0x40000400u, 9u, 999999u);\n        board_enable(29u, 0u);\n        \
         REG(0x40000400u) = 5u;\n    }}\n{}    board_start_tasks();\n    \
         for (;;) __asm volatile(\"wfi\");\n}}\n",
        main
    );
    out.push_str("\n__attribute__((section(\".vectors\"), used)) static void (*const board_vectors[])(void) = {\n");
    out.push_str("    (void (*)(void))board_stack_top, board_reset,\n    board_unexpected, board_crash, board_crash, ");
    out.push_str("board_crash, board_crash, NULL, NULL, NULL, NULL,\n");
    out.push_str("    board_unexpected, board_unexpected, NULL, board_unexpected, board_unexpected,\n");
    for v in vectors {
        let _ = writeln!(out, "    {},", v);
    }
    out.push_str("};\n");
    out
}

/// The linker script. The stack is at the start of the memory: if it were too
/// small after all, the processor would stop instead of changing data.
pub fn linker_script(b: &Board, stack: u64) -> String {
    include_str!("template/link.ld")
        .replace("@FLASH@", &b.flash_kb.to_string())
        .replace("@RAM@", &b.ram_kb.to_string())
        .replace("@STACK@", &stack.to_string())
}

/// Options for the C compiler. Those for warnings are only for generated code.
pub const CFLAGS: &[&str] = &[
    "-mcpu=cortex-m4",
    "-mthumb",
    "-mfpu=fpv4-sp-d16",
    "-mfloat-abi=hard",
    "-std=c11",
    "-O2",
    "-g",
    "-Wall",
    "-Wextra",
    "-Wno-type-limits",
    "-Wno-tautological-compare",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-tree-loop-distribute-patterns",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timers_are_never_too_fast() {
        for mhz in [84u64, 100, 168, 1000] {
            for t in TIMERS {
                for hz in [0.1, 1.0, 3.0, 50.0, 333.3, 1000.0, 8000.0, 44100.0] {
                    let Some((p, l)) = split(t, mhz * 1_000_000, hz) else {
                        assert!(!t.wide && hz < 0.3, "{} {}", mhz, hz);
                        continue;
                    };
                    let real = mhz as f64 * 1e6 / (p as f64 * l as f64);
                    assert!(p <= 65536 && (t.wide || l <= 65536));
                    assert!(real <= hz * (1.0 + 1e-9) && real >= hz * 0.9998, "{} {} {}", t.name, hz, real);
                }
            }
        }
    }
}

//! Firmware for boards: projects made by `tyc new --board` are built and run on
//! an emulated STM32F405. What the emulator does not have (clocks, pins) is
//! checked with registers in memory that behave like those of the chip.
//!
//! Skipped without the toolchain, unless `REQUIRE_ARM` is set.

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use tachyon::board::{Board, BOARDS};

fn arm() -> bool {
    let has = |c: &str| Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success());
    let ok = has("arm-none-eabi-gcc") && has("qemu-system-arm");
    assert!(ok || std::env::var_os("REQUIRE_ARM").is_none(), "no Arm toolchain");
    ok
}

/// A project in a directory that is gone after the test.
struct Project(PathBuf);
impl Project {
    fn new(board: &str) -> Project {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("tachyon-board-{}-{}", std::process::id(), n));
        std::fs::create_dir_all(&dir).unwrap();
        let p = Project(dir.canonicalize().unwrap());
        assert_eq!(p.tyc(&["new", ".", "--board", board]).0, 0);
        // the name of the directory has `-` in it
        let toml = p.read("tachyon.toml");
        let name = toml.split('"').nth(1).unwrap().to_string();
        p.write("tachyon.toml", &toml.replacen(&name, "demo", 1));
        p
    }
    fn read(&self, f: &str) -> String {
        std::fs::read_to_string(self.0.join(f)).unwrap()
    }
    fn write(&self, f: &str, text: &str) {
        std::fs::write(self.0.join(f), text).unwrap()
    }
    fn add(&self, f: &str, text: &str) {
        self.write(f, &(self.read(f) + text))
    }
    fn tyc(&self, args: &[&str]) -> (i32, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_tyc")).args(args).current_dir(&self.0).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
        (out.status.code().unwrap(), text.replace('\r', ""))
    }
    /// What `tyc run` prints in 4.5 s of the program.
    #[track_caller]
    fn emulate(&self, wanted: &[&str]) -> String {
        let (code, text) = self.tyc(&["run", "--seconds", "4.5", "--fast"]);
        assert!(code == 0 && wanted.iter().all(|w| text.contains(w)), "expected {:?}, got {} {}", wanted, code, text);
        text
    }
    #[track_caller]
    fn fails(&self, args: &[&str], what: &str) {
        let (code, text) = self.tyc(args);
        assert!(code != 0 && text.contains(what), "expected `{}`, got {} {}", what, code, text);
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Every new project passes its tests, is proven, and runs.
#[test]
fn new_projects_work_on_every_board() {
    if !arm() {
        return;
    }
    let check = |b: &Board| {
        let p = Project::new(b.name);
        let (code, text) = p.tyc(&["test"]);
        assert!(code == 0 && text.ends_with("3 passed, 0 failed\n"), "{}", text);
        let (code, text) = p.tyc(&["check", "--wcet-report"]);
        assert!(code == 0 && text.contains(&format!("clock {} MHz", b.mhz)) && text.contains("total load"), "{}", text);
        let text = p.emulate(&[&format!("on {}\n1 s\n2 s\n3 s\n4 s\n", b.name)]);
        assert!(!text.contains("warning"), "{}", text);
    };
    std::thread::scope(|s| BOARDS.iter().for_each(|b| drop(s.spawn(move || check(b)))));
}

/// The LED is where it should be, and blinks.
#[test]
fn the_led_blinks() {
    if !arm() {
        return;
    }
    let p = Project::new("discovery-f407");
    assert_eq!(p.tyc(&["build"]).0, 0);
    let log = p.0.join("log");
    let mut c = Command::new("timeout");
    c.args(["2", "qemu-system-arm", "-M", "olimex-stm32-h405", "-display", "none", "-monitor", "none", "-serial"]);
    c.args(["null", "-icount", "shift=2,sleep=off", "-kernel", "build/demo.elf", "-d", "unimp", "-D"])
        .arg(&log)
        .current_dir(&p.0)
        .output()
        .unwrap();
    let log = std::fs::read_to_string(log).unwrap();
    // PD12 is set by bit 12 and cleared by bit 28
    let writes: Vec<bool> = log
        .lines()
        .filter(|l| l.contains("device write") && l.contains("offset 0x018"))
        .map(|l| match l.rsplit("value ").next().unwrap().trim_end_matches(')') {
            _ if !l.contains("GPIOD") => panic!("{}", l),
            "0x00001000" => true,
            "0x10000000" => false,
            _ => panic!("{}", l),
        })
        .collect();
    // 100 times per second; half a second on, half a second off
    let mut runs: Vec<usize> = Vec::new();
    for (i, w) in writes.iter().enumerate() {
        match i > 0 && writes[i - 1] == *w {
            true => *runs.last_mut().unwrap() += 1,
            false => runs.push(1),
        }
    }
    assert!(runs.len() >= 4 && runs[2..runs.len() - 1].iter().all(|n| *n == 50), "{:?}", runs);
}

const PRIORITIES: &str = r#"
import board;
fsm Door initial(Shut) { state Shut -> Open; state Open -> Shut; }
struct State { door: Door, runs: i32 }
impl State { fn new() -> State { return State { door: Door::new(), runs: 1000 }; } }
static mut LOG: i32 = 0;
static mut RUNS: i32 = 0;
static mut OPEN: bool = false;
static mut SAME: i32 = 0;
@realtime @stack_max(32) @wcet_max(60) extern "C" fn pend(irq: i32);
extern "C" fn stack_left() -> i32;
extern "C" fn crash();

@realtime fn mark(n: i32) { critical { LOG = LOG * 10 + n; } }
@isr(priority = 9) fn high() { mark(9); }
@isr(priority = 5) fn low() { mark(5); pend(6); mark(6); }
@task(rate = 200[Hz]) fn fast(mut s: State) {
    s.runs = s.runs + 1;
    match s.door { Shut => s.door -> Open, Open => s.door -> Shut }
    critical { RUNS = s.runs; OPEN = s.door == Door::Open; }
}
@task(rate = 200[Hz]) fn also(mut d: Door) { if d == Door::Shut { critical { SAME = SAME + 1; } } }
@task(rate = 20[Hz]) fn slow() { let mut i = 0; mark(1); pend(8); mark(2); }

fn main() {
    let mut first = 0;
    critical { first = RUNS; }
    println("{} {}", first, 1.5[m/s]);
    board::start();
    board::start();
    let mut log = 0;
    while log == 0 { critical { log = LOG; } }
    println("log {}", log);
    let mut runs = 0;
    let mut same = 0;
    let mut open = false;
    while runs < 1040 {
        critical { runs = RUNS; same = SAME; open = OPEN; }
        board::sleep();
    }
    println("states {} {}", runs - 1000 == same, open == (runs % 2 == 1));
    println("{} {} {}", 1.0 / 3.0, 123456789, -1.0e30);
    println("free {}", stack_left());
    CRASH
    println("the end");
}
"#;
const PRIORITIES_C: &str = r#"
#ifndef TY_HOST
void pend(int32_t irq);
int32_t stack_left(void);
void crash(void);
void pend(int32_t irq) { REG(0xe000e200u + (uint32_t)irq / 32u * 4u) = 1u << (uint32_t)irq % 32u; __asm volatile("dsb\n\tisb"); }
int32_t stack_left(void) { const uint32_t *p = (const uint32_t *)0x20000000u; while (*p == 0u) p++; return (int32_t)(uint32_t)p - 0x20000000; }
void crash(void) { __asm volatile("mov sp, %0" : : "r"(0x20000000u)); REG(0x30000000u) = 1u; }
#endif
"#;

/// Handlers nest by priority, tasks have their state, the guess for the stack
/// of `main` is enough, and the program stops when `main` has crashed.
#[test]
fn priorities_states_and_crashes() {
    if !arm() {
        return;
    }
    let p = Project::new("olimex-h405");
    p.add("board/hal.c", PRIORITIES_C);
    let toml = p.read("tachyon.toml");
    p.write(
        "tachyon.toml",
        &toml.replace(
            "name = \"olimex-h405\"",
            "name = \"olimex-h405\"\ninterrupts = { EXTI0 = \"high\", EXTI2 = \"low\" }",
        ),
    );
    p.write("main.ty", &PRIORITIES.replace("CRASH", ""));
    // `slow` is interrupted by `low`, and that by `high`
    let text = p.emulate(&["0 1.5 m/s\nlog 15962\nstates true true\n0.333333 123456789 -1e+30\nfree ", "the end\n"]);
    let free: i32 = text.split("free ").nth(1).unwrap().lines().next().unwrap().parse().unwrap();
    assert!(free > 2000, "{} bytes of stack are left", free);

    // C code breaks the stack: `board_fault` runs, on a new one
    p.write("main.ty", &PRIORITIES.replace("CRASH", "crash();"));
    let hal = p.read("board/hal.c");
    p.write(
        "board/hal.c",
        &hal.replace("void board_fault(void) {", "void board_fault(void) {\n    board_serial_put('!');"),
    );
    let (code, text) = p.tyc(&["run", "--seconds", "4.5"]);
    assert!(code == 1 && text.contains("free") && text.contains("the program stopped after a fault"), "{}", text);
    assert!(!text.contains("the end") && text.matches('!').count() == 1, "{}", text);
}

#[test]
fn what_does_not_fit_a_board() {
    let p = Project::new("nucleo-f411re");
    let toml = p.read("tachyon.toml");
    let main = |text: &str| p.write("main.ty", &format!("{}\nfn main() {{}}\n", text));
    main("struct S { x: i32 }\n@task(rate = 5[Hz]) fn t(mut s: S) {}");
    p.fails(&["build"], "nothing says how the state of task `t` begins: write `fn new() -> S`");
    main("@isr(priority = 1) fn tick() {}");
    p.fails(&["build"], "`tick` is not connected: write for example `interrupts = { EXTI0 = \"tick\" }`");
    main("@realtime @wcet_max(9) extern \"C\" fn deep();\n@task(rate = 5[Hz]) fn t() { deep(); }");
    p.fails(&["build"], "the stack of `t` has no bound");
    let many: Vec<String> = (1..=7).map(|i| format!("@task(rate = {}[Hz]) fn t{}() {{}}", i, i)).collect();
    main(&many.join("\n"));
    p.fails(&["build"], "7 different rates, but there are 6 timers");
    main("@task(rate = 0.000001[Hz]) fn t() {}");
    p.fails(&["build"], "too slow for a timer");
    // the deadline is proven with the clock of the board
    main("@realtime @stack_max(8) @wcet_max(60000) extern \"C\" fn work();\n@task(rate = 2[kHz]) fn t() { work(); }");
    p.fails(&["check"], "E4302");
    p.write("tachyon.toml", &toml.replace("nucleo-f411re", "olimex-h405"));
    assert_eq!(p.tyc(&["check"]).0, 0);
    main("");
    let board = |lines: &str, what: &str| {
        p.write("tachyon.toml", &toml.replace("name = \"nucleo-f411re\"\n", lines));
        p.fails(&["build"], what);
    };
    board("name = \"uno\"\n", "tachyon.toml:7: there is no board `uno`; known are nucleo-f401re");
    board("", "tachyon.toml:6: `[board]` has no `name`");
    board("name = \"olimex-h405\"\ncrystal = 100\n", "from 4 to 26");
    board("name = \"olimex-h405\"\nclock = 100\n", "`clock` is wrong in `[board]`");
    board("name = \"olimex-h405\"\ninterrupts = { TIM5 = \"x\" }\n", "unknown interrupt `TIM5`");
    board("name = \"olimex-h405\"\ninterrupts = { ADC = \"x\" }\n", "connects ADC to `x`, which is no `@isr`");
    p.fails(&["new", "x", "--board", "uno"], "there is no board `uno`");
    p.fails(&["new", ".", "--board", "olimex-h405"], "is there already");
}

/// Tasks run at their rates, and the output comes in real time.
#[test]
fn the_emulator_keeps_the_time() {
    if !arm() {
        return;
    }
    let p = Project::new("nucleo-f401re");
    let main = "import board;
static mut A: i32 = 0;
static mut B: i32 = 0;
static mut C: i32 = 0;
@task(rate = 1[kHz]) fn a() { A = A + 1; }
@task(rate = 400[Hz]) fn b() { B = B + 1; }
@task(rate = 1[Hz]) fn c() { C = C + 1; }
fn main() {
    board::start();
    let mut s = 0;
    while s < 2 { critical { s = C; } board::sleep(); }
    let mut x = 0;
    let mut y = 0;
    critical { x = A; y = B; }
    println(\"{} {}\", x, y);
}
";
    p.write("main.ty", main);
    let start = std::time::Instant::now();
    let (_, text) = p.tyc(&["run", "--seconds", "2.5"]);
    assert!(start.elapsed().as_secs_f64() > 2.4);
    let n: Vec<i32> = text.lines().next().unwrap().split(' ').map(|x| x.parse().unwrap()).collect();
    assert!((1980..=2001).contains(&n[0]) && (794..=801).contains(&n[1]), "{}", text);
}

/// The three programs that write to a board, played by scripts.
#[cfg(unix)]
#[test]
fn flashing() {
    use std::os::unix::fs::PermissionsExt;
    if !arm() {
        return;
    }
    let p = Project::new("blackpill-f411");
    let tools = p.0.join("tools");
    std::fs::create_dir(&tools).unwrap();
    let flash = |with: &[(&str, i32)]| {
        std::fs::remove_dir_all(&tools).unwrap();
        std::fs::create_dir(&tools).unwrap();
        for (t, code) in with {
            let f = tools.join(t);
            std::fs::write(&f, format!("#!/bin/sh\necho \"{} $*\"\nexit {}\n", t, code)).unwrap();
            std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        // only what is needed to build, and these
        for t in ["arm-none-eabi-gcc", "arm-none-eabi-objcopy"] {
            let at = Command::new("which").arg(t).output().unwrap().stdout;
            std::os::unix::fs::symlink(String::from_utf8(at).unwrap().trim(), tools.join(t)).unwrap();
        }
        let mut c = Command::new(env!("CARGO_BIN_EXE_tyc"));
        let out = c.arg("flash").current_dir(&p.0).env("PATH", format!("{}:/bin", tools.display())).output().unwrap();
        (
            out.status.success(),
            String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr),
        )
    };
    let (ok, text) = flash(&[("st-flash", 0), ("openocd", 0)]);
    assert!(
        ok && text.contains("st-flash --reset write build/demo.bin 0x08000000\n") && !text.contains("openocd"),
        "{}",
        text
    );
    let (ok, text) = flash(&[("st-flash", 1), ("openocd", 0)]);
    let program =
        "openocd -f interface/stlink.cfg -f target/stm32f4x.cfg -c program {build/demo.elf} verify reset exit\n";
    assert!(ok && text.contains(program), "{}", text);
    let (ok, text) = flash(&[("dfu-util", 0)]);
    assert!(ok && text.contains("dfu-util -a 0 -d 0483:df11 -s 0x08000000:leave -D build/demo.bin\n"), "{}", text);
    let (ok, text) = flash(&[("dfu-util", 1)]);
    assert!(!ok && text.contains("dfu-util could not write to the board"), "{}", text);
}

/// Registers that behave like those of the chip, for clocks, pins and pulses.
const CHIP: &str = r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint32_t cells[0x30000 / 4], gpio[0x3000 / 4];
static bool crystal;
static uint32_t *reg(uint32_t a) {
    if (a >= 0x40020000u && a < 0x40023000u) return &gpio[(a - 0x40020000u) / 4];
    if (a < 0x40000000u || a >= 0x40030000u) { printf("wrong address %x\n", a); exit(1); }
    uint32_t *c = &cells[(a - 0x40000000u) / 4], *cr = &cells[0x23800 / 4], *cfgr = cr + 2;
    if (*cr & 1u << 16 && crystal) *cr |= 1u << 17;
    if (*cr & 1u << 24) *cr |= 1u << 25;
    *cfgr = (*cfgr & ~0xcu) | (*cfgr & 3u) << 2;
    return c;
}
#define REG(address) (*reg(address))
static void board_halt(void) { printf("halt\n"); exit(1); }
"#;
const CHIP_MAIN: &str = r#"
int main(int argc, char **argv) {
    (void)argv;
    crystal = argc == 1;
    cells[0x23800 / 4] = 0x83u;
    cells[0x23804 / 4] = 0x24003010u;
    board_clock();
    uint32_t cr = REG(0x40023800u), pll = REG(0x40023804u), cfgr = REG(0x40023808u);
    uint32_t in = pll >> 22 & 1u ? BOARD_CRYSTAL * 1000000u : 16000000u;
    uint32_t vco = in / (pll & 63u) * (pll >> 6 & 511u), sys = vco / ((pll >> 16 & 3u) * 2u + 2u);
    uint32_t p1 = cfgr >> 10 & 7u, p2 = cfgr >> 13 & 7u;
    uint32_t bus1 = p1 & 4u ? sys >> ((p1 & 3u) + 1u) : sys, bus2 = p2 & 4u ? sys >> ((p2 & 3u) + 1u) : sys;
    printf("%u %u %u %u %u %u %u %u ", in / (pll & 63u), vco, sys, bus1, bus2, p1 & 4u ? bus1 * 2u : bus1, p2 & 4u ? bus2 * 2u : bus2,
           REG(0x40023c00u) & 15u);
    printf("%u %u %u %u ", cr >> 18 & 1u, pll >> 28 & 7u, REG(0x40007000u) >> 14 & 3u, cfgr & 0xcu);
    printf("%d\n", bus1 == board_bus1_hz && bus2 == board_bus2_hz && (p1 & 4u ? bus1 * 2u : bus1) == board_timer_hz);
    board_init();
    uint32_t serial = SERIAL, clock = serial == 0x40011000u ? bus2 : bus1;
    uint32_t tx = serial == 0x40011000u ? 9u : 2u;
    printf("%u %u %u ", clock / REG(serial + 8u), REG(0x40020000u) >> tx * 2u & 3u, REG(0x40020020u + tx / 8u * 4u) >> tx % 8u * 4u & 15u);
    board_pwm_start(400.0f);
    uint32_t tick = board_timer_hz / (REG(TIM3 + 0x28u) + 1u);
    printf("%u %u ", tick, tick / (REG(TIM3 + 0x2cu) + 1u));
    float widths[] = {1500.0f, -3.0f, 1e30f, 0.0f / 0.0f, 999.9f};
    for (int i = 0; i < 5; i++) { board_pwm_write(i, widths[i]); printf("%u ", REG(TIM3 + 0x34u + 4u * ((uint32_t)i & 3u))); }
    board_fault();
    printf("%u ", REG(TIM3 + 0x34u) + REG(TIM3 + 0x38u) + REG(TIM3 + 0x3cu) + REG(TIM3 + 0x40u));
    board_pin_mode(2, 13, 1);
    board_pin_write(2, 13, false);
    printf("%x %x %x %x\n", REG(0x40020800u), REG(0x4002080cu), REG(0x40020818u), REG(0x40023830u) & 0xffu);
    return 0;
}
"#;

#[test]
fn clocks_and_pins_are_within_the_limits_of_the_chip() {
    if !arm() {
        return;
    }
    for b in BOARDS {
        let p = Project::new(b.name);
        assert_eq!(p.tyc(&["build"]).0, 0);
        let c = p.read("build/firmware.c");
        let part = |from: &str, to: &str| {
            let i = c.find(from).unwrap_or_else(|| panic!("no {}", from));
            c[i..i + c[i..].find(to).unwrap()].to_string()
        };
        let defines = part("#define BOARD_CRYSTAL", "\n\n#define REG");
        let clock = part("static bool board_wait", "static void board_main");
        let hal = p.read("board/hal.c").replace("#define REG(address) (*(volatile uint32_t *)(address))\n", "");
        let hal = hal.replace(
            "extern const uint32_t board_cpu_hz, board_bus1_hz, board_bus2_hz, board_timer_hz;\nextern bool board_emulated;\n",
            "",
        );
        let hal = hal.replace("volatile uint32_t *af", "uint32_t *af").replace("__asm volatile(\"wfi\");", "");
        let all = format!("{}{}\nstatic bool board_emulated;\n{}\n{}\n{}", CHIP, defines, clock, hal, CHIP_MAIN);
        p.write("chip.c", &all);
        let out =
            Command::new("cc").args(["-std=c11", "-O1", "-o", "chip", "chip.c"]).current_dir(&p.0).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        for crystal in [true, false] {
            let mut run = Command::new(p.0.join("chip"));
            let out = if crystal { run.output() } else { run.arg("none").output() };
            let text = String::from_utf8(out.unwrap().stdout).unwrap();
            let lines: Vec<Vec<&str>> = text.lines().map(|l| l.split_whitespace().collect()).collect();
            assert_eq!(lines.len(), 2, "{}: {}", b.name, text);
            let n: Vec<u32> = lines[0].iter().map(|x| x.parse().unwrap()).collect();
            let m = 1_000_000;
            // RM0090, RM0383, RM0390: limits of the PLL, buses and flash at 3.3 V
            assert!((m..=2 * m).contains(&n[0]) && (100 * m..=432 * m).contains(&n[1]), "{}: {}", b.name, text);
            assert_eq!(n[2], b.mhz * m);
            let (max1, max2) = if b.mhz > 100 { (42, 84) } else { (50, 100) };
            assert!(n[3] <= max1 * m && n[4] <= max2 * m && n[4] / 4 <= 36 * m, "{}: {}", b.name, text);
            assert!(n[7] >= (b.mhz - 1) / 30, "{}: {}", b.name, text);
            assert_eq!((n[8] == 1, n[9]), (b.bypass, 2));
            assert!(b.mhz != 100 || n[10] == 3);
            assert_eq!((n[11], n[12]), (8, 1), "{}: {}", b.name, text);
            let baud: f64 = lines[1][0].parse().unwrap();
            assert!((baud / 115200.0 - 1.0).abs() < 0.01, "{}: {}", b.name, text);
            // PA9 or PA2 as output of the serial port, 400 Hz in microseconds,
            // widths, no pulses after a fault, PC13 as input with pull-up
            let rest = "2 7 1000000 400 999 0 2500 0 999 0 0 4000000 20000000";
            let rest = rest.replacen(" 999 0 2500 0 999", " 1500 0 2500 0 999", 1);
            assert_eq!(lines[1][1..14].join(" "), rest, "{}: {}", b.name, text);
        }
    }
}

/// The two lines of an I2C bus with a device on them that has 128 registers.
/// Writes to pins take effect at the next access to any register of the chip.
const WIRES: &str = r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MHZ @MHZ@u
const uint32_t board_cpu_hz = MHZ * 1000000u, board_bus1_hz = 1u, board_bus2_hz = 1u, board_timer_hz = 1u;
bool board_emulated;
static uint32_t cells[0x30000 / 4], core[4], set;
static uint32_t now;
/* what each side lets go (1) or pulls low (0) */
static bool scl_m = true, sda_m = true, scl_s = true, sda_s = true, scl = true, sda = true;
static uint32_t last_scl, last_sda, shortest_low = ~0u, shortest_high = ~0u, starts, stops, conditions;
/* the device */
static uint8_t regs[128];
static uint32_t phase, bits, shift, pointer; /* 0 idle, 1 address, 2 register, 3 write, 4 read */
static bool acking, present = true, moved;
static uint32_t stretch, held_until;

static void edge_scl(void) {
    if (scl) {
        if (now - last_scl < shortest_low && starts) shortest_low = now - last_scl;
        if (phase == 0 || acking) {
            if (phase == 4 && acking && sda) phase = 0; /* the master wants no more */
        } else if (phase != 4) {
            shift = shift << 1 | sda;
            bits++;
        } else bits++;
    } else {
        if (now - last_scl < shortest_high && starts) shortest_high = now - last_scl;
        if (stretch) { scl_s = false; held_until = now + stretch; }
        if (phase == 0) { sda_s = true; }
        else if (acking) {
            acking = false;
            bits = 0;
            sda_s = phase == 4 ? regs[pointer & 127] >> 7 & 1 : true;
        } else if (bits == 8) {
            acking = true;
            if (phase == 1) {
                if (!present || shift >> 1 != 0x68u) { phase = 0; sda_s = true; return; }
                phase = shift & 1u ? 4 : 2;
                sda_s = false;
            } else if (phase == 2) { pointer = shift; phase = 3; sda_s = false; }
            else if (phase == 3) { regs[pointer++ & 127] = (uint8_t)shift; sda_s = false; }
            else { pointer++; sda_s = true; }
            shift = 0;
        } else if (phase == 4) sda_s = regs[pointer & 127] >> (7 - bits) & 1;
    }
    last_scl = now;
}
static void settle(void) {
    if (set) {
        if (set & 1u << 8) scl_m = true;
        if (set & 1u << 24) scl_m = false;
        if (set & 1u << 9) sda_m = true;
        if (set & 1u << 25) sda_m = false;
        set = 0;
    }
    if (!scl_s && now >= held_until) scl_s = true;
    for (int i = 0; i < 4; i++) {
        bool c = scl_m && scl_s, d = sda_m && sda_s;
        if (c != scl) { scl = c; edge_scl(); }
        else if (d != sda) {
            sda = d;
            if (scl) {
                conditions++;
                if (now - last_scl < 6u * MHZ / 10u) { printf("condition too early\n"); exit(1); }
                if (!sda) { starts++; phase = 1; bits = 0; shift = 0; acking = false; sda_s = true; }
                else { stops++; phase = 0; sda_s = true; }
            }
            last_sda = now;
        }
    }
}
static uint32_t *reg(uint32_t a) {
    settle();
    now += 6;
    if (a == 0x40020418u) return &set;
    if (a == 0x40020410u) { cells[0x20410 / 4] = (uint32_t)scl << 8 | (uint32_t)sda << 9; }
    if (a == 0xe0001004u) { core[0] = now; return &core[0]; }
    if (a == 0xe000edfcu) return &core[1];
    if (a == 0xe0001000u) return &core[2];
    if (a < 0x40000000u || a >= 0x40030000u) { printf("wrong address %x\n", a); exit(1); }
    return &cells[(a - 0x40000000u) / 4];
}
#define REG(address) (*reg(address))
"#;
const WIRES_MAIN: &str = r#"
static void show(const char *what, bool ok) {
    settle();
    printf("%s %d %d%d\n", what, ok, scl, sda);
}
int main(void) {
    for (int i = 0; i < 128; i++) regs[i] = (uint8_t)(i * 37 + 11);
    regs[0x75] = 0x68;
    show("closed", board_i2c_read(0x68, 0, 1));
    board_i2c_open();
    printf("pins %x %x %x\n", REG(0x40020400u) >> 16 & 15u, REG(0x40020404u), REG(0x4002040cu) >> 16 & 15u);
    show("who", board_i2c_read(0x68, 0x75, 1));
    printf("%x\n", (unsigned)board_i2c_byte(0));
    uint32_t begin = now;
    bool ok = board_i2c_read(0x68, 0x3b, 14), same = true;
    uint32_t cost = now - begin;
    for (int i = 0; i < 14; i++) same = same && board_i2c_byte(i) == regs[0x3b + i];
    show("block", ok && same);
    show("write", board_i2c_write(0x68, 0x6b, 0xa5));
    printf("%x %x\n", regs[0x6b], regs[0x6c] == (uint8_t)(0x6c * 37 + 11));
    show("again", board_i2c_read(0x68, 0x6a, 2) && board_i2c_byte(1) == 0xa5);
    show("other", board_i2c_read(0x69, 0, 1));
    show("other", board_i2c_write(0x69, 0, 1));
    show("much", board_i2c_read(0x68, 0, 15));
    printf("bus %d %d\n", starts, stops);
    present = false;
    show("gone", board_i2c_read(0x68, 0, 1));
    present = true;
    show("back", board_i2c_read(0x68, 0x75, 1) && board_i2c_byte(0) == 0x68);
    /* the program was reset while the device sent a 0 */
    scl_m = false; settle();
    phase = 4; bits = 3; pointer = 1; regs[1] = 0; sda_s = false; acking = false; settle();
    now += 1000; scl_m = true; settle();
    printf("low %d\n", sda);
    now += 1000;
    show("stuck", board_i2c_read(0x68, 0x75, 1) && board_i2c_byte(0) == 0x68);
    printf("times %d %d\n", shortest_low >= 13u * MHZ / 10u, shortest_high >= 6u * MHZ / 10u);
    /* a slow device, and one that never lets go */
    stretch = 3u * MHZ;
    show("slow", board_i2c_read(0x68, 0x75, 1) && board_i2c_byte(0) == 0x68);
    begin = now;
    stretch = 100000000u;
    ok = board_i2c_read(0x68, 0x3b, 14);
    uint32_t worst = now - begin;
    printf("held %d\n", ok);
    printf("cost %u %u\n", cost, worst);
    return 0;
}
"#;

/// Sensors: every bit goes over the lines as the standard for 400 kHz says, and
/// nothing that a device does can hold up the program for longer than promised.
#[test]
fn a_device_on_the_i2c_bus() {
    for b in BOARDS {
        let p = Project::new(b.name);
        let hal = p.read("board/hal.c").replace("#define REG(address) (*(volatile uint32_t *)(address))\n", "");
        let hal = hal.replace("volatile uint32_t *af", "uint32_t *af").replace("__asm volatile(\"wfi\");", "");
        p.write("wires.c", &format!("{}{}{}", WIRES.replace("@MHZ@", &b.mhz.to_string()), hal, WIRES_MAIN));
        let out =
            Command::new("cc").args(["-std=c11", "-O1", "-o", "wires", "wires.c"]).current_dir(&p.0).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let out = Command::new(p.0.join("wires")).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        // after each transfer both lines are free
        let want = "closed 0 11\npins 5 300 5\nwho 1 11\n68\nblock 1 11\nwrite 1 11\na5 1\nagain 1 11\nother 0 11\nother 0 11\n\
                    much 0 11\nbus 9 6\ngone 0 11\nback 1 11\nlow 0\nstuck 1 11\ntimes 1 1\nslow 1 11\nheld 0\ncost ";
        assert!(text.starts_with(want), "{}: {}", b.name, text);
        let cost: Vec<u32> =
            text.rsplit("cost ").next().unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let hal = p.read("board.ty");
        let limit = hal.split("@wcet_max(").find(|x| x.contains("board_i2c_read(")).unwrap();
        let limit: u32 = limit.split(')').next().unwrap().parse().unwrap();
        assert!(cost.iter().all(|c| *c < limit * 9 / 10), "{}: {:?} of {}", b.name, cost, limit);
        // half a millisecond, as board.ty says
        assert!((400..560).contains(&(cost[0] / b.mhz)), "{}: {} us", b.name, cost[0] / b.mhz);
    }
}

/// A radio receiver: what DMA writes into the ring comes out once and in order.
#[test]
fn bytes_from_a_receiver() {
    const FAKE: &str = r#"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
const uint32_t board_cpu_hz = @MHZ@000000u, board_bus1_hz = @BUS1@000000u, board_bus2_hz = @BUS2@000000u, board_timer_hz = 1u;
bool board_emulated;
static uint32_t cells[0x30000 / 4], core;
static uint32_t *reg(uint32_t a) {
    if (a >= 0xe0000000u) return &core;
    if (a < 0x40000000u || a >= 0x40030000u) { printf("wrong address %x\n", a); exit(1); }
    return &cells[(a - 0x40000000u) / 4];
}
#define REG(address) (*reg(address))
"#;
    const MAIN: &str = r#"
static uint32_t at;
static void send(uint32_t n) {
    static uint8_t next;
    while (n--) {
        received[at] = next;
        next = (uint8_t)(next * 5 + 3);
        at = (at + 1) % 256;
        /* it counts down, and shows 256 again after 1 */
        REG(DMA + 4u) = 256 - at;
    }
}
int main(void) {
    printf("%d ", board_receiver_next());
    board_receiver_open(0.0f / 0.0f);
    board_receiver_open(1.0f);
    printf("%d ", board_receiver_next());
    board_receiver_open(420000.0f);
    uint32_t pin = RECEIVER == 0x40011000u ? 10u : 3u, clock = RECEIVER == 0x40011000u ? board_bus2_hz : board_bus1_hz;
    printf("%x %x %u %u %x %x ", REG(DMA), RECEIVER, REG(0x40020000u) >> pin * 2 & 3u, REG(0x40020020u + pin / 8 * 4) >> pin % 8 * 4 & 15u,
           REG(RECEIVER + 0xcu), REG(RECEIVER + 0x14u));
    printf("%d %d %x ", REG(DMA + 8u) == RECEIVER + 4u, REG(DMA + 0xcu) == (uint32_t)(uintptr_t)received, REG(RCC + 0x30u) >> 21 & 3u);
    double baud = (double)clock / REG(RECEIVER + 8u);
    printf("%d %d %d\n", baud > 420000 * 0.995 && baud < 420000 * 1.005, REG(DMA + 4u) == 256u, RECEIVER != SERIAL);
    uint8_t want = 0;
    uint32_t sizes[] = {0, 1, 255, 3, 200, 100, 0, 255, 255, 26, 26};
    for (int k = 0; k < 11; k++) {
        send(sizes[k]);
        for (uint32_t i = 0; i < sizes[k]; i++) {
            if (board_receiver_next() != want) { printf("wrong byte\n"); return 1; }
            want = (uint8_t)(want * 5 + 3);
        }
        if (board_receiver_next() != -1) { printf("too many\n"); return 1; }
    }
    printf("all\n");
    return 0;
}
"#;
    for b in BOARDS {
        let p = Project::new(b.name);
        let hal = p.read("board/hal.c").replace("#define REG(address) (*(volatile uint32_t *)(address))\n", "");
        let hal = hal.replace("volatile uint32_t *af", "uint32_t *af").replace("__asm volatile(\"wfi\");", "");
        let (bus1, bus2) = match b.mhz {
            168 => (42, 84),
            100 => (50, 100),
            _ => (42, 84),
        };
        let fake = FAKE.replace("@MHZ@", &b.mhz.to_string()).replace("@BUS1@", &bus1.to_string());
        p.write("receiver.c", &format!("{}{}{}", fake.replace("@BUS2@", &bus2.to_string()), hal, MAIN));
        let out =
            Command::new("cc").args(["-std=c11", "-O1", "-o", "r", "receiver.c"]).current_dir(&p.0).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let out = Command::new(p.0.join("r")).output().unwrap();
        // USART2 with DMA1, or USART1 with DMA2
        let (usart, dma) = if b.serial == 1 { ("40004400", 1) } else { ("40011000", 2) };
        let want = format!("-1 -1 8000501 {} 2 7 2004 40 1 1 {} 1 1 1\nall\n", usart, dma);
        assert_eq!(String::from_utf8(out.stdout).unwrap(), want, "{}", b.name);
    }
}

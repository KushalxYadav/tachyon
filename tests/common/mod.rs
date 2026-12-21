//! Running C on an emulated Cortex-M4F (`arm-none-eabi-gcc`, newlib, QEMU).

use std::path::Path;
use std::process::Command;

const LINKER_SCRIPT: &str = "
MEMORY { F (rx) : ORIGIN = 0, LENGTH = 4M  R (rwx) : ORIGIN = 0x20000000, LENGTH = 4M }
_estack = 0x20400000;
SECTIONS {
 .text : { KEEP(*(.vec)) *(.text*) *(.rodata*) } > F
 .ARM.exidx : { *(.ARM.exidx*) } > F
 .data : ALIGN(4) { _sdata = .; *(.data*) . = ALIGN(4); _edata = .; } > R AT> F
 _sidata = LOADADDR(.data);
 .bss : ALIGN(4) { _sbss = .; *(.bss*) *(COMMON) . = ALIGN(4); _ebss = .; end = .; } > R
}
";

/// Start-up code, and output through semihosting: `put(s)` and `num(v)`.
pub const CORTEX_M_RUNTIME: &str = "static void put(const char *s) { register int r0 __asm(\"r0\") = 4; register const char *r1 __asm(\"r1\") = s;
    __asm volatile(\"bkpt 0xab\" : \"+r\"(r0) : \"r\"(r1) : \"memory\"); }
static void num(uint32_t v) { char b[12]; int i = 11; b[i] = 0; do b[--i] = (char)('0' + v % 10); while (v /= 10); put(b + i); put(\" \"); }
static void quit(void) { register int r0 __asm(\"r0\") = 0x18; register int r1 __asm(\"r1\") = 0x20026;
    __asm volatile(\"bkpt 0xab\" :: \"r\"(r0), \"r\"(r1)); for (;;) { } }
static void fault(void) { put(\"FAULT\\n\"); quit(); }
extern uint32_t _estack, _sidata, _sdata, _edata, _sbss, _ebss;
int main(void);
void Reset(void) { *(volatile uint32_t *)0xE000ED88 |= 0xFu << 20; __asm volatile(\"dsb\\nisb\");
    for (volatile uint32_t *s = &_sidata, *d = &_sdata; d < &_edata;) *d++ = *s++;
    for (volatile uint32_t *d = &_sbss; d < &_ebss;) *d++ = 0;
    ((volatile uint32_t *)0xE000E010)[1] = 0xFFFFFF; ((volatile uint32_t *)0xE000E010)[0] = 5; main(); quit(); }
__attribute__((section(\".vec\"), used)) void *const vectors[] = { &_estack, Reset, fault, fault, fault, fault, fault };
";

fn have(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Whether the emulated target can be used; with `REQUIRE_ARM` it must be.
pub fn cortex_m_tools() -> bool {
    let ok = have("arm-none-eabi-gcc") && have("qemu-system-arm");
    if !ok {
        assert!(std::env::var("REQUIRE_ARM").is_err(), "arm-none-eabi-gcc and qemu-system-arm are required");
        eprintln!("skipped: arm-none-eabi-gcc or qemu-system-arm not installed");
    }
    ok
}

/// Builds `c`, which must contain `CORTEX_M_RUNTIME`, and returns its output.
pub fn run_on_cortex_m(dir: &Path, c: &str, cflags: &[&str], qemu: &[&str]) -> String {
    let (src, exe, ld) = (dir.join("t.c"), dir.join("t.elf"), dir.join("t.ld"));
    std::fs::write(&src, c).unwrap();
    std::fs::write(&ld, LINKER_SCRIPT).unwrap();
    let out = Command::new("arm-none-eabi-gcc")
        .args(cflags)
        .args(["-mcpu=cortex-m4", "-mthumb", "-mfpu=fpv4-sp-d16", "-mfloat-abi=hard", "-nostartfiles"])
        .args(["--specs=nosys.specs", "-T"])
        .arg(&ld)
        .arg(&src)
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let run = Command::new("qemu-system-arm")
        .args(["-M", "mps2-an386", "-nographic", "-monitor", "none", "-serial", "none"])
        .args(qemu)
        .args(["-semihosting-config", "enable=on,target=native", "-kernel"])
        .arg(&exe)
        .output()
        .unwrap();
    String::from_utf8_lossy(&run.stdout).into_owned() + &String::from_utf8_lossy(&run.stderr)
}

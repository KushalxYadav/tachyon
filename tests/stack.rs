//! The stack bound for the whole program and `--stack-size` (E4007).

use tachyon::driver::{analyze, Analysis, Options};
use tachyon::hir::Target;

const HAL: &str = "@realtime @stack_max(100) extern \"C\" fn hal();
@realtime extern \"C\" fn unknown();\n";

fn run(src: &str, stack_size: Option<u64>) -> Analysis {
    analyze("t.ty", &(HAL.to_string() + src), &Options { stack_size, ..Options::default() })
}

fn total(src: &str) -> Option<u64> {
    let a = run(src, None);
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    a.rt.unwrap().program.unwrap().total
}

/// The rendered E4007, if that is the only error.
fn error(src: &str, stack_size: u64) -> Option<String> {
    let a = run(src, Some(stack_size));
    assert!(a.diags.items.iter().all(|d| d.code == "E4007"), "{}", a.file.render_all(&a.diags));
    (!a.ok()).then(|| a.file.render_all(&a.diags))
}

#[test]
fn levels_add_up() {
    // a frame is 40 bytes, the extern 100, and an interrupt entry 108
    assert_eq!(total("fn main() { hal(); }"), Some(140));
    assert_eq!(total("fn main() { } @isr(priority = 1) fn a() { hal(); }"), Some(40 + 108 + 140));
    let tasks =
        |r| format!("fn main() {{ }} @task(rate = 10[Hz]) fn a() {{ hal(); }} @task(rate = {}[Hz]) fn b() {{ }}", r);
    assert_eq!(total(&tasks("20")), Some(40 + 108 + 140 + 108 + 40));
    // the same rate, in another unit: only the deeper of the two counts
    assert_eq!(total(&tasks("10")), Some(40 + 108 + 140));
    // tasks and handlers never share a level; without `main` nothing is below
    assert_eq!(total("@task(rate = 5[Hz]) fn a() { } @isr(priority = 5) fn b() { }"), Some(40 + 108 + 40));
    // the hooks of `critical` count as a call
    assert_eq!(total("fn main() { critical { } }"), Some(48 + 32));
}

#[test]
fn what_has_no_bound_is_unknown() {
    let why = |src: &str| error(src, 1 << 40).expect("no error");
    assert!(why("fn main() { println(\"x\"); }").contains("stack: `main` prints"));
    assert!(why("fn p() { println(\"x\"); } fn main() { p(); }").contains("stack: `p` prints"));
    assert!(why("fn r(n: i32) { if n > 0 { r(n - 1); } } fn main() { r(3); }").contains("stack: `r` is recursive"));
    assert!(why("fn main() { unknown(); }").contains("stack: `unknown` has no @stack_max"));
    // one handler without a bound, next to a deeper one of the same priority
    let e = why("@isr(priority = 1) fn a() { unknown(); } @isr(priority = 1) fn b() { hal(); }");
    assert!(e.contains("handler `a` (priority 1)") && e.contains("unknown: `unknown` has no @stack_max"), "{}", e);
    assert_eq!(total("fn main() { println(\"x\"); }"), None);
}

#[test]
fn the_stack_size_is_checked() {
    let src = "fn main() { hal(); } @isr(priority = 3) fn tick() { }";
    assert_eq!(total(src), Some(288));
    assert_eq!(error(src, 288), None);
    let e = error(src, 287).unwrap();
    for part in
        ["may need 288 bytes of stack, but has 287", "`main`  ", "interrupt entry  ", "handler `tick` (priority 3)"]
    {
        assert!(e.contains(part), "{}", e);
    }
}

#[test]
fn a_host_has_no_program_stack() {
    let o = Options { target: Target::HOST, stack_size: Some(1), ..Options::default() };
    let a = analyze("t.ty", "fn main() { } @isr(priority = 1) fn a() { }", &o);
    assert!(a.ok() && a.rt.unwrap().program.is_none());
}

#[test]
fn the_command_line_takes_a_size() {
    let tyc = |size: &str, target: &str| {
        let args = ["check", "examples/adc_isr.ty", "--stack-size", size, "--target", target];
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_tyc")).args(args).output().unwrap();
        String::from_utf8(out.stderr).unwrap()
    };
    assert!(tyc("4K", "cortex-m").contains("E4007"));
    assert!(tyc("4K", "cortex-m").contains("448 B more than `main`"));
    assert!(tyc("4096", "host").contains("does not apply to target `host`"));
    for bad in ["0", "-1", "4KB", "x", "99999999999999999999", "18014398509481984K"] {
        assert!(tyc(bad, "cortex-m").contains("expects bytes"), "{}", bad);
    }
}

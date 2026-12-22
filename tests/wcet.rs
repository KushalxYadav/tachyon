//! Properties of the WCET estimator and the schedulability check.

use tachyon::driver::{analyze, Options};
use tachyon::hir::Target;

fn cycles(src: &str, func: &str, target: Target) -> Option<u64> {
    let a = analyze("t.ty", src, &Options { target, ..Options::default() });
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let p = a.program.as_ref().unwrap();
    let fid = p.fns.iter().position(|f| f.name == func).unwrap();
    a.wcet.as_ref().unwrap().fns[fid].cycles
}

fn loop_fn(n: u32) -> String {
    format!("@realtime fn f(x: i32) -> i32 {{ let mut a = 0; for i in 0..{} {{ a = a + x; }} return a; }}", n)
}

#[test]
fn loops_scale_linearly_with_their_bound() {
    let t = Target::CORTEX_M;
    let c10 = cycles(&loop_fn(10), "f", t).unwrap();
    let c20 = cycles(&loop_fn(20), "f", t).unwrap();
    let c30 = cycles(&loop_fn(30), "f", t).unwrap();
    assert!(c20 > c10);
    assert_eq!(c30 - c20, c20 - c10, "each extra 10 iterations must cost the same");
}

#[test]
fn branches_take_the_worst_side() {
    let t = Target::CORTEX_M;
    let both = "@realtime fn f(c: bool, x: f64) -> f64 { if c { return x / 3.0 / 3.0; } else { return x; } }";
    let slow =
        "@realtime fn f(c: bool, x: f64) -> f64 { if c { return x / 3.0 / 3.0; } else { return x / 3.0 / 3.0; } }";
    let fast = "@realtime fn f(c: bool, x: f64) -> f64 { if c { return x; } else { return x; } }";
    assert_eq!(cycles(both, "f", t), cycles(slow, "f", t));
    assert!(cycles(both, "f", t) > cycles(fast, "f", t));
}

#[test]
fn callee_costs_are_charged() {
    let t = Target::CORTEX_M;
    let src = "@realtime fn g(x: f32) -> f32 { return x * x; }
               @realtime fn f(x: f32) -> f32 { return g(x) + g(x); }";
    let g = cycles(src, "g", t).unwrap();
    let f = cycles(src, "f", t).unwrap();
    assert!(f > 2 * g, "f ({}) must include two calls of g ({})", f, g);
}

#[test]
fn unbounded_constructs_have_no_estimate() {
    let t = Target::CORTEX_M;
    assert_eq!(cycles("fn f(n: i32) { let mut i = 0; while i < n { i = i + 1; } }", "f", t), None);
    assert_eq!(cycles("fn f() { println(\"x\"); }", "f", t), None);
    assert_eq!(cycles("fn f(n: i32) -> i32 { if n < 1 { return 0; } return f(n - 1); }", "f", t), None);
}

#[test]
fn cost_model_reflects_the_target() {
    // Cortex-M4F emulates f64 in software; a host FPU does not.
    let src = "@realtime fn f(x: f64) -> f64 { return x / 3.0; }";
    let m4 = cycles(src, "f", Target::CORTEX_M).unwrap();
    let host = cycles(src, "f", Target::HOST).unwrap();
    assert!(m4 > host);
}

const TASKS: &str = "
@realtime @wcet_max(5000) extern \"C\" fn read_sensors() -> f32;
@task(rate = 1[kHz]) fn fast() { let x = read_sensors(); }
@task(rate = 100[Hz]) fn slow() { let mut s: f32 = 0.0; loop(max = 50) { s = s + read_sensors(); } }
";

fn sched(src: &str, mhz: f64) -> Vec<&'static str> {
    let a = analyze("t.ty", src, &Options { target: Target::CORTEX_M, cpu_mhz: Some(mhz), ..Options::default() });
    a.diags.items.iter().map(|d| d.code).collect()
}

#[test]
fn schedulability_depends_on_the_clock() {
    // ~5k cycles at 1 kHz + ~250k cycles at 100 Hz ≈ 30M cycles/s
    assert!(sched(TASKS, 10.0).contains(&"E4302"), "10 MHz must be overloaded");
    assert!(sched(TASKS, 168.0).is_empty(), "168 MHz must be schedulable");
}

#[test]
fn unbounded_task_is_rejected_when_a_clock_is_given() {
    let src = "@realtime extern \"C\" fn mystery();\n@task(rate = 10[Hz]) fn t() { mystery(); }";
    assert_eq!(sched(src, 100.0), vec!["E4302"]);
    // without a clock the task set is not checked
    let a = analyze("t.ty", src, &Options::default());
    assert!(a.ok());
}

/// Name, response, and the longest wait for a `critical` section: cycles, where.
type Row = (String, u64, Option<(u64, String)>);

/// Response times at 1 MHz, by name, in cycles; `t.ty` must be accepted.
/// `w` takes 94 cycles, 100 with the call.
fn responses(src: &str) -> Vec<Row> {
    let src = format!("@realtime @wcet_max(94) extern \"C\" fn w();\n{}", src);
    let a = analyze("t.ty", &src, &Options { cpu_mhz: Some(1.0), ..Options::default() });
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let name = |f: usize| a.program.as_ref().unwrap().fns[f].name.clone();
    let all = &a.wcet.as_ref().unwrap().responses;
    all.iter().map(|r| (name(r.func), r.cycles, r.blocked.map(|(n, f)| (n, name(f))))).collect()
}

/// A run costs its cycles and 60 for the interrupt; entering a function is 6.
const RUN: u64 = 100 + 6 + 60;

#[test]
fn responses_count_everything_that_can_get_in_the_way() {
    let one = |src: &str| responses(src).pop().unwrap();
    assert_eq!(one("@task(rate = 100[Hz]) fn a() { w(); }"), ("a".into(), RUN, None));
    // `main` never ends, but its critical section does
    let main = "fn main() { loop { while true { critical { w(); } } } }";
    let blocked = Some((106, "main".to_string()));
    assert_eq!(one(&format!("{} @task(rate = 100[Hz]) fn a() {{ w(); }}", main)), ("a".into(), RUN + 106, blocked));
    // a function that only C can call may be running in the background
    let blocked = Some((106, "c".to_string()));
    assert_eq!(
        one("fn c() { critical { w(); } } @task(rate = 100[Hz]) fn a() { w(); }"),
        ("a".into(), RUN + 106, blocked)
    );

    // the slow task waits for the fast one, which waits for a critical
    // section of the slow one, also when it is in a function that it calls
    let help = "@realtime fn help() { critical { w(); } }";
    let got = responses(&format!(
        "{} @task(rate = 10[Hz]) fn slow() {{ help(); }} @isr(priority = 1, rate = 1[kHz]) fn fast() {{ w(); }}",
        help
    ));
    let slow = 106 + 6 + 6 + 6 + 60; // the call counts on both sides
    assert_eq!(got, [("fast".into(), RUN + 106, Some((106, "help".into()))), ("slow".into(), slow + RUN, None)]);
    // a critical section of the fast one holds up nobody who would not wait anyway
    let got = responses(&format!(
        "{} @task(rate = 10[Hz]) fn slow() {{ w(); }} @isr(priority = 1, rate = 1[kHz]) fn fast() {{ help(); }}",
        help
    ));
    assert_eq!(got, [("fast".into(), slow, None), ("slow".into(), slow + RUN, None)]);

    // equal priorities wait for each other; three runs of `f` fit into one of `s`
    let got = responses(
        "@isr(priority = 2, rate = 100[Hz]) fn a() { w(); } @isr(priority = 2, rate = 50[Hz]) fn b() { w(); }",
    );
    assert!(got.iter().all(|r| r.1 == 2 * RUN), "{:?}", got);
    let got = responses("@task(rate = 1[kHz]) fn f() { w(); } @task(rate = 10[Hz]) fn s() { loop(max = 20) { w(); } }");
    assert_eq!(got[1].1, 20 * 103 + 2 + 6 + 60 + 3 * RUN);
}

#[test]
fn a_deadline_can_be_missed_at_a_low_load() {
    let src = |body| {
        format!(
            "@realtime @wcet_max(5000) extern \"C\" fn log();
        @isr(priority = 1, rate = 1[kHz]) fn tick() {{ }}
        @task(rate = 1[Hz]) fn slow() {{ {} }}",
            body
        )
    };
    assert_eq!(sched(&src("log();"), 1.0), Vec::<&str>::new());
    assert_eq!(sched(&src("critical { log(); }"), 1.0), ["E4302"]);
    assert_eq!(sched(&src("critical { log(); }"), 10.0), Vec::<&str>::new());
}

#[test]
fn critical_sections_need_a_bound_for_the_timing_proof() {
    let task = "@task(rate = 1[Hz]) fn t() { } ";
    for body in ["while true { }", "println(\"x\");", "f();"] {
        let src = format!("extern \"C\" fn f(); {} fn main() {{ critical {{ {} }} }}", task, body);
        assert_eq!(sched(&src, 100.0), ["E4302"], "{}", body);
    }
    // unbounded code around a critical section is no problem
    assert!(
        sched(&format!("{} fn main() {{ while true {{ critical {{ }} println(\"x\"); }} }}", task), 100.0).is_empty()
    );
}

#[test]
fn interrupts_without_a_rate_are_pointed_out() {
    let isr = "@isr(priority = 1) fn i() { } ";
    let a = |src: &str| analyze("t.ty", src, &Options { cpu_mhz: Some(1.0), ..Options::default() });
    let with_task = a(&format!("{} @task(rate = 1[Hz]) fn t() {{ }}", isr));
    assert!(with_task.ok());
    assert_eq!(with_task.diags.items.iter().map(|d| d.code).collect::<Vec<_>>(), ["E4303"]);
    // nothing to prove: no warning
    assert!(a(isr).diags.items.is_empty());
}

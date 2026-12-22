//! Properties of the WCET estimator and the schedulability check.

use tachyon::driver::{analyze, Options};
use tachyon::hir::Target;
use tachyon::wcet::rms_bound;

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

#[test]
fn liu_layland_bound() {
    assert!((rms_bound(1) - 1.0).abs() < 1e-12);
    assert!((rms_bound(2) - 0.828427).abs() < 1e-6);
    assert!(rms_bound(100) > 0.69 && rms_bound(100) < 0.70);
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

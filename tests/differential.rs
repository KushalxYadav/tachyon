//! Differential testing of evaluation order: random expressions full of side
//! effects are evaluated by a tiny reference interpreter (strictly left to
//! right, as SPEC §4 requires) and by the compiled C; the results must agree.

use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

/// Integer expressions over mutable locals `a`, `b` and the static `S`.
enum E {
    Lit(i32),
    Var(usize),
    Bin(char, Box<E>, Box<E>),
    /// `inc(mut v, k)`: adds `k` and returns the new value.
    Inc(usize, i32),
    /// `tick()`: increments and returns the static.
    Tick,
    Pair(Box<E>, Box<E>),
    If(Box<B>, Box<E>, Box<E>),
    /// `[x, y]` built, then folded by a function.
    Arr(Box<E>, Box<E>),
    /// `maybe(..)` through `match`.
    Match(Box<E>, Box<E>),
    Max(Box<E>, Box<E>),
}

enum B {
    Cmp(&'static str, Box<E>, Box<E>),
    And(Box<B>, Box<B>),
    Or(Box<B>, Box<B>),
    Not(Box<B>),
}

const VARS: [&str; 3] = ["a", "b", "S"];

fn gen_e(r: &mut Rng, d: u32) -> E {
    if d == 0 {
        return match r.below(6) {
            0 => E::Lit(r.below(9) as i32),
            1 | 2 => E::Var(r.below(3) as usize),
            3 | 4 => E::Inc(r.below(2) as usize, 1 + r.below(4) as i32),
            _ => E::Tick,
        };
    }
    let sub = |r: &mut Rng| Box::new(gen_e(r, d - 1));
    match r.below(9) {
        0..=2 => {
            let op = ['+', '-', '*'][r.below(3) as usize];
            E::Bin(op, sub(r), sub(r))
        }
        3 => E::Pair(sub(r), sub(r)),
        4 => E::If(Box::new(gen_b(r, d - 1)), sub(r), sub(r)),
        5 => E::Arr(sub(r), sub(r)),
        6 => E::Match(sub(r), sub(r)),
        7 => E::Max(sub(r), sub(r)),
        _ => gen_e(r, 0),
    }
}

fn gen_b(r: &mut Rng, d: u32) -> B {
    if d == 0 || r.below(2) == 0 {
        let op = ["<", ">", "==", "!="][r.below(4) as usize];
        return B::Cmp(op, Box::new(gen_e(r, d.min(1))), Box::new(gen_e(r, d.min(1))));
    }
    match r.below(3) {
        0 => B::And(Box::new(gen_b(r, d - 1)), Box::new(gen_b(r, d - 1))),
        1 => B::Or(Box::new(gen_b(r, d - 1)), Box::new(gen_b(r, d - 1))),
        _ => B::Not(Box::new(gen_b(r, d - 1))),
    }
}

fn src_e(e: &E) -> String {
    match e {
        E::Lit(v) => v.to_string(),
        E::Var(v) => VARS[*v].into(),
        E::Bin(op, l, r) => format!("({} {} {})", src_e(l), op, src_e(r)),
        E::Inc(v, k) => format!("inc(mut {}, {})", VARS[*v], k),
        E::Tick => "tick()".into(),
        E::Pair(l, r) => format!("pair({}, {})", src_e(l), src_e(r)),
        E::If(c, t, f) => format!("(if {} {{ {} }} else {{ {} }})", src_b(c), src_e(t), src_e(f)),
        E::Arr(l, r) => format!("fold([{}, {}])", src_e(l), src_e(r)),
        E::Match(l, r) => {
            format!("(match maybe({}) {{ Some(v) => v + {}, None => {} }})", src_e(l), src_e(r), src_e(r))
        }
        E::Max(l, r) => format!("max({}, {})", src_e(l), src_e(r)),
    }
}

fn src_b(b: &B) -> String {
    match b {
        B::Cmp(op, l, r) => format!("({} {} {})", src_e(l), op, src_e(r)),
        B::And(l, r) => format!("({} && {})", src_b(l), src_b(r)),
        B::Or(l, r) => format!("({} || {})", src_b(l), src_b(r)),
        B::Not(x) => format!("!{}", src_b(x)),
    }
}

fn eval_e(e: &E, st: &mut [i32; 3]) -> i32 {
    match e {
        E::Lit(v) => *v,
        E::Var(v) => st[*v],
        E::Bin(op, l, r) => {
            let (x, y) = (eval_e(l, st), eval_e(r, st));
            match op {
                '+' => x.wrapping_add(y),
                '-' => x.wrapping_sub(y),
                _ => x.wrapping_mul(y),
            }
        }
        E::Inc(v, k) => {
            st[*v] = st[*v].wrapping_add(*k);
            st[*v]
        }
        E::Tick => {
            st[2] = st[2].wrapping_add(1);
            st[2]
        }
        E::Pair(l, r) | E::Arr(l, r) => {
            let (x, y) = (eval_e(l, st), eval_e(r, st));
            x.wrapping_mul(10).wrapping_add(y)
        }
        E::If(c, t, f) => {
            if eval_b(c, st) {
                eval_e(t, st)
            } else {
                eval_e(f, st)
            }
        }
        E::Match(l, r) => {
            let v = eval_e(l, st);
            if v > 0 {
                v.wrapping_add(eval_e(r, st))
            } else {
                eval_e(r, st)
            }
        }
        E::Max(l, r) => {
            let (x, y) = (eval_e(l, st), eval_e(r, st));
            x.max(y)
        }
    }
}

fn eval_b(b: &B, st: &mut [i32; 3]) -> bool {
    match b {
        B::Cmp(op, l, r) => {
            let (x, y) = (eval_e(l, st), eval_e(r, st));
            match *op {
                "<" => x < y,
                ">" => x > y,
                "==" => x == y,
                _ => x != y,
            }
        }
        B::And(l, r) => eval_b(l, st) && eval_b(r, st),
        B::Or(l, r) => eval_b(l, st) || eval_b(r, st),
        B::Not(x) => !eval_b(x, st),
    }
}

const PRELUDE: &str = "
static mut S: i32 = 0;
fn inc(mut n: i32, k: i32) -> i32 { n = n + k; return n; }
fn tick() -> i32 { S = S + 1; return S; }
fn pair(x: i32, y: i32) -> i32 { return x * 10 + y; }
fn fold(v: Array<i32, 2>) -> i32 { return v[0] * 10 + v[1]; }
fn maybe(x: i32) -> Option<i32> { if x > 0 { return Some(x); } return None; }
";

/// Compile and run `cases` random programs with `cc`; returns mismatches.
fn round(seed: u64, cases: usize, cc: &str) {
    let mut r = Rng(seed);
    let mut src = String::from(PRELUDE);
    let mut want = String::new();
    let mut exprs = Vec::new();
    for i in 0..cases {
        let (e, c) = (gen_e(&mut r, 3), gen_b(&mut r, 2));
        let (es, cs) = (src_e(&e), src_b(&c));
        // one value expression and one loop condition per case
        src.push_str(&format!(
            "fn t{i}() {{ let mut a = 2; let mut b = 3; S = 1; let v = {es};\n  let mut n = 0; \
             while n < 6 && {cs} {{ n = n + 1; }}\n  println(\"{{}} {{}} {{}} {{}} {{}}\", v, n, a, b, S); }}\n"
        ));
        let mut st = [2, 3, 1];
        let v = eval_e(&e, &mut st);
        let mut n = 0;
        while n < 6 && eval_b(&c, &mut st) {
            n += 1;
        }
        want.push_str(&format!("{} {} {} {} {}\n", v, n, st[0], st[1], st[2]));
        exprs.push(format!("{}\n  while {}", es, cs));
    }
    src.push_str("fn main() {\n");
    (0..cases).for_each(|i| src.push_str(&format!("  t{i}();\n")));
    src.push_str("}\n");

    let a = analyze("diff.ty", &src, &Options::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let dir = std::env::temp_dir().join(format!("tachyon-diff-{}-{}-{}", std::process::id(), seed, cc));
    std::fs::create_dir_all(&dir).unwrap();
    let (c_path, exe) = (dir.join("diff.c"), dir.join("diff"));
    std::fs::write(&c_path, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let out = Command::new(cc)
        .args([
            "-std=c11",
            "-pedantic",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-type-limits",
            "-Wno-tautological-compare",
            "-O1",
            "-DTY_HOST",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let got = String::from_utf8(Command::new(&exe).output().unwrap().stdout).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let bad: Vec<String> = got
        .lines()
        .zip(want.lines())
        .enumerate()
        .filter(|(_, (g, w))| g != w)
        .map(|(i, (g, w))| format!("case {}: got `{}`, want `{}`\n  {}", i, g, w, exprs[i]))
        .collect();
    assert_eq!(got.lines().count(), cases);
    assert!(
        bad.is_empty(),
        "{} of {} cases differ ({}):\n{}",
        bad.len(),
        cases,
        cc,
        bad[..bad.len().min(3)].join("\n")
    );
}

#[test]
fn random_programs_match_the_reference_order() {
    let cases = std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(250);
    round(0x0dde_5eed, cases, "cc");
    // compilers choose different unspecified orders, so a second one matters
    if Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success()) {
        round(0x0c1a_0003, cases, "clang");
    }
}

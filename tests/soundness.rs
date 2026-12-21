//! Randomised soundness tests for the bounds, constant-folding, exclusivity,
//! unit and data-race rules. Each compares the compiler with an independent oracle.
//! `SOUND_CASES=N` scales every test.

use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze_here, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn pick<'t, T>(&mut self, xs: &'t [T]) -> &'t T {
        &xs[self.below(xs.len())]
    }
}

fn cases(default: usize) -> usize {
    std::env::var("SOUND_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// Codes of all diagnostics (empty: accepted).
fn codes(src: &str) -> Vec<&'static str> {
    let a = analyze_here("s.ty", src, &Loader::None, &Options::default());
    a.diags.items.iter().map(|d| d.code).collect()
}

fn compile_and_run(name: &str, src: &str) -> String {
    let a = tachyon::driver::analyze("s.ty", src, &Options::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let dir = std::env::temp_dir().join(format!("tachyon-sound-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let (c, exe) = (dir.join("s.c"), dir.join("s"));
    std::fs::write(&c, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let out = Command::new("cc")
        .args(["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
        .args(["-O1", "-DTY_HOST"])
        .arg(&c)
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(Command::new(&exe).output().unwrap().stdout).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    text
}

// ------------------------------------------------------------ integers

const KINDS: [(&str, u32, bool); 8] = [
    ("i8", 8, true),
    ("i16", 16, true),
    ("i32", 32, true),
    ("i64", 64, true),
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
];

fn range(k: usize) -> (i128, i128) {
    let (_, b, s) = KINDS[k];
    if s {
        (-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1)
    } else {
        (0, (1i128 << b) - 1)
    }
}

fn wrap(v: i128, k: usize) -> i128 {
    let (_, b, s) = KINDS[k];
    let m = v & ((1i128 << b) - 1);
    if s && m >> (b - 1) == 1 {
        m - (1i128 << b)
    } else {
        m
    }
}

fn literal(r: &mut Rng, k: usize) -> i128 {
    let (lo, hi) = range(k);
    let v = match r.below(8) {
        0 => lo,
        1 => hi,
        2 => lo + 1 + r.below(6) as i128,
        3 => hi - 1 - r.below(6) as i128,
        4 => -(r.below(9) as i128),
        _ => r.below(12) as i128,
    };
    v.clamp(lo, hi)
}

enum I {
    Lit(i128),
    Var(usize),
    Neg(Box<I>),
    Bin(char, Box<I>, Box<I>),
    /// `(e as kind)` where `e` has the given kind.
    Cast(usize, Box<I>),
}

/// `vars`: (name, kind) in scope.
fn gen_i(r: &mut Rng, k: usize, d: u32, vars: &[(String, usize)]) -> I {
    let same: Vec<usize> = (0..vars.len()).filter(|&i| vars[i].1 == k).collect();
    if d == 0 {
        if !same.is_empty() && r.below(3) > 0 {
            return I::Var(*r.pick(&same));
        }
        if !vars.is_empty() && r.below(3) > 0 {
            let v = r.below(vars.len());
            return I::Cast(vars[v].1, Box::new(I::Var(v)));
        }
        return I::Lit(literal(r, k));
    }
    match r.below(9) {
        0 if KINDS[k].2 => I::Neg(Box::new(gen_i(r, k, d - 1, vars))),
        1 => {
            let k2 = r.below(8);
            I::Cast(k2, Box::new(gen_i(r, k2, d - 1, vars)))
        }
        2..=4 => {
            // `% small` is what usually brings an index back into range
            let m = I::Lit((1 + r.below(12) as i128).min(range(k).1));
            I::Bin(*r.pick(&['%', '%', '/']), Box::new(gen_i(r, k, d - 1, vars)), Box::new(m))
        }
        _ => {
            let op = *r.pick(&['+', '-', '*', '+', '-', '/', '%']);
            I::Bin(op, Box::new(gen_i(r, k, d - 1, vars)), Box::new(gen_i(r, k, d - 1, vars)))
        }
    }
}

fn src_i(e: &I, k: usize, vars: &[(String, usize)]) -> String {
    match e {
        I::Lit(v) => format!("({} as {})", v, KINDS[k].0),
        I::Var(v) => vars[*v].0.clone(),
        I::Neg(x) => format!("(-{})", src_i(x, k, vars)),
        I::Bin(op, l, r) => format!("({} {} {})", src_i(l, k, vars), op, src_i(r, k, vars)),
        I::Cast(from, x) => format!("({} as {})", src_i(x, *from, vars), KINDS[k].0),
    }
}

fn arith(op: char, x: i128, y: i128, k: usize) -> i128 {
    match op {
        '+' => wrap(x + y, k),
        '-' => wrap(x - y, k),
        '*' => wrap(x.wrapping_mul(y), k),
        '/' if y == 0 => 0,
        '%' if y == 0 => 0,
        '/' => wrap(x / y, k),
        _ => wrap(x % y, k),
    }
}

fn eval_i(e: &I, k: usize, env: &[i128]) -> i128 {
    match e {
        I::Lit(v) => *v,
        I::Var(v) => env[*v],
        I::Neg(x) => wrap(-eval_i(x, k, env), k),
        I::Bin(op, l, r) => arith(*op, eval_i(l, k, env), eval_i(r, k, env), k),
        I::Cast(from, x) => wrap(eval_i(x, *from, env), k),
    }
}

/// Every index the interval analysis accepts must be in bounds for every
/// value the loops produce.
#[test]
fn accepted_indices_are_always_in_bounds() {
    let mut r = Rng(0xb0_0bd5);
    let n = cases(20_000);
    let mut accepted = 0;
    for _ in 0..n {
        let len = 1 + r.below(12) as i128;
        let mut vars: Vec<(String, usize)> = Vec::new();
        // two immutable bindings, then two nested loops, then a binding inside
        let (ka, kb) = (r.below(8), r.below(8));
        let la = literal(&mut r, ka);
        vars.push(("a0".into(), ka));
        let eb = gen_i(&mut r, kb, 1, &vars);
        let sb = src_i(&eb, kb, &vars);
        vars.push(("b0".into(), kb));
        let ki = r.below(8);
        let i0 = literal(&mut r, ki).min(range(ki).1 - 12);
        let i1 = i0 + r.below(12) as i128;
        vars.push(("i".into(), ki));
        // the inner bound may depend on the outer variable
        let dj = r.below(2) as u32;
        let ej = gen_i(&mut r, ki, dj, &vars[2..]);
        let sj = src_i(&ej, ki, &vars[2..]);
        vars.push(("j".into(), ki));
        let kc = r.below(8);
        let ec = gen_i(&mut r, kc, 2, &vars);
        let sc = src_i(&ec, kc, &vars);
        vars.push(("c0".into(), kc));
        let kx = r.below(8);
        let ex = gen_i(&mut r, kx, 2, &vars);
        let (kn, kin) = (KINDS[ka].0, KINDS[ki].0);
        let src = format!(
            "fn f() {{ let xs: Array<i32, {len}> = [0; {len}]; let a0: {kn} = {la}; let b0 = {sb};
             for i in ({i0} as {kin})..({i1} as {kin}) {{ for j in ({} as {kin})..{sj} {{
             let c0 = {sc}; let v = xs[{}]; }} }} }}",
            i0.max(0),
            src_i(&ex, kx, &vars)
        );
        let cs = codes(&src);
        if let Some(c) = cs.iter().find(|c| !matches!(**c, "E3004" | "E3005")) {
            panic!("unexpected {} for:\n{}", c, src);
        }
        if !cs.is_empty() {
            continue;
        }
        accepted += 1;
        let b0 = eval_i(&eb, kb, &[la]);
        for i in i0..i1 {
            let end = eval_i(&ej, ki, &[i]);
            for j in i0.max(0)..end.min(i0.max(0) + 40) {
                let mut env = vec![la, b0, i, j];
                env.push(eval_i(&ec, kc, &env));
                let x = eval_i(&ex, kx, &env);
                assert!((0..len).contains(&x), "accepted index {} for length {} (i={}, j={}):\n{}", x, len, i, j, src);
            }
        }
    }
    assert!(accepted * 50 > n, "only {} of {} programs accepted", accepted, n);
    eprintln!("bounds: {} of {} accepted", accepted, n);
}

// ------------------------------------------------------------ constants

const FLOATS: [&str; 2] = ["f32", "f64"];

/// An expression of kind `k` (0..8 integers, 8..10 floats) in two spellings:
/// from literals only, and with every literal passed through `id_*`.
fn gen_const(r: &mut Rng, k: usize, d: u32) -> (String, String) {
    let name = |k: usize| if k < 8 { KINDS[k].0 } else { FLOATS[k - 8] };
    if d == 0 {
        let lit = if k < 8 {
            literal(r, k).to_string()
        } else {
            (*r.pick(&[
                "0.0",
                "1.0",
                "-1.5",
                "0.1",
                "3.3333333",
                "16777217.0",
                "1e30",
                "-1e-30",
                "255.7",
                "2147483648.0",
            ]))
            .to_string()
        };
        let l = format!("({} as {})", lit, name(k));
        return (l.clone(), format!("id_{}({})", name(k), l));
    }
    let two = |r: &mut Rng, f: &dyn Fn(&str, &str) -> String| {
        let (a, b) = (gen_const(r, k, d - 1), gen_const(r, k, d - 1));
        (f(&a.0, &b.0), f(&a.1, &b.1))
    };
    match r.below(10) {
        0 => {
            let k2 = r.below(10);
            let (a, b) = gen_const(r, k2, d - 1);
            (format!("({} as {})", a, name(k)), format!("({} as {})", b, name(k)))
        }
        1 if k >= 8 || KINDS[k].2 => {
            let (a, b) = gen_const(r, k, d - 1);
            (format!("(-{})", a), format!("(-{})", b))
        }
        2 => {
            let f = if k >= 8 && r.below(2) == 0 { "sqrt" } else { "abs" };
            let (a, b) = gen_const(r, k, d - 1);
            (format!("{}({})", f, a), format!("{}({})", f, b))
        }
        3 => {
            let f = *r.pick(&["min", "max"]);
            two(r, &|a, b| format!("{}({}, {})", f, a, b))
        }
        4 => {
            let (a, b, c) = (gen_const(r, k, d - 1), gen_const(r, k, 0), gen_const(r, k, 0));
            (format!("clamp({}, {}, {})", a.0, b.0, c.0), format!("clamp({}, {}, {})", a.1, b.1, c.1))
        }
        5 if k < 8 => {
            let op = *r.pick(&["<<", ">>", "&", "|", "^"]);
            two(r, &|a, b| format!("({} {} {})", a, op, b))
        }
        _ => {
            let op = *r.pick(&["+", "-", "*", "/", "%"]);
            two(r, &|a, b| format!("({} {} {})", a, op, b))
        }
    }
}

/// A constant must have exactly the value the same expression has at run time.
#[test]
fn constants_equal_their_run_time_value() {
    let mut r = Rng(0xc0_457a);
    let n = cases(600).min(3000);
    let mut src = String::new();
    for k in KINDS.iter().map(|k| k.0).chain(FLOATS) {
        src.push_str(&format!("fn id_{k}(x: {k}) -> {k} {{ return x; }}\n"));
    }
    let mut body = String::new();
    let mut exprs = Vec::new();
    for i in 0..n {
        let k = r.below(10);
        let name = if k < 8 { KINDS[k].0 } else { FLOATS[k - 8] };
        let (c, rt) = gen_const(&mut r, k, 3);
        src.push_str(&format!(
            "const C{i}: {name} = {c};\nfn t{i}() {{ let v = {rt}; let k = C{i}; \
             if !(v == k || (v != v && k != k)) {{ println(\"{i} const {{}} run {{}}\", k, v); }} }}\n"
        ));
        body.push_str(&format!("  t{i}();\n"));
        exprs.push(c);
    }
    src.push_str(&format!("fn main() {{\n{}  println(\"done\"); }}\n", body));
    let out = compile_and_run("const", &src);
    let bad: Vec<String> = out
        .lines()
        .filter(|l| *l != "done")
        .map(|l| format!("{}\n    {}", l, exprs[l.split(' ').next().unwrap().parse::<usize>().unwrap()]))
        .collect();
    assert!(out.ends_with("done\n"), "program did not finish");
    assert!(bad.is_empty(), "{} of {} constants differ:\n{}", bad.len(), n, bad[..bad.len().min(6)].join("\n"));
}

// ------------------------------------------------------------ exclusivity

const EXCL_PRELUDE: &str = "
struct S { a: i32, b: i32, c: Array<i32, 3> }
struct T { s: S, t: S }
impl S { fn mix(mut self, mut k: i32, z: i32) { self.a = self.a + k; k = self.b - z; self.c[2] = self.a * 3 + k; } }
fn two(mut x: i32, mut y: i32, z: i32) { x = x + z; y = y * 2 + x; x = x - y; }
fn ss(mut p: S, mut q: S) { p.a = q.b + 1; q.b = p.a * 2; p.c[0] = q.c[0] + 5; q.c[1] = p.c[0] - q.a; }
fn sv(mut p: S, q: S) { p.a = q.a + 1; p.b = q.b + p.a; p.c[1] = q.c[1] - 1; p.a = p.a + q.a; }
fn si(mut p: S, mut k: i32) { k = p.a + 1; p.b = k * 2; k = k + p.c[1]; p.c[1] = k; }
";

/// Cells: x, y, s.a, s.b, s.c[0..3], t.a, t.b, t.c[0..3].
const CELLS: usize = 12;

/// An i32 place: source text and the cell for loop index `i` (None: constant).
#[derive(Clone)]
struct IntPlace {
    text: String,
    cell: usize,
    dynamic: bool,
}

fn int_place(r: &mut Rng, looped: bool) -> IntPlace {
    let cell = r.below(CELLS);
    let (base, half) = if cell >= 7 { ("w.t", 7) } else { ("w.s", 2) };
    let mut dynamic = false;
    let text = match cell {
        0 => "x".into(),
        1 => "y".into(),
        c if c - half == 0 => format!("{}.a", base),
        c if c - half == 1 => format!("{}.b", base),
        c => {
            dynamic = looped && r.below(2) == 0;
            let idx = if dynamic { "i".to_string() } else { (c - half - 2).to_string() };
            return IntPlace {
                text: format!("{}.c[{}]", base, idx),
                cell: if dynamic { half + 2 } else { c },
                dynamic,
            };
        }
    };
    IntPlace { text, cell, dynamic }
}

/// Cells a place may touch according to the documented rule.
fn cover(p: &IntPlace) -> std::ops::Range<usize> {
    if p.dynamic {
        p.cell..p.cell + 3
    } else {
        p.cell..p.cell + 1
    }
}

fn at(p: &IntPlace, i: usize) -> usize {
    p.cell + if p.dynamic { i } else { 0 }
}

enum CallKind {
    Two(IntPlace, IntPlace, Option<IntPlace>),
    Mix(usize, IntPlace, Option<IntPlace>),
    Ss(usize, usize),
    Sv(usize, usize),
    Si(usize, IntPlace),
}

fn overlap(a: std::ops::Range<usize>, b: std::ops::Range<usize>) -> bool {
    a.start < b.end && b.start < a.end
}

/// Reference semantics: every `mut` argument is copied in and copied out.
fn apply(c: &CallKind, m: &mut [i32; CELLS], i: usize) {
    let get = |m: &[i32; CELLS], s: usize| -> [i32; 5] { m[s..s + 5].try_into().unwrap() };
    let val = |m: &[i32; CELLS], z: &Option<IntPlace>| z.as_ref().map_or(7, |p| m[at(p, i)]);
    match c {
        CallKind::Two(px, py, z) => {
            let (mut x, mut y, z) = (m[at(px, i)], m[at(py, i)], val(m, z));
            x = x.wrapping_add(z);
            y = y.wrapping_mul(2).wrapping_add(x);
            x = x.wrapping_sub(y);
            m[at(px, i)] = x;
            m[at(py, i)] = y;
        }
        CallKind::Mix(s, pk, z) => {
            let (mut p, mut k, z) = (get(m, *s), m[at(pk, i)], val(m, z));
            p[0] = p[0].wrapping_add(k);
            k = p[1].wrapping_sub(z);
            p[4] = p[0].wrapping_mul(3).wrapping_add(k);
            m[*s..*s + 5].copy_from_slice(&p);
            m[at(pk, i)] = k;
        }
        CallKind::Ss(a, b) => {
            let (mut p, mut q) = (get(m, *a), get(m, *b));
            p[0] = q[1].wrapping_add(1);
            q[1] = p[0].wrapping_mul(2);
            p[2] = q[2].wrapping_add(5);
            q[3] = p[2].wrapping_sub(q[0]);
            m[*a..*a + 5].copy_from_slice(&p);
            m[*b..*b + 5].copy_from_slice(&q);
        }
        CallKind::Sv(a, b) => {
            let (mut p, q) = (get(m, *a), get(m, *b));
            p[0] = q[0].wrapping_add(1);
            p[1] = q[1].wrapping_add(p[0]);
            p[3] = q[3].wrapping_sub(1);
            p[0] = p[0].wrapping_add(q[0]);
            m[*a..*a + 5].copy_from_slice(&p);
        }
        CallKind::Si(a, pk) => {
            let mut p = get(m, *a);
            let mut k = p[0].wrapping_add(1);
            p[1] = k.wrapping_mul(2);
            k = k.wrapping_add(p[3]);
            p[3] = k;
            m[*a..*a + 5].copy_from_slice(&p);
            m[at(pk, i)] = k;
        }
    }
}

/// Acceptance must follow the documented overlap rule exactly, and accepted
/// calls must behave as if every `mut` argument were copied in and out.
#[test]
fn exclusivity_makes_references_indistinguishable_from_copies() {
    let mut r = Rng(0xe8_c105);
    let n = cases(4000);
    let shell = |body: &str| {
        format!(
            "{{ let mut x = 1; let mut y = 2; let mut w = T {{ s: S {{ a: 3, b: 4, c: [5, 6, 7] }}, \
             t: S {{ a: 8, b: 9, c: [10, 11, 12] }} }}; {} \
             println(\"{{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}}\", x, y, w.s.a, w.s.b, w.s.c[0], \
             w.s.c[1], w.s.c[2], w.t.a, w.t.b, w.t.c[0], w.t.c[1], w.t.c[2]); }}",
            body
        )
    };
    let mut accepted: Vec<(String, CallKind, bool)> = Vec::new();
    for _ in 0..n {
        let looped = r.below(2) == 0;
        let half = |r: &mut Rng| *r.pick(&[2usize, 7]);
        let st = |h: usize| if h == 2 { "w.s" } else { "w.t" };
        let val = |r: &mut Rng| if r.below(3) == 0 { None } else { Some(int_place(r, looped)) };
        let vs = |z: &Option<IntPlace>| z.as_ref().map_or("7".to_string(), |p| p.text.clone());
        let vc = |z: &Option<IntPlace>| z.as_ref().map(cover).unwrap_or(0..0);
        let (text, call, clash) = match r.below(5) {
            0 => {
                let (a, b, z) = (int_place(&mut r, looped), int_place(&mut r, looped), val(&mut r));
                let clash = overlap(cover(&a), cover(&b)) || overlap(cover(&a), vc(&z)) || overlap(cover(&b), vc(&z));
                (format!("two(mut {}, mut {}, {});", a.text, b.text, vs(&z)), CallKind::Two(a, b, z), clash)
            }
            1 => {
                let (h, k, z) = (half(&mut r), int_place(&mut r, looped), val(&mut r));
                let clash = overlap(h..h + 5, cover(&k)) || overlap(h..h + 5, vc(&z)) || overlap(cover(&k), vc(&z));
                let t = if r.below(2) == 0 {
                    format!("{}.mix(mut {}, {});", st(h), k.text, vs(&z))
                } else {
                    format!("S::mix(mut {}, mut {}, {});", st(h), k.text, vs(&z))
                };
                (t, CallKind::Mix(h, k, z), clash)
            }
            2 => {
                let (a, b) = (half(&mut r), half(&mut r));
                (format!("ss(mut {}, mut {});", st(a), st(b)), CallKind::Ss(a, b), a == b)
            }
            3 => {
                let (a, b) = (half(&mut r), half(&mut r));
                (format!("sv(mut {}, {});", st(a), st(b)), CallKind::Sv(a, b), a == b)
            }
            _ => {
                let (a, k) = (half(&mut r), int_place(&mut r, looped));
                let clash = overlap(a..a + 5, cover(&k));
                (format!("si(mut {}, mut {});", st(a), k.text), CallKind::Si(a, k), clash)
            }
        };
        let text = if looped { format!("for i in 0..3 {{ {} }}", text) } else { text };
        let cs = codes(&format!("{}fn f() {}", EXCL_PRELUDE, shell(&text)));
        assert!(cs.iter().all(|c| *c == "E3001"), "unexpected {:?} for `{}`", cs, text);
        assert_eq!(!cs.is_empty(), clash, "`{}`: rejected = {}, overlap = {}", text, !cs.is_empty(), clash);
        if !clash {
            accepted.push((text, call, looped));
        }
    }
    // run the accepted calls (capped), three per program function
    let legal = accepted.len();
    accepted.truncate(1500);
    let mut src = String::from(EXCL_PRELUDE);
    let mut main = String::new();
    let mut want = String::new();
    for (g, group) in accepted.chunks(3).enumerate() {
        let body: Vec<&str> = group.iter().map(|c| c.0.as_str()).collect();
        src.push_str(&format!("fn g{}() {}\n", g, shell(&body.join(" "))));
        main.push_str(&format!(" g{}();", g));
        let mut m: [i32; CELLS] = std::array::from_fn(|i| i as i32 + 1);
        for (_, call, looped) in group {
            for i in 0..if *looped { 3 } else { 1 } {
                apply(call, &mut m, i);
            }
        }
        want.push_str(&(m.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ") + "\n"));
    }
    src.push_str(&format!("fn main() {{{} }}\n", main));
    let got = compile_and_run("excl", &src);
    for ((g, w), group) in got.lines().zip(want.lines()).zip(accepted.chunks(3)) {
        assert_eq!(g, w, "for {:?}", group.iter().map(|c| &c.0).collect::<Vec<_>>());
    }
    assert_eq!(got.lines().count(), want.lines().count());
    eprintln!("exclusivity: {} of {} accepted, {} run", legal, n, accepted.len());
}

// ------------------------------------------------------------ units

/// Independent unit model: base exponents [kg m s A K rad] and the scale's
/// exponents of the primes 2, 3, 5 and of pi.
#[derive(Clone, Copy, PartialEq, Debug)]
struct U([i32; 6], [i32; 4]);

const UNITS: [(&str, U); 22] = [
    ("m", U([0, 1, 0, 0, 0, 0], [0, 0, 0, 0])),
    ("km", U([0, 1, 0, 0, 0, 0], [3, 0, 3, 0])),
    ("cm", U([0, 1, 0, 0, 0, 0], [-2, 0, -2, 0])),
    ("mm", U([0, 1, 0, 0, 0, 0], [-3, 0, -3, 0])),
    ("s", U([0, 0, 1, 0, 0, 0], [0, 0, 0, 0])),
    ("ms", U([0, 0, 1, 0, 0, 0], [-3, 0, -3, 0])),
    ("min", U([0, 0, 1, 0, 0, 0], [2, 1, 1, 0])),
    ("h", U([0, 0, 1, 0, 0, 0], [4, 2, 2, 0])),
    ("kg", U([1, 0, 0, 0, 0, 0], [0, 0, 0, 0])),
    ("g", U([1, 0, 0, 0, 0, 0], [-3, 0, -3, 0])),
    ("A", U([0, 0, 0, 1, 0, 0], [0, 0, 0, 0])),
    ("K", U([0, 0, 0, 0, 1, 0], [0, 0, 0, 0])),
    ("rad", U([0, 0, 0, 0, 0, 1], [0, 0, 0, 0])),
    ("deg", U([0, 0, 0, 0, 0, 1], [-2, -2, -1, 1])),
    ("rpm", U([0, 0, -1, 0, 0, 1], [-1, -1, -1, 1])),
    ("Hz", U([0, 0, -1, 0, 0, 0], [0, 0, 0, 0])),
    ("N", U([1, 1, -2, 0, 0, 0], [0, 0, 0, 0])),
    ("J", U([1, 2, -2, 0, 0, 0], [0, 0, 0, 0])),
    ("W", U([1, 2, -3, 0, 0, 0], [0, 0, 0, 0])),
    ("V", U([1, 2, -3, -1, 0, 0], [0, 0, 0, 0])),
    ("mV", U([1, 2, -3, -1, 0, 0], [-3, 0, -3, 0])),
    ("hPa", U([1, -1, -2, 0, 0, 0], [2, 0, 2, 0])),
];

impl U {
    fn zip(self, o: U, s: i32) -> U {
        U(std::array::from_fn(|i| self.0[i] + s * o.0[i]), std::array::from_fn(|i| self.1[i] + s * o.1[i]))
    }
    fn scale(&self) -> f64 {
        [2.0, 3.0, 5.0, std::f64::consts::PI].iter().zip(self.1).map(|(b, e): (&f64, i32)| b.powi(e)).product()
    }
}

/// A random unit as (source, model).
fn unit(r: &mut Rng) -> (String, U) {
    let (n, u) = *r.pick(&UNITS);
    let mut s = n.to_string();
    let mut u = u;
    for _ in 0..r.below(3) {
        let (n2, u2) = *r.pick(&UNITS);
        let e = *r.pick(&[1, 1, 2, -1]);
        let u2 = U(u2.0.map(|x| x * e), u2.1.map(|x| x * e));
        let div = r.below(2) == 0;
        s = format!(
            "{}{}{}{}",
            s,
            if div { "/" } else { "*" },
            n2,
            if e == 1 { String::new() } else { format!("^{}", e) }
        );
        u = u.zip(u2, if div { -1 } else { 1 });
    }
    (s, u)
}

/// An `f64` expression: source, unit (source spelling and model), whether it
/// is legal, and its value in SI base units with an error bound.
struct X {
    src: String,
    us: String,
    u: U,
    legal: bool,
    si: f64,
    err: f64,
}

fn lit(r: &mut Rng, us: String, u: U) -> X {
    let v = (1 + r.below(40)) as f64 / 4.0;
    let si = v * u.scale();
    X { src: format!("{:?}[{}]", v, us), us, u, legal: true, si, err: si.abs() * 1e-14 }
}

fn gen_x(r: &mut Rng, d: u32) -> X {
    if d == 0 {
        let (s, u) = unit(r);
        return lit(r, s, u);
    }
    let a = gen_x(r, d - 1);
    match r.below(10) {
        0..=2 => {
            // usually an operand of the same unit, sometimes an unrelated one
            let b = if r.below(4) > 0 { lit(r, a.us.clone(), a.u) } else { gen_x(r, d - 1) };
            let legal = a.legal && b.legal && a.u == b.u;
            let (src, si) = match r.below(4) {
                0 => (format!("({} - {})", a.src, b.src), a.si - b.si),
                1 => (format!("min({}, {})", a.src, b.src), if a.si < b.si { a.si } else { b.si }),
                2 => (format!("(if {} > {} {{ {} }} else {{ {} }})", a.src, b.src, a.src, b.src), a.si.max(b.si)),
                _ => (format!("({} + {})", a.src, b.src), a.si + b.si),
            };
            X { src, us: a.us, u: a.u, legal, si, err: a.err + b.err }
        }
        3 | 4 => {
            let b = gen_x(r, d - 1);
            X {
                src: format!("({} * {})", a.src, b.src),
                us: format!("({})*({})", a.us, b.us),
                u: a.u.zip(b.u, 1),
                legal: a.legal && b.legal,
                si: a.si * b.si,
                err: a.si.abs() * b.err + b.si.abs() * a.err + (a.si * b.si).abs() * 1e-14,
            }
        }
        5 => {
            let b = gen_x(r, 0);
            X {
                src: format!("({} / {})", a.src, b.src),
                us: format!("({})/({})", a.us, b.us),
                u: a.u.zip(b.u, -1),
                legal: a.legal && b.legal,
                si: a.si / b.si,
                err: a.err / b.si.abs() + (a.si / b.si).abs() * 1e-13,
            }
        }
        6 | 7 => {
            // usually a conversion within the dimension
            let (ts, t) = if r.below(4) > 0 {
                let (f, u) = *r.pick(&[
                    ("km/m", U([0; 6], [3, 0, 3, 0])),
                    ("ms/s", U([0; 6], [-3, 0, -3, 0])),
                    ("h/s", U([0; 6], [4, 2, 2, 0])),
                    ("deg/rad", U([0; 6], [-2, -2, -1, 1])),
                ]);
                (format!("({})*{}", a.us, f), a.u.zip(u, 1))
            } else {
                unit(r)
            };
            X {
                src: format!("{}.to[{}]()", a.src, ts),
                us: ts,
                u: t,
                legal: a.legal && t.0 == a.u.0,
                si: a.si,
                err: a.err + a.si.abs() * 1e-14,
            }
        }
        8 => {
            // squares make square roots legal often enough
            let sq = r.below(3) > 0;
            let (src, u, si, err) = if sq {
                (format!("({} * {})", a.src, a.src), a.u.zip(a.u, 1), a.si * a.si, 3.0 * a.si.abs() * a.err)
            } else {
                (format!("abs({})", a.src), a.u, a.si.abs(), a.err)
            };
            let even = u.0.iter().chain(&u.1).all(|e| e % 2 == 0);
            let ru = U(u.0.map(|e| e / 2), u.1.map(|e| e / 2));
            // spell the root's unit from base symbols when it can be needed
            let us = if sq { a.us } else { spell(&ru) };
            let root = si.sqrt();
            X {
                src: format!("sqrt({})", src),
                us,
                u: ru,
                legal: a.legal && even,
                si: root,
                err: if root > 0.0 { err / root + root * 1e-14 } else { f64::INFINITY },
            }
        }
        _ => {
            let one = U([0; 6], [0; 4]);
            let is_rad = a.u == U([0, 0, 0, 0, 0, 1], [0; 4]);
            X {
                src: format!("sin({})", a.src),
                us: "1".into(),
                u: one,
                legal: a.legal && is_rad,
                si: a.si.sin(),
                err: a.err + 1e-14,
            }
        }
    }
}

/// Some spelling of a unit (km/m, h/s and deg/rad supply the scale factors).
fn spell(u: &U) -> String {
    let mut parts: Vec<String> = ["kg", "m", "s", "A", "K", "rad"]
        .iter()
        .zip(u.0)
        .filter(|(_, e)| *e != 0)
        .map(|(s, e)| format!("{}^{}", s, e))
        .collect();
    let [mut e2, mut e3, mut e5, epi] = u.1;
    // pi via deg/rad = 2^-2 3^-2 5^-1 pi
    let mut push = |a: &str, b: &str, n: i32| {
        if n != 0 {
            parts.push(format!("{}^{}*{}^{}", a, n, b, -n));
        }
    };
    push("deg", "rad", epi);
    e2 += 2 * epi;
    e3 += 2 * epi;
    e5 += epi;
    // min/s = 2^2 3 5; km/m = 2^3 5^3; N/N squares nothing: solve what these give
    push("min", "s", e3);
    e2 -= 2 * e3;
    e5 -= e3;
    if e2 == e5 && e2 % 3 == 0 {
        push("km", "m", e2 / 3);
    } else if e2 == e5 {
        // cm/m = 2^-2 5^-2, mm/m = 2^-3 5^-3: a power of ten n = 3a + 2b
        let b = e2.rem_euclid(3) * 2; // 2b ≡ n (mod 3)
        push("cm", "m", -b);
        push("km", "m", (e2 - 2 * b) / 3);
    } else {
        return "?".into();
    }
    if parts.is_empty() {
        "1".into()
    } else {
        parts.join("*")
    }
}

/// The checker must accept exactly the dimensionally legal expressions, and
/// their results must agree with the same computation done in SI base units.
#[test]
fn units_match_an_independent_model() {
    let mut r = Rng(0x0d1_4e45);
    let n = cases(8000);
    let mut good = Vec::new();
    let (mut skipped, mut illegal) = (0, 0);
    for _ in 0..n {
        let depth = 1 + r.below(3) as u32;
        let x = gen_x(&mut r, depth);
        if x.src.contains('?') {
            skipped += 1;
            continue;
        }
        let cs = codes(&format!("fn f() {{ let v = {}; }}", x.src));
        if cs.contains(&"E2007") {
            skipped += 1;
            continue;
        }
        let known = ["E2002", "E2003", "E2004", "E2005"];
        assert!(cs.iter().all(|c| known.contains(c)), "unexpected {:?} for {}", cs, x.src);
        assert_eq!(cs.is_empty(), x.legal, "accepted = {}, legal = {}: {}", cs.is_empty(), x.legal, x.src);
        // the inferred unit must be exactly the model's
        if x.legal {
            let ok = codes(&format!("fn f() -> f64[{}] {{ return {}; }}", x.us, x.src));
            assert!(ok.is_empty() || ok.contains(&"E2007"), "unit of {} is not {}", x.src, x.us);
            let off = codes(&format!("fn f() -> f64[({})*km/m] {{ return {}; }}", x.us, x.src));
            assert!(
                off == ["E2003"] || off.contains(&"E2007"),
                "{} also accepted as a different scale: {:?}",
                x.src,
                off
            );
            good.push(x);
        } else {
            illegal += 1;
        }
    }
    good.truncate(1500);
    let mut src = String::new();
    for (i, x) in good.iter().enumerate() {
        src.push_str(&format!("fn t{}() {{ let v = {}; println(\"{{}}\", v.value()); }}\n", i, x.src));
    }
    let calls: String = (0..good.len()).map(|i| format!(" t{}();", i)).collect();
    src.push_str(&format!("fn main() {{{} }}\n", calls));
    let out = compile_and_run("units", &src);
    let mut compared = 0;
    for (x, line) in good.iter().zip(out.lines()) {
        let got: f64 = line.parse().unwrap();
        let want = x.si / x.u.scale();
        let tol = x.err / x.u.scale() + want.abs() * 1e-5; // `{}` prints 6 digits
        if tol.is_finite() {
            compared += 1;
            assert!((got - want).abs() <= tol, "{} = {}, SI model says {} ± {}", x.src, got, want, tol);
        }
    }
    assert_eq!(out.lines().count(), good.len());
    assert!(good.len() * 4 > n.min(1500) && illegal * 10 > n, "vacuous: {} legal, {} illegal", good.len(), illegal);
    eprintln!("units: {} legal run ({} compared), {} illegal, {} skipped", good.len(), compared, illegal, skipped);
}

// ------------------------------------------------------------ data races

/// What a function body does to shared state, in order.
enum Step {
    /// static, whether it writes
    Access(usize, bool),
    Call(usize),
    Critical(Vec<Step>),
}

fn gen_steps(r: &mut Rng, callees: &[usize], d: u32, out: &mut Vec<Step>, text: &mut String) {
    for _ in 0..1 + r.below(3) {
        match r.below(if d == 0 { 7 } else { 10 }) {
            0..=4 => {
                let s = r.below(3);
                // every way of touching a static: (reads or writes, source)
                let forms: [(bool, String); 9] = [
                    (false, format!("let q = N{s};")),
                    (false, format!("if N{s} > 3 {{ let q = 1; }}")),
                    (false, format!("let q = look(N{s});")),
                    (false, format!("let q = R{s}.len();")),
                    (false, format!("match R{s}.latest() {{ Some(v) => {{ let q = v; }} None => {{}} }}")),
                    (true, format!("N{s} = 4;")),
                    (true, format!("bump(mut N{s});")),
                    (true, format!("R{s}.push(1);")),
                    (true, format!("for i in 0..2 {{ A{s}[i] = 2; }}")),
                ];
                let k = r.below(forms.len());
                // N, R and A of the same number are three different statics
                let class = [0, 0, 0, 1, 1, 0, 0, 1, 2][k];
                out.push(Step::Access(s * 3 + class, forms[k].0));
                text.push_str(&forms[k].1);
            }
            5 | 6 if !callees.is_empty() => {
                let f = *r.pick(callees);
                out.push(Step::Call(f));
                text.push_str(&format!("h{f}();"));
            }
            7 | 8 => {
                let mut inner = Vec::new();
                text.push_str("critical {");
                gen_steps(r, callees, d - 1, &mut inner, text);
                text.push('}');
                out.push(Step::Critical(inner));
            }
            9 => {
                text.push_str("if true {");
                gen_steps(r, callees, d - 1, out, text);
                text.push('}');
            }
            _ => {}
        }
        text.push('\n');
    }
}

/// Every access a context performs: (static, writes, interrupts masked).
type Trace = Vec<(usize, bool, bool)>;

fn trace(steps: &[Step], fns: &[Vec<Step>], masked: bool, called: &mut [bool], out: &mut Trace) {
    for s in steps {
        match s {
            Step::Access(id, write) => out.push((*id, *write, masked)),
            Step::Call(f) => {
                called[*f] = true;
                trace(&fns[*f], fns, masked, called, out);
            }
            Step::Critical(b) => trace(b, fns, true, called, out),
        }
    }
}

#[test]
fn race_proof_matches_expanded_execution_traces() {
    let mut r = Rng(0x4ace);
    let n = cases(4000);
    let (mut races, mut clean) = (0, 0);
    for _ in 0..n {
        let mut src = String::from(
            "@realtime fn bump(mut x: i32) { x = x + 1; }\n@realtime fn look(x: i32) -> i32 { return x; }\n",
        );
        for s in 0..3 {
            src.push_str(&format!(
                "static mut N{s}: i32 = 0; static mut R{s}: RingBuf<i32, 4> = RingBuf::new(); static mut A{s}: Array<i32, 2> = [0; 2];\n"
            ));
        }
        // helpers call only later helpers
        let nh = r.below(4);
        let mut helpers = Vec::new();
        for h in 0..nh {
            let later: Vec<usize> = (h + 1..nh).collect();
            let (mut steps, mut text) = (Vec::new(), String::new());
            gen_steps(&mut r, &later, 1, &mut steps, &mut text);
            src.push_str(&format!("@realtime fn h{h}() {{ {text} }}\n"));
            helpers.push(steps);
        }
        let all: Vec<usize> = (0..nh).collect();
        // contexts: (rank, trace), where a higher rank preempts a lower one
        let mut ctx: Vec<(u32, Trace)> = Vec::new();
        let mut called = vec![false; nh];
        for c in 0..2 + r.below(3) {
            let (head, rank) = match (c, r.below(2)) {
                (0, _) => ("fn main()".to_string(), 0),
                (_, 0) => {
                    let hz = 10 * (1 + r.below(3));
                    (format!("@task(rate = {hz}[Hz]) fn c{c}()"), hz as u32)
                }
                _ => {
                    let p = 1 + r.below(3);
                    (format!("@isr(priority = {p}) fn c{c}()"), 1000 + p as u32)
                }
            };
            let (mut steps, mut text) = (Vec::new(), String::new());
            gen_steps(&mut r, &all, 2, &mut steps, &mut text);
            src.push_str(&format!("{head} {{ {text} }}\n"));
            let mut t = Vec::new();
            trace(&steps, &helpers, false, &mut called, &mut t);
            ctx.push((rank, t));
        }
        // helpers nothing runs are callable from C in the background
        for h in 0..nh {
            if !called[h] {
                let mut t = Vec::new();
                trace(&helpers[h], &helpers, false, &mut called, &mut t);
                ctx.push((0, t));
            }
        }
        let race = ctx.iter().any(|(ra, ta)| {
            ta.iter()
                .filter(|a| !a.2)
                .any(|a| ctx.iter().any(|(rb, tb)| rb > ra && tb.iter().any(|b| b.0 == a.0 && (a.1 || b.1))))
        });
        let cs = codes(&src);
        assert!(cs.iter().all(|c| *c == "E4201"), "unexpected {:?} for:\n{}", cs, src);
        assert_eq!(!cs.is_empty(), race, "compiler reports {:?}, traces race = {}:\n{}", cs, race, src);
        if race {
            races += 1;
        } else {
            clean += 1;
        }
    }
    assert!(races * 10 > n && clean * 10 > n, "unbalanced: {} races, {} clean", races, clean);
    eprintln!("races: {} rejected, {} accepted", races, clean);
}

// ------------------------------------------------------------ real-time rules

/// Random nesting of every block construct; each forbidden construct placed
/// anywhere in it adds the code it must be reported with.
fn gen_rt(r: &mut Rng, d: u32, want: &mut Vec<&'static str>) -> String {
    if d == 0 || r.below(6) == 0 {
        return match r.below(24) {
            0 => {
                want.push("E4003");
                "while n > 3 { let w = 1; }".into()
            }
            1 => {
                want.push("E4003");
                "loop { break; }".into()
            }
            2 => {
                want.push("E4003");
                "for k in 0..n { let w = k; }".into()
            }
            3 => {
                want.push("E4004");
                "println(\"x\");".into()
            }
            4 => {
                want.push("E4004");
                "untrusted();".into()
            }
            5 => {
                want.push("E4002");
                "let w = plain(n);".into()
            }
            _ => "let w = n + fine(n);".into(),
        };
    }
    let (a, b) = (gen_rt(r, d - 1, want), if r.below(2) == 0 { gen_rt(r, d - 1, want) } else { String::new() });
    match r.below(9) {
        0 => format!("if n > 1 {{ {a} }} else {{ {b} }}"),
        1 => format!("if n > 1 {{ {a} }} else if n > 0 {{ {b} }}"),
        2 => format!("match n {{ 0 => {{ {a} }} _ => {{ {b} }} }}"),
        3 => format!("for i in 0..3 {{ {a} {b} }}"),
        4 => format!("loop(max = 4) {{ {a} {b} }}"),
        5 => format!("critical {{ {a} {b} }}"),
        6 => format!("let v = if n > 2 {{ {a} 1 }} else {{ {b} 2 }};"),
        7 => format!("let v = fine(if n > 2 {{ {a} 1 }} else {{ 2 }}); {b}"),
        _ => format!("{a} {b}"),
    }
}

#[test]
fn real_time_rules_apply_at_every_nesting_depth() {
    let mut r = Rng(0x4ea1);
    let n = cases(4000);
    let mut rejected = 0;
    for _ in 0..n {
        let mut want = Vec::new();
        let body = gen_rt(&mut r, 4, &mut want);
        let src = format!(
            "extern \"C\" fn untrusted();\nfn plain(x: i32) -> i32 {{ return x; }}\n\
             @realtime fn fine(x: i32) -> i32 {{ return x; }}\n@realtime fn f(n: i32) {{ {body} }}"
        );
        let mut got = codes(&src);
        got.sort_unstable();
        want.sort_unstable();
        assert_eq!(got, want, "\n{}", src);
        rejected += !want.is_empty() as usize;
    }
    assert!(rejected * 10 > n && rejected * 10 < n * 9, "{} of {} rejected", rejected, n);
    eprintln!("real-time rules: {} of {} rejected", rejected, n);
}

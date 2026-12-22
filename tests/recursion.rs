//! Recursion that can never return (E2022), tested from both sides with random
//! programs. A function that is refused must not return in an interpreter, for
//! any of many arguments. A program that is accepted must give C code in which
//! neither GCC nor Clang finds an infinite recursion.
//! `RECURSION_CASES=N` sets the number of programs.

use std::fmt::Write as _;
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze_here, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

const HEAD: &str = "extern \"C\" fn exit(code: i32);
enum Mode { A, B }
struct Config { debug: bool, level: i32 }
const ON: bool = true;
const LIMIT: i32 = 3;
const RATE: f32 = 1.5;
const MODE: Mode = Mode::A;
const CONFIG: Config = Config { debug: false, level: 3 };
const TABLE: Array<i32, 3> = [1, 2, 3];
";

type Cond = (&'static str, fn(i32, bool) -> bool);

/// Conditions on `k` and `b`; from `OPEN` on they have only one outcome.
const CONDS: [Cond; 23] = [
    ("k < 2", |k, _| k < 2),
    ("k == 0", |k, _| k == 0),
    ("b", |_, b| b),
    ("!b", |_, b| !b),
    ("k > 5 || b", |k, b| k > 5 || b),
    ("k > 3 && !b", |k, b| k > 3 && !b),
    ("true", |_, _| true),
    ("false", |_, _| false),
    ("ON", |_, _| true),
    ("!ON", |_, _| false),
    ("LIMIT > 2", |_, _| true),
    ("LIMIT * 2 == 7 || !ON", |_, _| false),
    ("RATE * 2.0 < -1.0", |_, _| false),
    ("MODE == Mode::A", |_, _| true),
    ("CONFIG.debug", |_, _| false),
    ("CONFIG.level < 2", |_, _| false),
    ("TABLE[1] == 7", |_, _| false),
    ("k != k", |_, _| false),
    ("b == b", |_, _| true),
    ("(k as u8) >= 0", |_, _| true),
    ("(k & 7) > 9", |_, _| false),
    ("k > 5 && k < 3", |_, _| false),
    ("k < 5 || k >= 5", |_, _| true),
];
const OPEN: usize = 6;

enum S {
    Step,
    If(usize, Vec<S>, Vec<S>),
    /// `match` on a condition.
    Bool(usize, Vec<S>, Vec<S>),
    /// `match MODE`, which takes the second branch.
    Mode(Vec<S>, Vec<S>),
    While(usize, Vec<S>),
    Loop(Vec<S>),
    Times(usize, Vec<S>),
    For(usize, Vec<S>),
    Critical(Vec<S>),
    /// `f(k - 1, b)`, as a statement or followed by `?`.
    Call(usize, bool),
    /// `if f(k - 1, b).is_some() { .. }`
    Test(usize, Vec<S>),
    Exit,
    Break,
    Continue,
    Return(bool),
    /// `return f(k - 1, b);`
    Tail(usize),
}

struct Gen<'a> {
    r: &'a mut Rng,
    funs: usize,
    in_loop: bool,
    critical: bool,
}

impl Gen<'_> {
    fn cond(&mut self) -> usize {
        if self.r.below(3) > 0 {
            self.r.below(OPEN)
        } else {
            self.r.below(CONDS.len())
        }
    }

    fn body(&mut self, depth: usize) -> Vec<S> {
        (0..self.r.below(3)).map(|_| self.stmt(depth)).collect()
    }

    fn looped(&mut self, depth: usize) -> Vec<S> {
        let was = std::mem::replace(&mut self.in_loop, true);
        let mut b = self.body(depth);
        b.push(self.stmt(0));
        self.in_loop = was;
        b
    }

    fn stmt(&mut self, depth: usize) -> S {
        let (g, d) = (self.r.below(self.funs), depth.saturating_sub(1));
        // control may not leave a critical section
        let leave = !self.critical;
        match self.r.below(if depth == 0 { 10 } else { 22 }) {
            0 | 1 => S::Call(g, false),
            2 if leave => S::Call(g, true),
            3 if leave => S::Tail(g),
            4 | 5 if leave => S::Return(self.r.below(2) == 0),
            6 if self.in_loop && leave => S::Break,
            7 if self.in_loop && leave => S::Continue,
            8 if self.r.below(3) == 0 => S::Exit,
            0..=9 => S::Step,
            10..=13 => S::If(self.cond(), self.body(d), self.body(d)),
            14 => S::Bool(self.cond(), self.body(d), self.body(d)),
            15 => S::Mode(self.body(d), self.body(d)),
            16 => S::While(self.cond(), self.looped(d)),
            17 => S::Loop(self.looped(d)),
            18 => S::Times(self.r.below(3), self.looped(d)),
            19 => S::For(self.r.below(3), self.looped(d)),
            20 => S::Test(g, self.body(d)),
            _ => {
                let was = std::mem::replace(&mut self.critical, true);
                let b = self.body(d);
                self.critical = was;
                S::Critical(b)
            }
        }
    }
}

fn print(b: &[S], p: usize, out: &mut String) {
    let block = |out: &mut String, head: &str, b: &[S]| {
        let _ = write!(out, "{} {{ ", head);
        print(b, p, out);
        out.push_str("} ");
    };
    for s in b {
        match s {
            S::Step => out.push_str("k = k + 1; "),
            S::If(c, t, e) => {
                block(out, &format!("if {}", CONDS[*c].0), t);
                block(out, "else", e);
            }
            S::Bool(c, t, e) => {
                block(out, &format!("match {} {{ true =>", CONDS[*c].0), t);
                block(out, "_ =>", e);
                out.push_str("} ");
            }
            S::Mode(t, e) => {
                block(out, "match MODE { Mode::B =>", t);
                block(out, "_ =>", e);
                out.push_str("} ");
            }
            S::While(c, b) => block(out, &format!("while {}", CONDS[*c].0), b),
            S::Loop(b) => block(out, "loop", b),
            S::Times(n, b) => block(out, &format!("loop(max = {})", n), b),
            S::For(n, b) => block(out, &format!("for i in 0..{}", n), b),
            S::Critical(b) => block(out, "critical", b),
            S::Call(g, q) => {
                let _ = write!(out, "p{}_{}(k - 1, b){}; ", p, g, if *q { "?" } else { "" });
            }
            S::Test(g, b) => block(out, &format!("if p{}_{}(k - 1, b).is_some()", p, g), b),
            S::Exit => out.push_str("exit(0); "),
            S::Break => out.push_str("break; "),
            S::Continue => out.push_str("continue; "),
            S::Return(some) => out.push_str(if *some { "return Some(k); " } else { "return None; " }),
            S::Tail(g) => {
                let _ = write!(out, "return p{}_{}(k - 1, b); ", p, g);
            }
        }
    }
}

/// The functions `p<p>_<i>`. Those that are `fixed` have one more way to return.
fn source(funs: &[Vec<S>], p: usize, fixed: &[bool]) -> String {
    let mut out = String::new();
    for (i, f) in funs.iter().enumerate() {
        let _ = write!(out, "fn p{}_{}(n: i32, b: bool) -> Option<i32> {{ let mut k = n; ", p, i);
        if fixed[i] {
            out.push_str("if k == 77 { return None; } ");
        }
        print(f, p, &mut out);
        out.push_str("}\n");
    }
    out
}

enum Flow {
    Next,
    Break,
    Continue,
    Return(bool),
    /// The program ends, or runs out of fuel.
    Never,
}

struct Run<'a> {
    funs: &'a [Vec<S>],
    fixed: &'a [bool],
    fuel: usize,
}

impl Run<'_> {
    /// Whether the function returns `Some`, if it returns.
    fn call(&mut self, f: usize, n: i32, b: bool, depth: usize) -> Option<bool> {
        if depth == 0 {
            return None;
        }
        if self.fixed[f] && n == 77 {
            return Some(false);
        }
        let funs = self.funs;
        match self.block(&funs[f], &mut { n }, b, depth) {
            Flow::Return(some) => Some(some),
            _ => None,
        }
    }

    fn block(&mut self, body: &[S], k: &mut i32, b: bool, depth: usize) -> Flow {
        for s in body {
            if self.fuel == 0 {
                return Flow::Never;
            }
            self.fuel -= 1;
            let flow = match s {
                S::Step => {
                    *k += 1;
                    Flow::Next
                }
                S::If(c, t, e) | S::Bool(c, t, e) => {
                    let branch = if CONDS[*c].1(*k, b) { t } else { e };
                    self.block(branch, k, b, depth)
                }
                S::Mode(_, e) => self.block(e, k, b, depth),
                S::Critical(x) => self.block(x, k, b, depth),
                S::While(c, x) => self.repeat(usize::MAX, *c, x, k, b, depth),
                S::Loop(x) => self.repeat(usize::MAX, OPEN, x, k, b, depth),
                S::Times(n, x) | S::For(n, x) => self.repeat(*n, OPEN, x, k, b, depth),
                S::Call(g, q) => match self.call(*g, *k - 1, b, depth - 1) {
                    Some(false) if *q => Flow::Return(false),
                    Some(_) => Flow::Next,
                    None => Flow::Never,
                },
                S::Test(g, x) => match self.call(*g, *k - 1, b, depth - 1) {
                    Some(true) => self.block(x, k, b, depth),
                    Some(false) => Flow::Next,
                    None => Flow::Never,
                },
                S::Tail(g) => self.call(*g, *k - 1, b, depth - 1).map_or(Flow::Never, Flow::Return),
                S::Exit => Flow::Never,
                S::Break => Flow::Break,
                S::Continue => Flow::Continue,
                S::Return(some) => Flow::Return(*some),
            };
            if !matches!(flow, Flow::Next) {
                return flow;
            }
        }
        Flow::Next
    }

    fn repeat(&mut self, times: usize, c: usize, x: &[S], k: &mut i32, b: bool, depth: usize) -> Flow {
        for _ in 0..times {
            if self.fuel == 0 {
                return Flow::Never;
            }
            self.fuel -= 1;
            if !CONDS[c].1(*k, b) {
                break;
            }
            match self.block(x, k, b, depth) {
                Flow::Next | Flow::Continue => {}
                Flow::Break => break,
                out => return out,
            }
        }
        Flow::Next
    }
}

/// The functions that are refused, all with E2022.
fn refused(src: &str) -> Vec<usize> {
    let a = analyze_here("r.ty", src, &Loader::None, &Options::default());
    let bad = a.diags.items.iter().map(|d| {
        assert_eq!(d.code, "E2022", "{}", a.file.render_all(&a.diags));
        src[d.span.lo as usize..d.span.hi as usize].rsplit('_').next().unwrap().parse().unwrap()
    });
    bad.collect()
}

/// Compiles `src` with every compiler there is; returns the first complaint.
fn compile(src: &str, name: usize) -> Option<String> {
    let a = analyze_here("r.ty", src, &Loader::None, &Options::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let dir = std::env::temp_dir().join(format!("tachyon-recursion-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let c = dir.join("r.c");
    std::fs::write(&c, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let clang = Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success());
    // GCC looks for it when it optimises, before and after inlining
    let mut builds = vec![("cc", "-O0"), ("cc", "-O2")];
    builds.extend(clang.then_some(("clang", "-fsyntax-only")));
    let complaint = builds.into_iter().find_map(|(cc, how)| {
        let out = Command::new(cc)
            .args(["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits"])
            .args(["-Wno-tautological-compare", "-DTY_HOST", how, "-c", "-o"])
            .arg(dir.join("r.o"))
            .arg(&c)
            .output()
            .unwrap();
        (!out.status.success()).then(|| format!("{} {}:\n{}", cc, how, String::from_utf8_lossy(&out.stderr)))
    });
    let _ = std::fs::remove_dir_all(&dir);
    complaint
}

/// Checks programs `first..first + count`: as long as a function is refused, it
/// gets a way to return. Returns the numbers of functions that needed this, and
/// of the others.
fn check(first: usize, count: usize) -> (usize, usize) {
    let (mut bad, mut good) = (0, 0);
    let mut accepted = String::from(HEAD);
    for p in first..first + count {
        let mut r = Rng(p as u64 * 7919 + 1);
        let n = 1 + r.below(4);
        let funs: Vec<Vec<S>> = (0..n)
            .map(|_| {
                let mut g = Gen { r: &mut r, funs: n, in_loop: false, critical: false };
                let mut b = g.body(3);
                b.push(g.stmt(3));
                b.push(if g.r.below(2) == 0 { S::Tail(g.r.below(n)) } else { S::Return(true) });
                b
            })
            .collect();
        let mut fixed = vec![false; n];
        let src = loop {
            let src = source(&funs, p, &fixed);
            let names = refused(&(String::from(HEAD) + &src));
            if names.is_empty() {
                break src;
            }
            for &f in &names {
                for (k, b) in (-4..10).flat_map(|k| [(k, false), (k, true)]) {
                    let out = Run { funs: &funs, fixed: &fixed, fuel: 3000 }.call(f, k, b, 60);
                    assert!(out.is_none(), "`p{}_{}({}, {})` returns, but is refused:\n{}", p, f, k, b, src);
                }
            }
            names.iter().for_each(|&f| assert!(!std::mem::replace(&mut fixed[f], true), "still refused:\n{}", src));
        };
        let needed = fixed.iter().filter(|x| **x).count();
        bad += needed;
        good += n - needed;
        accepted += &src;
    }
    if let Some(why) = compile(&accepted, first) {
        let path = std::env::temp_dir().join(format!("tachyon-recursion-failed-{}.ty", first));
        std::fs::write(&path, &accepted).unwrap();
        panic!("{}\nsource in {}", why, path.display());
    }
    (bad, good)
}

#[test]
fn refused_functions_never_return_and_the_rest_compiles() {
    let cases: usize = std::env::var("RECURSION_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(1600);
    let batches = cases.div_ceil(40);
    let work = |w: usize| (w..batches).step_by(4).map(|i| check(i * 40, 40)).collect::<Vec<_>>();
    let all: Vec<(usize, usize)> = std::thread::scope(|sc| {
        let spawn = |w| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, move || work(w)).unwrap();
        let hs: Vec<_> = (0..4).map(spawn).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let (bad, good) = all.iter().fold((0, 0), |s, x| (s.0 + x.0, s.1 + x.1));
    eprintln!("{} functions needed a way to return, {} did not", bad, good);
    assert!(bad > cases / 8 && good > cases / 2, "the programs do not test much");
}

//! Bounds proofs (E3005) of random programs against a reference interpreter.
//!
//! The programs change integer variables of every type in branches, loops,
//! calls and through references, some of which name the same static. An index
//! that is out of range when the interpreter runs the program must have been
//! refused by the compiler. Then every refused index is clamped, which makes
//! the program valid, and the compiled C must behave like the interpreter,
//! with the sanitizers of the C compiler watching.
//!
//! `BOUNDS_CASES=N` sets the number of programs.

use std::collections::HashSet;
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
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

/// (name, bits, signed)
const KINDS: [(&str, u32, bool); 8] = [
    ("i32", 32, true),
    ("u32", 32, false),
    ("u8", 8, false),
    ("i8", 8, true),
    ("i64", 64, true),
    ("u64", 64, false),
    ("i16", 16, true),
    ("u16", 16, false),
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
    let v = match r.below(12) {
        0 => lo,
        1 => hi,
        2 => hi - r.below(4) as i128,
        3 | 4 => -(r.below(9) as i128),
        _ => r.below(10) as i128,
    };
    v.clamp(lo, hi)
}

// ------------------------------------------------------------ programs

/// `(name, element kind, length)`; the last one is a static.
const ARRAYS: [(&str, usize, i128); 3] = [("xs", 0, 8), ("ys", 2, 5), ("GA", 0, 6)];
/// The static `G`, and the parameters `r0` and `r1` that may refer to it.
const G: usize = 0;
const SHARED: usize = 1;

type Site = usize;

enum E {
    Lit(i128),
    Var(usize),
    Neg(Box<X>),
    Not(Box<X>),
    Bin(&'static str, Box<X>, Box<X>),
    Cast(Box<X>),
    Fun(&'static str, Vec<X>),
    If(Box<C>, Box<X>, Box<X>),
    Elem(usize, Site, Box<X>),
    /// `step_k(mut var, by)`: adds and returns the new value.
    Step(usize, Box<X>),
    /// The same for an element.
    StepElem(usize, Site, Box<X>, Box<X>),
    /// `tick()` adds 1 to the static `G`.
    Tick,
}
/// An expression and its kind.
struct X(usize, E);

enum C {
    Cmp(&'static str, X, X),
    And(Box<C>, Box<C>),
    Or(Box<C>, Box<C>),
    Not(Box<C>),
    Lit(bool),
}

enum S {
    Let(usize, X),
    Set(usize, Option<&'static str>, X),
    SetElem(usize, Site, X, Option<&'static str>, X),
    If(C, Vec<S>, Vec<S>),
    Match(usize, Vec<(i128, Vec<S>)>, Vec<S>),
    While(C, Vec<S>),
    Loop(Option<u32>, Vec<S>),
    For(usize, X, X, Vec<S>),
    Break,
    Continue,
    Return,
}

struct Var {
    name: String,
    kind: usize,
    mutable: bool,
}

struct Gen {
    r: Rng,
    vars: Vec<Var>,
    /// Variables in scope.
    scope: Vec<usize>,
    sites: usize,
}

const OPS: [&str; 10] = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"];
const CMPS: [&str; 6] = ["<", "<=", ">", ">=", "==", "!="];

impl Gen {
    fn var(&mut self, name: &str, kind: usize, mutable: bool) -> usize {
        self.vars.push(Var { name: format!("{}{}", name, self.vars.len()), kind, mutable });
        self.vars.len() - 1
    }

    fn site(&mut self) -> Site {
        self.sites += 1;
        self.sites - 1
    }

    fn some_var(&mut self, mutable: bool) -> usize {
        let vs: Vec<usize> = self.scope.iter().copied().filter(|v| self.vars[*v].mutable || !mutable).collect();
        // recent ones are more interesting
        vs[vs.len() - 1 - self.r.below(vs.len()).min(self.r.below(vs.len()))]
    }

    fn lit(&mut self, k: usize) -> X {
        X(k, E::Lit(literal(&mut self.r, k)))
    }

    fn atom(&mut self, k: usize) -> X {
        if self.r.below(4) == 0 {
            return self.lit(k);
        }
        let v = self.some_var(false);
        let vk = self.vars[v].kind;
        let x = X(vk, E::Var(v));
        if vk == k {
            x
        } else {
            X(k, E::Cast(Box::new(x)))
        }
    }

    fn index(&mut self, d: u32) -> (usize, Site, Box<X>) {
        let a = self.r.below(3);
        let v = self.some_var(false);
        let k = self.vars[v].kind;
        let x = match self.r.below(8) {
            0..=2 => X(k, E::Var(v)),
            3 => X(k, E::Bin(self.r.pick(&["+", "-"]), Box::new(X(k, E::Var(v))), Box::new(X(k, E::Lit(1))))),
            4 => {
                let x = Box::new(self.x(k, d));
                X(k, E::Bin(self.r.pick(&["%", "&"]), x, Box::new(X(k, E::Lit(ARRAYS[a].2 - self.r.below(2) as i128)))))
            }
            5 => {
                let x = self.x(k, d);
                X(k, E::Fun("clamp", vec![x, X(k, E::Lit(0)), X(k, E::Lit(ARRAYS[a].2 - 1))]))
            }
            _ => self.x(k, d),
        };
        (a, self.site(), Box::new(x))
    }

    fn x(&mut self, k: usize, d: u32) -> X {
        if d == 0 {
            return self.atom(k);
        }
        let d = d - 1;
        let e = match self.r.below(16) {
            0..=5 => {
                let op = self.r.pick(&OPS);
                let l = self.x(k, d);
                E::Bin(op, Box::new(l), Box::new(if self.r.below(2) == 0 { self.lit(k) } else { self.x(k, d) }))
            }
            6 if KINDS[k].2 => E::Neg(Box::new(self.x(k, d))),
            7 => E::Not(Box::new(self.x(k, d))),
            8 => {
                let from = self.r.below(8);
                E::Cast(Box::new(self.x(from, d)))
            }
            9 => {
                let (f, n) = self.r.pick(&[("min", 2), ("max", 2), ("clamp", 3), ("abs", 1)]);
                E::Fun(f, (0..n).map(|_| self.x(k, d)).collect())
            }
            10 => E::If(Box::new(self.c(d)), Box::new(self.x(k, d)), Box::new(self.x(k, d))),
            11 | 12 => {
                let (a, s, i) = self.index(d);
                let x = X(ARRAYS[a].1, E::Elem(a, s, i));
                return if x.0 == k { x } else { X(k, E::Cast(Box::new(x))) };
            }
            13 => {
                let v = self.some_var(true);
                let vk = self.vars[v].kind;
                let x = X(vk, E::Step(v, Box::new(self.lit(vk))));
                return if vk == k { x } else { X(k, E::Cast(Box::new(x))) };
            }
            14 if self.r.below(3) == 0 => {
                let (a, s, i) = self.index(d);
                let ak = ARRAYS[a].1;
                let by = self.x(ak, d);
                let x = X(ak, E::StepElem(a, s, i, Box::new(by)));
                return if ak == k { x } else { X(k, E::Cast(Box::new(x))) };
            }
            15 if k == 1 => E::Tick,
            _ => return self.atom(k),
        };
        X(k, e)
    }

    fn c(&mut self, d: u32) -> C {
        match self.r.below(12) {
            0 | 1 if d > 0 => C::And(Box::new(self.c(d - 1)), Box::new(self.c(d - 1))),
            2 if d > 0 => C::Or(Box::new(self.c(d - 1)), Box::new(self.c(d - 1))),
            3 if d > 0 => C::Not(Box::new(self.c(d - 1))),
            4 if d > 0 => C::Lit(self.r.below(2) == 0),
            // `0 <= v && v < n`
            5 | 6 => {
                let v = self.some_var(false);
                let k = self.vars[v].kind;
                let hi = 1 + self.r.below(9) as i128;
                C::And(
                    Box::new(C::Cmp(">=", X(k, E::Var(v)), X(k, E::Lit(0)))),
                    Box::new(C::Cmp("<", X(k, E::Var(v)), X(k, E::Lit(hi)))),
                )
            }
            // the right side changes what the left side was
            7 if self.r.below(2) == 0 => {
                let v = self.some_var(true);
                let k = self.vars[v].kind;
                let r = X(k, E::Step(v, Box::new(self.lit(k))));
                let r = X(k, E::Bin(self.r.pick(&["&", "%"]), Box::new(r), Box::new(X(k, E::Lit(7)))));
                C::Cmp(self.r.pick(&CMPS), X(k, E::Var(v)), r)
            }
            _ => {
                let v = self.some_var(false);
                let k = self.vars[v].kind;
                let l = if self.r.below(3) > 0 { X(k, E::Var(v)) } else { self.x(k, 1) };
                let r = if self.r.below(3) > 0 { self.lit(k) } else { self.x(k, 1) };
                let op = self.r.pick(&CMPS);
                if self.r.below(4) == 0 {
                    C::Cmp(op, r, l)
                } else {
                    C::Cmp(op, l, r)
                }
            }
        }
    }

    fn body(&mut self, d: u32, looped: bool) -> Vec<S> {
        let n = self.scope.len();
        let mut out = Vec::new();
        for _ in 0..1 + self.r.below(4) {
            out.push(self.s(d, looped));
        }
        if self.r.below(8) == 0 {
            out.push(match self.r.below(3) {
                0 => S::Return,
                1 if looped => S::Break,
                _ if looped => S::Continue,
                _ => S::Return,
            });
        }
        self.scope.truncate(n);
        out
    }

    fn s(&mut self, d: u32, looped: bool) -> S {
        let max = if d > 0 { 16 } else { 9 };
        match self.r.below(max) {
            0 => {
                let k = self.r.below(8);
                let x = self.x(k, 2);
                let mutable = self.r.below(2) == 0;
                let v = self.var("n", k, mutable);
                self.scope.push(v);
                S::Let(v, x)
            }
            1..=3 => {
                let v = self.some_var(true);
                let k = self.vars[v].kind;
                if self.r.below(2) == 0 {
                    S::Set(v, Some(self.r.pick(&["+", "-", "*", "/"])), X(k, E::Lit(1 + self.r.below(3) as i128)))
                } else {
                    S::Set(v, None, self.x(k, 2))
                }
            }
            4..=8 => {
                let (a, s, i) = self.index(1);
                let op = self.r.pick(&[None, None, Some("+"), Some("-"), Some("*")]);
                let d = self.r.below(3) as u32;
                S::SetElem(a, s, *i, op, self.x(ARRAYS[a].1, d))
            }
            9..=11 => {
                let c = self.c(2);
                let t = self.body(d - 1, looped);
                S::If(c, t, if self.r.below(2) == 0 { self.body(d - 1, looped) } else { Vec::new() })
            }
            12 => {
                let v = self.some_var(false);
                let k = self.vars[v].kind;
                let mut ps: Vec<i128> = (0..1 + self.r.below(3)).map(|_| literal(&mut self.r, k)).collect();
                ps.sort_unstable();
                ps.dedup();
                let arms = ps.into_iter().map(|p| (p, self.body(d - 1, looped))).collect();
                S::Match(v, arms, self.body(d - 1, looped))
            }
            13 => S::While(self.c(1), self.body(d - 1, true)),
            14 => {
                let max = if self.r.below(3) > 0 { Some(self.r.below(12) as u32) } else { None };
                S::Loop(max, self.body(d - 1, true))
            }
            _ => {
                let k = self.r.below(8);
                let (a, b) = (self.x(k, 1), self.x(k, 1));
                let b = if self.r.below(2) == 0 { X(k, E::Lit(self.r.below(9) as i128)) } else { b };
                let v = self.var("i", k, false);
                self.scope.push(v);
                let body = self.body(d - 1, true);
                self.scope.pop();
                S::For(v, a, b, body)
            }
        }
    }
}

struct Program {
    vars: Vec<Var>,
    /// Immutable parameters, then mutable variables with their first values.
    params: Vec<usize>,
    locals: Vec<(usize, i128)>,
    body: Vec<S>,
    sites: usize,
}

fn gen_program(seed: usize) -> Program {
    let shared = |name: &str, kind| Var { name: name.into(), kind, mutable: true };
    let mut g = Gen {
        r: Rng(0xb0bd_0001 + seed as u64 * 7919),
        vars: vec![shared("G", 1), shared("r0", 1), shared("r1", 1)],
        scope: vec![G, SHARED, SHARED + 1],
        sites: 0,
    };
    for _ in 0..5 {
        g.r.below(2);
    }
    let params: Vec<usize> = (0..2)
        .map(|_| {
            let k = g.r.below(8);
            g.var("p", k, false)
        })
        .collect();
    let locals: Vec<(usize, i128)> = (0..3)
        .map(|_| {
            let k = g.r.below(8);
            (g.var("v", k, true), literal(&mut g.r, k))
        })
        .collect();
    g.scope.extend(&params);
    g.scope.extend(locals.iter().map(|l| l.0));
    let mut body = Vec::new();
    for _ in 0..2 + g.r.below(5) {
        let s = g.s(3, false);
        body.push(s);
    }
    Program { vars: g.vars, params, locals, body, sites: g.sites }
}

// ------------------------------------------------------------ source text

struct Text<'a> {
    p: &'a Program,
    clamped: &'a HashSet<Site>,
    out: String,
    /// Where each index is in the text.
    spans: Vec<(usize, usize)>,
}

impl Text<'_> {
    fn name(&self, v: usize) -> &str {
        &self.p.vars[v].name
    }

    fn index(&mut self, a: usize, s: Site, i: &X) {
        self.out += ARRAYS[a].0;
        self.out.push('[');
        let lo = self.out.len();
        if self.clamped.contains(&s) {
            self.out += "clamp(";
            self.x(i);
            let _ = write!(self.out, ", 0, {})", ARRAYS[a].2 - 1);
        } else {
            self.x(i);
        }
        self.spans[s] = (lo, self.out.len());
        self.out.push(']');
    }

    fn list(&mut self, open: String, xs: &[&X]) {
        self.out += &open;
        for (i, x) in xs.iter().enumerate() {
            self.out += if i > 0 { ", " } else { "" };
            self.x(x);
        }
        self.out.push(')');
    }

    fn x(&mut self, x: &X) {
        let kind = KINDS[x.0].0;
        match &x.1 {
            E::Lit(v) => {
                let _ = write!(self.out, "({} as {})", v, kind);
            }
            E::Var(v) => self.out += &self.p.vars[*v].name,
            E::Neg(a) => self.list("(-".into(), &[a]),
            E::Not(a) => self.list("(!".into(), &[a]),
            E::Bin(op, a, b) => {
                self.out.push('(');
                self.x(a);
                let _ = write!(self.out, " {} ", op);
                self.x(b);
                self.out.push(')');
            }
            E::Cast(a) => {
                self.out.push('(');
                self.x(a);
                let _ = write!(self.out, " as {})", kind);
            }
            E::Fun(f, xs) => self.list(format!("{}(", f), &xs.iter().collect::<Vec<_>>()),
            E::If(c, a, b) => {
                self.out += "(if ";
                self.c(c);
                self.out += " { ";
                self.x(a);
                self.out += " } else { ";
                self.x(b);
                self.out += " })";
            }
            E::Elem(a, s, i) => self.index(*a, *s, i),
            E::Step(v, by) => {
                let open = format!("step_{}(mut {}, ", kind, self.name(*v));
                self.list(open, &[by]);
            }
            E::StepElem(a, s, i, by) => {
                let _ = write!(self.out, "step_{}(mut ", kind);
                self.index(*a, *s, i);
                self.list(", ".into(), &[by]);
            }
            E::Tick => self.out += "tick()",
        }
    }

    fn c(&mut self, c: &C) {
        self.out.push('(');
        match c {
            C::Cmp(op, a, b) => {
                self.x(a);
                let _ = write!(self.out, " {} ", op);
                self.x(b);
            }
            C::And(a, b) | C::Or(a, b) => {
                self.c(a);
                self.out += if matches!(c, C::And(..)) { " && " } else { " || " };
                self.c(b);
            }
            C::Not(a) => {
                self.out.push('!');
                self.c(a);
            }
            C::Lit(v) => self.out += &v.to_string(),
        }
        self.out.push(')');
    }

    fn block(&mut self, b: &[S]) {
        self.out += " {\n";
        b.iter().for_each(|s| self.s(s));
        self.out += "}\n";
    }

    fn s(&mut self, s: &S) {
        let eq = |op: &Option<&str>| format!(" {}= ", op.unwrap_or(""));
        match s {
            S::Let(v, x) => {
                let v = &self.p.vars[*v];
                let _ = write!(self.out, "let {}{} = ", if v.mutable { "mut " } else { "" }, v.name);
                self.x(x);
                self.out += ";\n";
            }
            S::Set(v, op, x) => {
                self.out += &format!("{}{}", self.name(*v), eq(op));
                self.x(x);
                self.out += ";\n";
            }
            S::SetElem(a, s, i, op, x) => {
                self.index(*a, *s, i);
                self.out += &eq(op);
                self.x(x);
                self.out += ";\n";
            }
            S::If(c, t, f) => {
                self.out += "if ";
                self.c(c);
                self.block(t);
                if !f.is_empty() {
                    self.out += "else";
                    self.block(f);
                }
            }
            S::Match(v, arms, rest) => {
                self.out += &format!("match {} {{\n", self.name(*v));
                for (p, b) in arms {
                    let _ = write!(self.out, "{} =>", p);
                    self.block(b);
                }
                self.out += "_ =>";
                self.block(rest);
                self.out += "}\n";
            }
            S::While(c, b) => {
                self.out += "while ";
                self.c(c);
                self.block(b);
            }
            S::Loop(max, b) => {
                self.out += &max.map_or("loop".into(), |n| format!("loop(max = {})", n));
                self.block(b);
            }
            S::For(v, a, b, body) => {
                self.out += &format!("for {} in ", self.name(*v));
                self.x(a);
                self.out += "..";
                self.x(b);
                self.block(body);
            }
            S::Break => self.out += "break;\n",
            S::Continue => self.out += "continue;\n",
            S::Return => self.out += "return;\n",
        }
    }
}

fn prelude() -> String {
    let mut s = String::from(
        "static mut G: u32 = 0;\nstatic mut GA: Array<i32, 6> = [0; 6];
fn tick() -> u32 { G = G + 1; return G; }\n",
    );
    for (k, ..) in KINDS {
        s += &format!("fn step_{k}(mut a: {k}, by: {k}) -> {k} {{ a = a + by; return a; }}\n");
    }
    s
}

/// The function `f<n>` after `before`, and the span of each index.
fn render(p: &Program, n: usize, clamped: &HashSet<Site>, before: String) -> (String, Vec<(usize, usize)>) {
    let mut t = Text { p, clamped, out: before, spans: vec![(0, 0); p.sites] };
    let ty = |v: usize| KINDS[p.vars[v].kind].0;
    let ps: Vec<String> = p.params.iter().map(|v| format!("{}: {}", t.name(*v), ty(*v))).collect();
    t.out += &format!("fn f{}(mut r0: u32, mut r1: u32, {}) {{\n", n, ps.join(", "));
    t.out += "let mut xs: Array<i32, 8> = [0; 8];\nlet mut ys: Array<u8, 5> = [0; 5];\n";
    for (v, x) in &p.locals {
        t.out += &format!("let mut {}: {} = {};\n", t.name(*v), ty(*v), x);
    }
    p.body.iter().for_each(|s| t.s(s));
    let shown: Vec<&str> =
        p.locals.iter().map(|l| t.name(l.0)).chain(["r0", "r1", "xs[0]", "xs[3]", "xs[7]"]).collect();
    t.out += &format!("println(\"{}\", {}, ys[4]);\n}}\n", ["{}"; 9].join(" "), shown.join(", "));
    // all three names for the same static
    t.out += &format!("fn g{n}(mut r: u32, {}) {{ f{n}(mut r, mut G, {}); }}\n", ps.join(", "), {
        p.params.iter().map(|v| t.name(*v).to_string()).collect::<Vec<_>>().join(", ")
    });
    (t.out, t.spans)
}

// ------------------------------------------------------------ interpreter

enum Exit {
    Break,
    Continue,
    Return,
    /// Out of steps.
    Stuck,
}

struct Run<'a> {
    p: &'a Program,
    clamped: &'a HashSet<Site>,
    cells: Vec<i128>,
    /// The cell of each variable.
    at: Vec<usize>,
    arrays: Vec<Vec<i128>>,
    steps: u32,
    /// Sites that ran, and those with an index out of range.
    seen: HashSet<Site>,
    bad: HashSet<Site>,
}

type R<T> = Result<T, Exit>;

impl Run<'_> {
    fn get(&self, v: usize) -> i128 {
        self.cells[self.at[v]]
    }

    fn set(&mut self, v: usize, x: i128) {
        let c = self.at[v];
        self.cells[c] = x;
    }

    fn step(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > 3000 {
            Err(Exit::Stuck)
        } else {
            Ok(())
        }
    }

    /// The element to use, or `None` if it is out of range.
    fn index(&mut self, a: usize, s: Site, i: &X) -> R<Option<usize>> {
        let mut v = self.x(i)?;
        let n = ARRAYS[a].2;
        if self.clamped.contains(&s) {
            v = v.clamp(0, n - 1);
        }
        self.seen.insert(s);
        if !(0..n).contains(&v) {
            self.bad.insert(s);
            return Ok(None);
        }
        Ok(Some(v as usize))
    }

    fn x(&mut self, x: &X) -> R<i128> {
        self.step()?;
        let k = x.0;
        let v = match &x.1 {
            E::Lit(v) => *v,
            E::Var(v) => self.get(*v),
            E::Neg(a) => -self.x(a)?,
            E::Not(a) => !self.x(a)?,
            E::Bin(op, a, b) => {
                let a = self.x(a)?;
                let b = self.x(b)?;
                arith(op, a, b, k)
            }
            E::Cast(a) => self.x(a)?,
            E::Fun(f, xs) => {
                let v = xs.iter().map(|x| self.x(x)).collect::<R<Vec<_>>>()?;
                match *f {
                    "abs" => v[0].abs(),
                    "min" => v[0].min(v[1]),
                    "max" => v[0].max(v[1]),
                    _ if v[0] < v[1] => v[1],
                    _ => v[0].min(v[2]),
                }
            }
            E::If(c, a, b) => {
                if self.c(c)? {
                    self.x(a)?
                } else {
                    self.x(b)?
                }
            }
            E::Elem(a, s, i) => {
                // left to right: the array as it is before the index is evaluated
                let array = self.arrays[*a].clone();
                self.index(*a, *s, i)?.map_or(0, |i| array[i])
            }
            E::Step(v, by) => {
                let by = self.x(by)?;
                self.set(*v, wrap(self.get(*v) + by, k));
                self.get(*v)
            }
            E::StepElem(a, s, i, by) => {
                let i = self.index(*a, *s, i)?;
                let by = self.x(by)?;
                match i {
                    Some(i) => {
                        self.arrays[*a][i] = wrap(self.arrays[*a][i] + by, k);
                        self.arrays[*a][i]
                    }
                    None => 0,
                }
            }
            E::Tick => {
                self.set(G, wrap(self.get(G) + 1, 1));
                self.get(G)
            }
        };
        Ok(wrap(v, k))
    }

    fn c(&mut self, c: &C) -> R<bool> {
        Ok(match c {
            C::Cmp(op, a, b) => {
                let a = self.x(a)?;
                let b = self.x(b)?;
                match *op {
                    "<" => a < b,
                    "<=" => a <= b,
                    ">" => a > b,
                    ">=" => a >= b,
                    "==" => a == b,
                    _ => a != b,
                }
            }
            C::And(a, b) => self.c(a)? && self.c(b)?,
            C::Or(a, b) => self.c(a)? || self.c(b)?,
            C::Not(a) => !self.c(a)?,
            C::Lit(v) => *v,
        })
    }

    fn block(&mut self, b: &[S]) -> R<()> {
        b.iter().try_for_each(|s| self.s(s))
    }

    /// Runs the body of a loop once; false: leave the loop.
    fn round(&mut self, b: &[S]) -> R<bool> {
        self.step()?;
        match self.block(b) {
            Err(Exit::Break) => Ok(false),
            Err(Exit::Continue) | Ok(()) => Ok(true),
            Err(e) => Err(e),
        }
    }

    fn s(&mut self, s: &S) -> R<()> {
        match s {
            S::Let(v, x) => {
                let x = self.x(x)?;
                self.set(*v, x);
            }
            S::Set(v, op, x) => {
                let old = self.get(*v);
                let new = self.x(x)?;
                self.set(*v, op.map_or(new, |op| arith(op, old, new, self.p.vars[*v].kind)));
            }
            S::SetElem(a, s, i, op, x) => {
                let i = self.index(*a, *s, i)?;
                let old = i.map_or(0, |i| self.arrays[*a][i]);
                let new = self.x(x)?;
                if let Some(i) = i {
                    self.arrays[*a][i] = op.map_or(new, |op| arith(op, old, new, ARRAYS[*a].1));
                }
            }
            S::If(c, t, f) => {
                let b = if self.c(c)? { t } else { f };
                self.block(b)?;
            }
            S::Match(v, arms, rest) => {
                let x = self.get(*v);
                self.block(arms.iter().find(|a| a.0 == x).map_or(rest, |a| &a.1))?;
            }
            S::While(c, b) => while self.c(c)? && self.round(b)? {},
            S::Loop(max, b) => {
                let mut n = 0;
                while max.is_none_or(|m| n < m) && self.round(b)? {
                    n += 1;
                }
            }
            S::For(v, a, b, body) => {
                let a = self.x(a)?;
                let b = self.x(b)?;
                for i in a..b {
                    self.set(*v, i);
                    if !self.round(body)? {
                        break;
                    }
                }
            }
            S::Break => return Err(Exit::Break),
            S::Continue => return Err(Exit::Continue),
            S::Return => return Err(Exit::Return),
        }
        Ok(())
    }
}

fn arith(op: &str, a: i128, b: i128, k: usize) -> i128 {
    let n = b & (KINDS[k].1 as i128 - 1);
    let v = match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a.wrapping_mul(b),
        "/" | "%" if b == 0 => 0,
        "/" => a / b,
        "%" => a % b,
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "<<" => a << n,
        _ => a >> n,
    };
    wrap(v, k)
}

/// How the shared variables are bound: apart, `r0` = `G`, or all to `G`.
type Input = (usize, Vec<i128>);

fn inputs(p: &Program, r: &mut Rng) -> Input {
    let mut v: Vec<i128> = (0..3).map(|_| literal(r, 1)).collect();
    v.extend(p.params.iter().map(|v| literal(r, p.vars[*v].kind)));
    (r.below(3), v)
}

/// Runs the program; `None` for the output if it does not end.
fn run<'a>(p: &'a Program, clamped: &'a HashSet<Site>, (mode, vals): &Input) -> (Run<'a>, Option<String>) {
    let mut run = Run {
        p,
        clamped,
        cells: vec![0; p.vars.len()],
        at: (0..p.vars.len()).collect(),
        arrays: ARRAYS.iter().map(|a| vec![0; a.2 as usize]).collect(),
        steps: 0,
        seen: HashSet::new(),
        bad: HashSet::new(),
    };
    run.at[SHARED] = [SHARED, G, G][*mode];
    run.at[SHARED + 1] = [SHARED + 1, SHARED + 1, G][*mode];
    run.cells[..3].copy_from_slice(&vals[..3]);
    p.params.iter().zip(&vals[3..]).for_each(|(v, x)| run.cells[*v] = *x);
    p.locals.iter().for_each(|(v, x)| run.cells[*v] = *x);
    let mut out = String::new();
    match run.block(&p.body) {
        Err(Exit::Stuck) => return (run, None),
        Err(_) => {}
        Ok(()) => {
            let mut show: Vec<i128> = p.locals.iter().map(|l| run.get(l.0)).collect();
            show.extend([run.get(SHARED), run.get(SHARED + 1)]);
            show.extend([run.arrays[0][0], run.arrays[0][3], run.arrays[0][7], run.arrays[1][4]]);
            out = show.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(" ") + "\n";
        }
    }
    let ga: Vec<String> = run.arrays[2].iter().map(|v| v.to_string()).collect();
    out += &format!("G {} {}\n", run.get(G), ga.join(" "));
    (run, Some(out))
}

// ------------------------------------------------------------ tests

/// The sites that the compiler refuses, or `None` for a program with an
/// unsettled place (E3007) or overlapping arguments (E3001).
fn refused(src: &str, spans: &[(usize, usize)]) -> Option<HashSet<Site>> {
    let a = analyze_here("b.ty", src, &Loader::None, &Options::default());
    let mut out = HashSet::new();
    for d in &a.diags.items {
        let at = (d.span.lo as usize, d.span.hi as usize);
        match (d.code, spans.iter().position(|s| *s == at)) {
            ("E3004" | "E3005", Some(s)) => {
                out.insert(s);
            }
            ("E3001" | "E3007", _) => return None,
            _ => panic!("unexpected {}: {}\n{}", d.code, d.message, src),
        }
    }
    Some(out)
}

#[derive(Default)]
struct Stats {
    programs: usize,
    /// Sites that ran and were in range every time; of these, proven.
    good: usize,
    proven: usize,
    /// Sites that were out of range, all refused.
    bad: usize,
    compared: usize,
}

/// Checks `count` programs from `first` on; every `step`th also as C.
fn check(first: usize, count: usize, compile_every: usize) -> Stats {
    let mut t = Stats::default();
    let none = HashSet::new();
    let (mut src, mut main, mut want) = (prelude(), String::new(), String::new());
    for n in first..first + count {
        let p = gen_program(n);
        let mut r = Rng(n as u64 + 99);
        let (text, spans) = render(&p, n, &none, prelude());
        let text = text + "fn main() { }\n";
        let Some(refused) = refused(&text, &spans) else { continue };
        t.programs += 1;
        let (mut seen, mut bad) = (HashSet::new(), HashSet::new());
        for _ in 0..12 {
            let input = inputs(&p, &mut r);
            let (run, _) = run(&p, &none, &input);
            if let Some(s) = run.bad.iter().find(|s| !refused.contains(s)) {
                let (lo, hi) = spans[*s];
                panic!("`{}` at {} is out of range for {:?}\n{}", &text[lo..hi], lo, input, text);
            }
            seen.extend(run.seen);
            bad.extend(run.bad);
        }
        t.bad += bad.len();
        t.good += seen.difference(&bad).count();
        t.proven += seen.difference(&refused).count();
        if n % compile_every != 0 {
            continue;
        }
        let mut calls = String::new();
        for _ in 0..6 {
            let input = inputs(&p, &mut r);
            let (_, Some(out)) = run(&p, &refused, &input) else { continue };
            let (mode, v) = &input;
            let args = v[3..].iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", ");
            let call = match mode {
                0 => format!("f{n}(mut a, mut b, {args})"),
                1 => format!("f{n}(mut G, mut b, {args})"),
                _ => format!("g{n}(mut G, {args})"),
            };
            calls += &format!("a = {}; b = {}; G = {}; GA = [0; 6]; {}; show();\n", v[1], v[2], v[0], call);
            want += &out;
            t.compared += 1;
        }
        src = render(&p, n, &refused, src).0;
        main += &format!("fn m{n}() {{ let mut a: u32 = 0; let mut b: u32 = 0;\n{} a = b; b = a; }}\n", calls);
    }
    let calls: String = (first..first + count)
        .filter(|n| main.contains(&format!("fn m{}(", n)))
        .fold(String::new(), |s, n| s + &format!("m{}(); ", n));
    src += &main;
    src += "fn show() { println(\"G {} {} {} {} {} {} {}\", G, GA[0], GA[1], GA[2], GA[3], GA[4], GA[5]); }\n";
    src += &format!("fn main() {{ {} }}\n", calls);
    let got = compile_and_run(first, &src);
    if got != want {
        let i = got.lines().zip(want.lines()).take_while(|(a, b)| a == b).count();
        let line = |s: &str| s.lines().nth(i).unwrap_or("nothing").to_string();
        let path = std::env::temp_dir().join(format!("tachyon-bounds-failed-{}.ty", first));
        std::fs::write(&path, &src).unwrap();
        panic!("line {} is\n{}\ninstead of\n{}\nsource in {}", i, line(&got), line(&want), path.display());
    }
    t
}

fn compile_and_run(name: usize, src: &str) -> String {
    let a = analyze_here("b.ty", src, &Loader::None, &Options::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let dir = std::env::temp_dir().join(format!("tachyon-bounds-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let (c, exe) = (dir.join("b.c"), dir.join("b"));
    std::fs::write(&c, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let out = Command::new("cc")
        .args(["-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
        .args(["-std=c11", "-O1", "-DTY_HOST", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
        .arg(&c)
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let (txt, err) = (dir.join("out"), dir.join("err"));
    let file = |p| std::fs::File::create(p).unwrap();
    let mut child = Command::new(&exe).stdout(file(&txt)).stderr(file(&err)).spawn().unwrap();
    let start = std::time::Instant::now();
    let status = loop {
        match child.try_wait().unwrap() {
            Some(s) => break Some(s),
            None if start.elapsed().as_secs() > 30 => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            None => std::thread::sleep(std::time::Duration::from_millis(10)),
        }
    };
    let status = status.expect("the C program does not end, but the interpreter does");
    assert!(status.success(), "{}", std::fs::read_to_string(&err).unwrap());
    let text = std::fs::read_to_string(&txt).unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    text
}

#[test]
fn accepted_indices_are_in_range_whatever_the_program_does() {
    let cases: usize = std::env::var("BOUNDS_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(6000);
    let all: Vec<Stats> = std::thread::scope(|sc| {
        let work = |w: usize| {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(sc, move || check(w * cases / 4, cases / 4, 1 + cases / 600))
                .unwrap()
        };
        let hs: Vec<_> = (0..4).map(work).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let sum = |f: fn(&Stats) -> usize| all.iter().map(f).sum::<usize>();
    let (good, proven, bad) = (sum(|t| t.good), sum(|t| t.proven), sum(|t| t.bad));
    eprintln!(
        "{} programs: {} indices out of range, all refused; {} of {} others proven; {} runs match the C code",
        sum(|t| t.programs),
        bad,
        proven,
        good,
        sum(|t| t.compared)
    );
    assert!(bad > cases / 4 && proven * 3 > good, "the programs do not test much");
}

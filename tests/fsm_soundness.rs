//! Soundness of the fsm transition proof (E4101), tested by execution: random
//! programs are given to the verifier, and every program it accepts is run by
//! a small interpreter from random initial states with random inputs. An
//! accepted program must never perform an undeclared transition, never call a
//! function in a state that its `where` clause excludes, and never return in
//! one other than the clause promises.

use tachyon::driver::{analyze_here, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
}

const STATES: [&str; 4] = ["A", "B", "C", "D"];
/// A -> B | C;  B -> C;  C -> A | D;  D -> A
const SUCC: [&[usize]; 4] = [&[1, 2], &[2], &[0, 3], &[0]];
/// Two machines, and the two of the innermost `d`.
const VARS: [&str; 4] = ["m", "n", "d.m", "d.n"];
const NV: u64 = VARS.len() as u64;

enum C {
    Is(usize, bool, usize),
    /// `step(mut v)`: moves `v` to its first successor, returns the constant.
    Step(usize, bool),
    Input,
    And(Box<C>, Box<C>),
    Or(Box<C>, Box<C>),
    Not(Box<C>),
}

enum S {
    Go(usize, usize),
    If(C, Vec<S>, Vec<S>),
    Match(usize, Vec<Vec<S>>),
    Loop(Vec<S>),
    While(C, Vec<S>),
    Step(usize),
    /// `{ let mut d = D { .. }; body }`: field `i` is a copy of the first
    /// machine, taken just before the block that follows it runs. The flag
    /// writes the fields in reverse.
    Copy([(usize, Vec<S>); 2], bool, Vec<S>),
    /// `{ let mut d = d; body }`
    Same(Vec<S>),
    Call(Call),
    Break,
    Continue,
    /// `return;`, or `return None;` in a function with a result.
    Return(bool),
    /// `maybe()?;`
    Try,
}

/// How a function takes its four machines.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// `mut m: M, mut n: M, mut d: D`
    Refs,
    /// `n` is a copy of a parameter `k: M`
    Value,
    /// `d` is a copy of a parameter `e: D`
    Struct,
}

struct Fun {
    kind: Kind,
    /// Returns an option: `None` if it returns early.
    opt: bool,
    /// Per machine: the states accepted and promised, as bits.
    entry: [u8; 4],
    exit: [Option<u8>; 4],
    body: Vec<S>,
}

impl Fun {
    fn names(&self) -> [&'static str; 4] {
        match self.kind {
            Kind::Refs => VARS,
            Kind::Value => ["m", "k", "d.m", "d.n"],
            Kind::Struct => ["m", "n", "e.m", "e.n"],
        }
    }

    /// Is this machine passed by reference?
    fn by_ref(&self, v: usize) -> bool {
        match self.kind {
            Kind::Refs => true,
            Kind::Value => v != 1,
            Kind::Struct => v < 2,
        }
    }
}

struct Call {
    f: usize,
    kind: Kind,
    /// The caller's machines passed as `mut m` and `mut n`.
    refs: [usize; 2],
    /// Machines copied for `k`, or for the fields of `e`; `None` is `M::new()`.
    vals: [Option<usize>; 2],
    /// Pass the caller's `d` for `e`.
    whole: bool,
    /// Runs after the copies are made and before the call.
    then: Vec<S>,
    question: bool,
}

/// Random choices, and what the function being generated may use.
struct Gen<'a> {
    r: &'a mut Rng,
    funs: &'a [Fun],
    opt: bool,
    /// Calls, `?` and `return` outside loops: not inside another expression.
    top: bool,
}

impl Gen<'_> {
    fn below(&mut self, n: u64) -> u64 {
        self.r.below(n)
    }

    /// A block without control flow, to be run inside an expression.
    fn inline(&mut self, hint: Option<(usize, usize)>) -> Vec<S> {
        let top = std::mem::replace(&mut self.top, false);
        let b = gen_block(self, 0, false, hint);
        self.top = top;
        b
    }

    /// A call, and what it says about a machine afterwards.
    fn call(&mut self, hint: Option<(usize, usize)>) -> (S, Option<(usize, usize)>) {
        let f = self.below(self.funs.len() as u64) as usize;
        let fun = &self.funs[f];
        let kind = fun.kind;
        // pass the machine whose state is known, usually
        let known = hint.filter(|_| self.below(4) > 0).map(|h| h.0);
        // a machine is either copied or passed by reference (E3001)
        let (known, copied) = if self.below(2) == 0 { (known, None) } else { (None, known) };
        let mut refs = match kind {
            Kind::Value => [self.below(2) as usize, 0],
            Kind::Refs => [0, 1],
            Kind::Struct => {
                let a = self.below(NV) as usize;
                [a, (a + 1 + self.below(NV - 1) as usize) % 4]
            }
        };
        if self.below(2) == 0 && kind == Kind::Refs {
            refs.swap(0, 1);
        }
        let wants = |v: usize| fun.entry[v] != 15;
        if let (Some(v), Kind::Struct) = (known, kind) {
            let slot = usize::from(!wants(0) && wants(1));
            if refs[1 - slot] == v {
                refs.swap(0, 1);
            }
            refs[slot] = v;
        } else if let (Some(v @ 0..=1), Kind::Value) = (known, kind) {
            refs[0] = v;
        }
        let mut val = || match (copied, self.r.below(6)) {
            (_, 0) => None,
            (Some(v), 1..=4) => Some(v),
            (_, n) => Some(((n + self.r.below(NV)) % NV) as usize),
        };
        let mut vals = [val(), val()];
        if kind == Kind::Struct && copied.is_some_and(|v| refs.contains(&v)) {
            let free: Vec<usize> = (0..4).filter(|v| Some(*v) != copied).collect();
            let a = self.below(3) as usize;
            refs = [free[a], free[(a + 1) % 3]];
        } else if let (Kind::Value, Some(v @ 0..=1)) = (kind, copied) {
            refs[0] = 1 - v;
        }
        for v in &mut vals {
            let moved = |v: usize| if kind == Kind::Value { v == refs[0] || v >= 2 } else { refs.contains(&v) };
            *v = v.filter(|v| !moved(*v));
        }
        let whole = refs.iter().all(|v| *v < 2) && self.below(2) == 0;
        let mut then = if kind != Kind::Refs && self.below(2) == 0 { self.inline(hint) } else { Vec::new() };
        let question = fun.opt && self.opt && self.below(2) == 0;
        // a promise is worth using, as if it were of one state
        let pick = self.below(4);
        let sure = (0..4).filter(|&v| fun.by_ref(v)).find_map(|v| {
            let bits = fun.exit[v].filter(|b| *b != 15)?;
            let s = (pick..pick + 4).map(|s| s as usize % 4).find(|s| bits & (1 << s) != 0)?;
            Some((if v < 2 { refs[v] } else { v }, s))
        });
        // usually make sure first that the machines are in accepted states
        let from = |v: usize| match kind {
            _ if fun.by_ref(v) => Some(if v < 2 { refs[v] } else { v }),
            Kind::Struct if whole => Some(v),
            Kind::Struct => vals[v - 2],
            _ => vals[0],
        };
        let guard = (0..4)
            .filter(|&v| wants(v))
            .filter_map(|v| {
                let is = |s| C::Is(from(v).unwrap(), true, s);
                from(v)?;
                let states = (0..4).filter(|s| fun.entry[v] & (1 << s) != 0);
                states.map(is).reduce(|a, b| C::Or(Box::new(a), Box::new(b)))
            })
            .reduce(|a, b| C::And(Box::new(a), Box::new(b)));
        // or that a machine gets to one just after it was copied, too late
        let copy = (0..4).filter(|&v| wants(v) && !fun.by_ref(v)).find_map(from);
        let late = copy.filter(|_| self.below(4) == 0).and_then(|w| {
            let v = (0..4).find(|&v| wants(v) && !fun.by_ref(v))?;
            let t = fun.entry[v].trailing_zeros() as usize;
            Some((w, (0..4).find(|s| SUCC[*s].contains(&t) && fun.entry[v] & (1 << s) == 0)?, t))
        });
        if let Some((w, s, t)) = late {
            then = vec![S::Go(w, t)];
            let call = S::Call(Call { f, kind, refs, vals, whole, then, question });
            return (S::If(C::Is(w, true, s), vec![call], Vec::new()), None);
        }
        let call = S::Call(Call { f, kind, refs, vals, whole, then, question });
        match guard {
            Some(c) if self.below(4) > 0 => {
                let mut then = vec![call];
                if let Some((v, s)) = sure {
                    then.push(S::Go(v, SUCC[s][0]));
                }
                (S::If(c, then, Vec::new()), None)
            }
            _ => (call, sure),
        }
    }
}

fn gen_c(r: &mut Gen, d: u32) -> C {
    if d == 0 || r.below(3) == 0 {
        return match r.below(6) {
            0 => C::Step(r.below(NV) as usize, r.below(2) == 0),
            1 => C::Input,
            _ => C::Is(r.below(NV) as usize, r.below(3) > 0, r.below(4) as usize),
        };
    }
    match r.below(5) {
        0 | 1 => C::And(Box::new(gen_c(r, d - 1)), Box::new(gen_c(r, d - 1))),
        2 | 3 => C::Or(Box::new(gen_c(r, d - 1)), Box::new(gen_c(r, d - 1))),
        _ => C::Not(Box::new(gen_c(r, d - 1))),
    }
}

/// `hint`: a (variable, state) the surrounding code suggests, so that a useful
/// share of the generated transitions is legal.
fn gen_block(r: &mut Gen, d: u32, looped: bool, hint: Option<(usize, usize)>) -> Vec<S> {
    let n = 1 + r.below(2);
    let mut hint = hint;
    let mut out = Vec::new();
    for _ in 0..n {
        if r.top && r.below(4) == 0 && !r.funs.is_empty() {
            let (s, sure) = r.call(hint);
            out.push(s);
            hint = sure.or(hint);
            continue;
        }
        if r.top && r.opt && r.below(8) == 0 {
            out.push(S::Try);
            continue;
        }
        let s = match r.below(if d == 0 { 5 } else { 14 }) {
            0..=2 => match hint {
                Some((v, s)) => {
                    let t = SUCC[s][r.below(SUCC[s].len() as u64) as usize];
                    hint = Some((v, t));
                    S::Go(v, t)
                }
                None => S::Step(r.below(NV) as usize),
            },
            3 => S::Step(r.below(NV) as usize),
            4 => match r.below(if looped { 5 } else { 2 }) {
                1 if r.top => S::Return(r.opt),
                2 => S::Break,
                3 => S::Continue,
                _ => S::Step(r.below(NV) as usize),
            },
            5..=7 => {
                let c = gen_c(r, 2);
                let h = first_is(&c).or(hint);
                S::If(c, gen_block(r, d - 1, looped, h), gen_block(r, d - 1, looped, hint))
            }
            8 => {
                let v = r.below(NV) as usize;
                S::Match(v, (0..4).map(|s| gen_block(r, d - 1, looped, Some((v, s)))).collect())
            }
            9 => S::Loop(gen_block(r, d - 1, true, hint)),
            10 | 11 => {
                // mostly copies of the machine whose state is known, which
                // often moves on while the rest of the struct is built
                let mut init = || {
                    let v = match hint {
                        Some((v, _)) if r.below(3) > 0 => v,
                        _ => r.below(NV) as usize,
                    };
                    (v, if r.below(2) == 0 { r.inline(hint) } else { Vec::new() })
                };
                let from = [init(), init()];
                let h = hint.map(|(v, s)| match from.iter().position(|f| f.0 == v) {
                    // the state the copy has, or (wrongly) the state that the
                    // machine it was taken from has moved on to
                    Some(i) => match from[i].1.last() {
                        Some(S::Go(w, t)) if *w == v && r.below(2) == 0 => (2 + i, *t),
                        _ => (2 + i, s),
                    },
                    None => (v, s),
                });
                S::Copy(from, r.below(2) == 0, gen_block(r, d - 1, looped, h))
            }
            12 => S::Same(gen_block(r, d - 1, looped, hint)),
            _ => {
                let c = gen_c(r, 2);
                let h = first_is(&c);
                S::While(c, gen_block(r, d - 1, true, h))
            }
        };
        out.push(s);
    }
    out
}

fn first_is(c: &C) -> Option<(usize, usize)> {
    match c {
        C::Is(v, true, s) => Some((*v, *s)),
        C::And(a, b) | C::Or(a, b) => first_is(a).or_else(|| first_is(b)),
        C::Not(x) => match &**x {
            C::Is(v, false, s) => Some((*v, *s)),
            _ => None,
        },
        _ => None,
    }
}

fn src_c(c: &C) -> String {
    match c {
        C::Is(v, eq, s) => format!("{} {} M::{}", VARS[*v], if *eq { "==" } else { "!=" }, STATES[*s]),
        C::Step(v, b) => format!("step_{}(mut {})", b, VARS[*v]),
        C::Input => "input()".into(),
        C::And(a, b) => format!("({} && {})", src_c(a), src_c(b)),
        C::Or(a, b) => format!("({} || {})", src_c(a), src_c(b)),
        C::Not(x) => format!("!({})", src_c(x)),
    }
}

fn src_block(b: &[S]) -> String {
    let mut o = String::from("{ ");
    for s in b {
        o.push_str(&match s {
            S::Go(v, t) => format!("{} -> {}; ", VARS[*v], STATES[*t]),
            S::If(c, t, e) => format!("if {} {} else {} ", src_c(c), src_block(t), src_block(e)),
            S::Match(v, arms) => {
                let a: Vec<String> =
                    arms.iter().enumerate().map(|(i, b)| format!("{} => {}", STATES[i], src_block(b))).collect();
                format!("match {} {{ {} }} ", VARS[*v], a.join(" "))
            }
            S::Loop(b) => format!("loop(max = 3) {} ", src_block(b)),
            S::While(c, b) => format!("while {} {} ", src_c(c), src_block(b)),
            S::Step(v) => format!("step_true(mut {}); ", VARS[*v]),
            S::Copy(from, reverse, body) => {
                let mut f: Vec<String> = from
                    .iter()
                    .enumerate()
                    .map(|(i, (v, then))| {
                        let (n, block) = (["m", "n"][i], src_block(then));
                        format!("{}: {}, {}x: {} 1 }}", n, VARS[*v], n, &block[..block.len() - 1])
                    })
                    .collect();
                if *reverse {
                    f.reverse();
                }
                format!("{{ let mut d = D {{ {} }}; {} }} ", f.join(", "), src_block(body))
            }
            S::Same(body) => format!("{{ let mut d = d; {} }} ", src_block(body)),
            S::Break => "break; ".into(),
            S::Continue => "continue; ".into(),
            S::Return(opt) => if *opt { "return None; " } else { "return; " }.into(),
            S::Try => "maybe()?; ".into(),
            S::Call(c) => src_call(c),
        });
    }
    o + "}"
}

fn src_call(c: &Call) -> String {
    let val = |i: usize| c.vals[i].map_or("M::new()", |v| VARS[v]);
    let then = src_block(&c.then);
    let then = format!("{} 1 }}", &then[..then.len() - 1]);
    let [m, n] = c.refs.map(|v| VARS[v]);
    let args = match c.kind {
        Kind::Refs => format!("{}, mut {}, mut {}, mut d", then, m, n),
        Kind::Value => format!("{}, {}, mut {}, mut d", val(0), then, m),
        Kind::Struct if c.whole => format!("d, {}, mut {}, mut {}", then, m, n),
        Kind::Struct => {
            format!("D {{ m: {}, mx: 0, n: {}, nx: 0 }}, {}, mut {}, mut {}", val(0), val(1), then, m, n)
        }
    };
    format!("g{}({}){}; ", c.f, args, if c.question { "?" } else { "" })
}

fn src_fun(i: usize, f: &Fun) -> String {
    let set = |bits: u8| (0..4).filter(|s| bits & (1 << s) != 0).map(|s| STATES[s]).collect::<Vec<_>>().join(" | ");
    let mut clauses = Vec::new();
    for (v, name) in f.names().iter().enumerate() {
        let entry = if f.entry[v] == 15 { "_".into() } else { set(f.entry[v]) };
        match f.exit[v] {
            Some(e) => clauses.push(format!("{} in {} -> {}", name, entry, set(e))),
            None if f.entry[v] != 15 => clauses.push(format!("{} in {}", name, entry)),
            None => {}
        }
    }
    let (params, first) = match f.kind {
        Kind::Refs => ("x: i32, mut m: M, mut n: M, mut d: D", ""),
        Kind::Value => ("k: M, x: i32, mut m: M, mut d: D", "let mut n = k; "),
        Kind::Struct => ("e: D, x: i32, mut m: M, mut n: M", "let mut d = e; "),
    };
    let clauses = if clauses.is_empty() { String::new() } else { format!(" where {}", clauses.join(", ")) };
    let (ret, last) = if f.opt { (" -> Option<bool>", "return Some(true); ") } else { ("", "") };
    let body = src_block(&f.body);
    format!("fn g{}({}){}{} {{ {}{}{}}}\n", i, params, ret, clauses, first, &body[2..body.len() - 1], last)
}

#[derive(PartialEq)]
enum Flow {
    Next,
    Break,
    Continue,
    Return,
}

struct Run<'r> {
    st: [usize; 4],
    rng: &'r mut Rng,
    fuel: u32,
    illegal: Option<String>,
    funs: &'r [Fun],
}

impl Run<'_> {
    fn step(&mut self, v: usize) {
        self.st[v] = SUCC[self.st[v]][0];
    }

    fn cond(&mut self, c: &C) -> bool {
        match c {
            C::Is(v, eq, s) => (self.st[*v] == *s) == *eq,
            C::Step(v, b) => {
                self.step(*v);
                *b
            }
            C::Input => self.rng.below(2) == 0,
            C::And(a, b) => self.cond(a) && self.cond(b),
            C::Or(a, b) => self.cond(a) || self.cond(b),
            C::Not(x) => !self.cond(x),
        }
    }

    /// Runs `b` with a new `d`.
    fn inner(&mut self, d: [usize; 2], b: &[S]) -> Flow {
        let outer = [self.st[2], self.st[3]];
        [self.st[2], self.st[3]] = d;
        let f = self.block(b);
        [self.st[2], self.st[3]] = outer;
        f
    }

    /// Runs a function on its own machines; false if it returned early.
    fn enter(&mut self, i: usize, f: &Fun, st: [usize; 4]) -> ([usize; 4], bool) {
        let caller = std::mem::replace(&mut self.st, st);
        for v in 0..4 {
            if f.entry[v] & (1 << st[v]) == 0 {
                self.illegal = Some(format!("a call of g{} with {} in {}", i, f.names()[v], STATES[st[v]]));
            }
        }
        let flow = self.block(&f.body);
        let st = std::mem::replace(&mut self.st, caller);
        for v in 0..4 {
            // out of fuel: the function did not really return
            if self.fuel > 0 && self.illegal.is_none() && f.exit[v].is_some_and(|e| e & (1 << st[v]) == 0) {
                self.illegal = Some(format!("a return from g{} with {} in {}", i, f.names()[v], STATES[st[v]]));
            }
        }
        (st, flow == Flow::Next)
    }

    fn call(&mut self, c: &Call) -> Flow {
        let copy = |st: &[usize; 4], i: usize| c.vals[i].map_or(0, |v| st[v]);
        let vals = if c.whole { [self.st[2], self.st[3]] } else { [copy(&self.st, 0), copy(&self.st, 1)] };
        let k = copy(&self.st, 0);
        let f = self.block(&c.then);
        if f != Flow::Next {
            return f;
        }
        let [m, n] = c.refs;
        let s = self.st;
        let st = match c.kind {
            Kind::Refs => [s[m], s[n], s[2], s[3]],
            Kind::Value => [s[m], k, s[2], s[3]],
            Kind::Struct => [s[m], s[n], vals[0], vals[1]],
        };
        let funs = self.funs;
        let (end, some) = self.enter(c.f, &funs[c.f], st);
        for (v, state) in end.into_iter().enumerate() {
            if funs[c.f].by_ref(v) {
                self.st[if v < 2 { c.refs[v] } else { v }] = state;
            }
        }
        if c.question && !some {
            Flow::Return
        } else {
            Flow::Next
        }
    }

    fn block(&mut self, b: &[S]) -> Flow {
        for s in b {
            if self.fuel == 0 || self.illegal.is_some() {
                return Flow::Return;
            }
            self.fuel -= 1;
            let f = match s {
                S::Go(v, t) => {
                    if !SUCC[self.st[*v]].contains(t) {
                        self.illegal = Some(format!("{}: {} -> {}", VARS[*v], STATES[self.st[*v]], STATES[*t]));
                    }
                    self.st[*v] = *t;
                    Flow::Next
                }
                S::If(c, t, e) => {
                    let b = if self.cond(c) { t } else { e };
                    self.block(b)
                }
                S::Match(v, arms) => self.block(&arms[self.st[*v]]),
                S::Loop(b) => {
                    let mut f = Flow::Next;
                    for _ in 0..3 {
                        match self.block(b) {
                            Flow::Break => break,
                            Flow::Return => {
                                f = Flow::Return;
                                break;
                            }
                            _ => {}
                        }
                    }
                    f
                }
                S::While(c, b) => {
                    let mut f = Flow::Next;
                    while self.fuel > 0 && self.cond(c) {
                        self.fuel -= 1;
                        match self.block(b) {
                            Flow::Break => break,
                            Flow::Return => {
                                f = Flow::Return;
                                break;
                            }
                            _ => {}
                        }
                    }
                    f
                }
                S::Step(v) => {
                    self.step(*v);
                    Flow::Next
                }
                S::Copy(from, reverse, body) => {
                    let mut new = [0; 2];
                    let order = if *reverse { [1, 0] } else { [0, 1] };
                    let mut f = Flow::Next;
                    for i in order {
                        new[i] = self.st[from[i].0];
                        f = self.block(&from[i].1);
                        if f != Flow::Next {
                            break;
                        }
                    }
                    if f == Flow::Next {
                        self.inner(new, body)
                    } else {
                        f
                    }
                }
                S::Same(body) => self.inner([self.st[2], self.st[3]], body),
                S::Break => Flow::Break,
                S::Continue => Flow::Continue,
                S::Return(_) => Flow::Return,
                S::Try if self.rng.below(2) == 0 => Flow::Return,
                S::Try => Flow::Next,
                S::Call(c) => self.call(c),
            };
            if f != Flow::Next {
                return f;
            }
        }
        Flow::Next
    }
}

const PRELUDE: &str = "
fsm M initial(A) { state A -> B | C; state B -> C; state C -> A | D; state D -> A; }
struct D { m: M, mx: i32, n: M, nx: i32 }
extern \"C\" fn input() -> bool;
fn step_true(mut m: M) -> bool { match m { A => m -> B, B => m -> C, C => m -> A, D => m -> A } return true; }
fn step_false(mut m: M) -> bool { step_true(mut m); return false; }
fn maybe() -> Option<bool> { if input() { return Some(true); } return None; }
";

/// Runs `f` from a random state that it accepts: how it ends, if it does.
fn run(r: &mut Rng, funs: &[Fun], f: &Fun) -> Result<Option<[usize; 4]>, String> {
    let st = std::array::from_fn(|v| loop {
        let s = r.below(4) as usize;
        if f.entry[v] & (1 << s) != 0 {
            break s;
        }
    });
    let mut run = Run { st, rng: r, fuel: 60, illegal: None, funs };
    let (end, _) = run.enter(funs.len(), f, st);
    match run.illegal {
        Some(t) => Err(t),
        None => Ok((run.fuel > 0).then_some(end)),
    }
}

/// A function that may call `funs`, often with a `where` clause.
fn gen_fun(r: &mut Rng, funs: &[Fun]) -> Fun {
    let kind = [Kind::Refs, Kind::Refs, Kind::Value, Kind::Struct][r.below(4) as usize];
    let opt = r.below(2) == 0;
    let (mut entry, mut hint) = ([15; 4], None);
    for _ in 0..r.below(3) {
        let v = r.below(NV) as usize;
        let s = r.below(4) as usize;
        entry[v] = 1 << s | if r.below(3) == 0 { 1 << r.below(4) } else { 0 };
        hint = Some((v, s));
    }
    let body = gen_block(&mut Gen { r, funs, opt, top: true }, 3, false, hint);
    let mut f = Fun { kind, opt, entry, exit: [None; 4], body };
    // Promise what is seen to happen, and now and then something else. A
    // function that breaks a rule is kept as it is, for the verifier to refuse.
    let mut seen = [0u8; 4];
    for _ in 0..60 {
        if let Ok(Some(end)) = run(r, funs, &f) {
            (0..4).for_each(|v| seen[v] |= 1 << end[v]);
        }
    }
    for (v, seen) in seen.into_iter().enumerate() {
        if f.by_ref(v) && r.below(3) == 0 {
            let other = if r.below(6) == 0 { 1 << r.below(4) } else { 0 };
            f.exit[v] = Some(if seen ^ other == 0 { 1 } else { seen ^ other });
        }
    }
    f
}

#[test]
fn accepted_programs_never_make_illegal_transitions() {
    let cases: usize = std::env::var("FSM_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(6000);
    let mut r = Rng(0xf5a1_0001);
    let (mut accepted, mut transitions, mut calls, mut promises) = (0, 0, 0, 0);
    let mut refused = std::collections::BTreeMap::new();
    let (mut funs, mut src): (Vec<Fun>, String) = (Vec::new(), PRELUDE.into());
    for case in 0..cases {
        // a program grows by the functions that the verifier accepts
        if case % 8 == 0 {
            funs.clear();
            src = PRELUDE.into();
        }
        let f = gen_fun(&mut r, &funs);
        let text = src_fun(funs.len(), &f);
        let new = format!("{}{}", src, text);
        let a = analyze_here("fsm.ty", &new, &Loader::None, &Options::default());
        for d in &a.diags.items {
            if !["E3001", "E4101", "E4107", "E4108"].contains(&d.code) {
                panic!("unexpected {}: {}\n{}", d.code, d.message, new);
            }
            *refused.entry(d.code).or_insert(0) += 1;
        }
        if !a.ok() {
            continue;
        }
        accepted += 1;
        let body = src_block(&f.body);
        transitions += usize::from(body.contains("->"));
        let constrained = |c: &Fun| c.entry != [15; 4];
        calls +=
            usize::from(funs.iter().enumerate().any(|(i, c)| constrained(c) && body.contains(&format!("g{}(", i))));
        promises += usize::from(f.exit.iter().flatten().any(|e| *e != 15));
        for _ in 0..100 {
            if let Err(t) = run(&mut r, &funs, &f) {
                panic!("verifier accepted a program that performs {}\n{}", t, new);
            }
        }
        funs.push(f);
        src = new;
    }
    eprintln!(
        "{} accepted: {} with transitions, {} with constrained calls, {} with promises; refused {:?}",
        accepted, transitions, calls, promises, refused
    );
    // the test is vacuous unless enough interesting programs are accepted
    assert!(transitions * 20 > cases, "only {} of {} programs had transitions", transitions, cases);
    assert!(calls * 50 > cases, "only {} of {} programs had constrained calls", calls, cases);
    assert!(promises * 20 > cases, "only {} of {} programs had promises", promises, cases);
}

/// Each level of nesting used to double the time.
#[test]
fn nested_loops_are_checked_in_linear_time() {
    let nest = |d: usize| {
        format!(
            "fsm M initial(A) {{ state A -> B; state B -> A; }}
             fn f(c: bool, xs: Array<i32, 8>) -> i32 {{ let mut m = M::new(); let mut s = 0; let mut i = 0;
             {} if m == M::A {{ m -> B; }} else {{ m -> A; }} s = s + xs[i]; if i < 7 {{ i = i + 1; }} {} return s; }}",
            "while c { ".repeat(d),
            "}".repeat(d)
        )
    };
    let start = std::time::Instant::now();
    let a = tachyon::driver::analyze("t.ty", &nest(100), &Default::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    assert!(start.elapsed().as_secs() < 20);
}

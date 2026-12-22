//! Soundness of the fsm transition proof (E4101), tested by execution: random
//! programs are given to the verifier, and every program it accepts is run by
//! a small interpreter from every initial state with random inputs. An
//! accepted program must never perform an undeclared transition.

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
    Break,
    Continue,
    Return,
}

fn gen_c(r: &mut Rng, d: u32) -> C {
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
fn gen_block(r: &mut Rng, d: u32, looped: bool, hint: Option<(usize, usize)>) -> Vec<S> {
    let n = 1 + r.below(2);
    let mut hint = hint;
    let mut out = Vec::new();
    for _ in 0..n {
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
            4 => match r.below(if looped { 5 } else { 1 }) {
                1 => S::Break,
                2 => S::Continue,
                3 => S::Return,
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
                    (v, if r.below(2) == 0 { gen_block(r, 0, false, hint) } else { Vec::new() })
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
            S::Return => "return; ".into(),
        });
    }
    o + "}"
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
                S::Return => Flow::Return,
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
";

#[test]
fn accepted_programs_never_make_illegal_transitions() {
    let cases: usize = std::env::var("FSM_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(6000);
    let mut r = Rng(0xf5a1_0001);
    let (mut accepted, mut transitions) = (0, 0);
    for _ in 0..cases {
        let b = gen_block(&mut r, 3, false, None);
        let body = src_block(&b);
        let src = format!("{}fn f(mut m: M, mut n: M, mut d: D) {}\n", PRELUDE, body);
        let a = analyze_here("fsm.ty", &src, &Loader::None, &Options::default());
        if let Some(d) = a.diags.items.iter().find(|d| d.code != "E4101") {
            panic!("unexpected {}: {}\n{}", d.code, d.message, src);
        }
        if !a.ok() {
            continue;
        }
        accepted += 1;
        transitions += usize::from(body.contains("->"));
        for _ in 0..100 {
            let st = std::array::from_fn(|_| r.below(4) as usize);
            let mut run = Run { st, rng: &mut r, fuel: 60, illegal: None };
            run.block(&b);
            if let Some(t) = run.illegal {
                panic!("verifier accepted a program that performs {}\n{}", t, body);
            }
        }
    }
    // the test is vacuous unless enough interesting programs are accepted
    assert!(
        transitions * 20 > cases,
        "only {} of {} ({} accepted) programs had transitions",
        transitions,
        cases,
        accepted
    );
    eprintln!("{} accepted, {} with transitions", accepted, transitions);
}

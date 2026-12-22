//! Random programs with traits against copies without them.
//!
//! Each program has traits with a unit as parameter, default bodies and own
//! parameters, types that implement them, and generic functions with such
//! bounds. The generator knows which function each call means. The copy calls
//! that function by a name of its own: it has no traits, no generic functions
//! and no methods. Both must be accepted and print the same.
//!
//! Then an error is planted, such as a call for a type without the trait, or a
//! value with another unit. It must be refused. Where the change may be
//! harmless, such as a bound left out, the program may be accepted if every
//! instance of it is. A function of an `impl` with a signature that differs
//! from the one in the trait must always be refused.
//!
//! `TRAITS_CASES=N` sets the number of programs.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze_here, Analysis, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())].clone()
    }
}

/// Exponents of the parameter `U`, of `m` and of `s`.
type Unit = [i32; 3];
const U: Unit = [1, 0, 0];
const M: Unit = [0, 1, 0];

fn subst(a: Unit, u: Unit) -> Unit {
    [a[0] * u[0], a[0] * u[1] + a[1], a[0] * u[2] + a[2]]
}
/// The `U` for which `want` becomes `have`.
fn solve(want: Unit, have: Unit) -> Option<Unit> {
    let d: Unit = std::array::from_fn(|i| have[i] - if i == 0 { 0 } else { want[i] });
    (want[0] != 0 && d.iter().all(|e| e % want[0] == 0)).then(|| d.map(|e| e / want[0]))
}
fn unit(u: Unit) -> String {
    let part = |n: &str, e: i32| if e == 1 { n.to_string() } else { format!("{}^{}", n, e) };
    let ps: Vec<String> = ["U", "m", "s"].iter().zip(u).filter(|(_, e)| *e != 0).map(|(n, e)| part(n, e)).collect();
    if ps.is_empty() {
        "1".into()
    } else {
        ps.join("*")
    }
}

/// The type of an object.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Obj {
    /// A type parameter; `0` is `Self` in a trait and the field's type in `G`.
    Param(usize),
    Struct(usize),
    Enum,
    /// The generic struct `G<P0: A<[U]>, [U]> { s: P0, k: f32[U], a: i32 }`.
    G(Box<Obj>, Unit),
}
use Obj::Param;
const PARAMS: [&str; 4] = ["P0", "P1", "P2", "V"];
const OWN: usize = 3;

#[derive(Clone, PartialEq, Debug)]
enum Ty {
    Int,
    Num(Unit),
    /// `Self` in a trait; the type itself elsewhere.
    Obj(Obj),
}

/// What the parameters stand for.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Env {
    u: Unit,
    objs: Vec<(usize, Obj)>,
}

impl Env {
    fn obj(&self, o: &Obj) -> Obj {
        match o {
            Param(i) => self.objs.iter().find(|(n, _)| n == i).map_or(o.clone(), |(_, o)| o.clone()),
            Obj::G(o, u) => Obj::G(Box::new(self.obj(o)), subst(*u, self.u)),
            _ => o.clone(),
        }
    }
    fn ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Int => Ty::Int,
            Ty::Num(u) => Ty::Num(subst(*u, self.u)),
            Ty::Obj(o) => Ty::Obj(self.obj(o)),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Me {
    No,
    Read,
    Write,
}

#[derive(Clone, Debug)]
struct Sig {
    me: Me,
    /// `own`: a first argument of the function's own type parameter `V: C`.
    own: bool,
    args: Vec<(bool, Ty)>,
    ret: Ty,
}

#[derive(Clone, Debug)]
enum Callee {
    /// Function `f` of trait `tr`, of this type, and its own argument.
    Trait(usize, usize, Obj, Option<Obj>),
    Free(usize, Env),
}

#[derive(Clone, Debug)]
enum Form {
    /// `x.f(..)`, `Type::f(..)`, `Trait::f(x, ..)`
    Method,
    Type,
    Trait,
}

#[derive(Clone, Debug)]
enum Tok {
    S(String),
    Ty(Ty),
    /// The arguments have `mut` where it belongs; the first is the receiver.
    Call(Callee, Form, Vec<Vec<Tok>>),
    /// `G { .. }`, a struct or enum value, up to the fields.
    New(Obj),
}
type Toks = Vec<Tok>;
fn s(x: impl Into<String>) -> Tok {
    Tok::S(x.into())
}

struct Free {
    /// Bounds of `P0`, `P1`, ..: a trait and the unit for it.
    bounds: Vec<Vec<(usize, Unit)>>,
    args: Vec<(bool, Ty)>,
    ret: Ty,
    body: Toks,
    cost: usize,
    /// A bound that is missing in the declaration.
    drop: Option<(usize, usize)>,
    /// A method of `G`, whose `P0` and `U` it uses; the first argument is `self`.
    method: bool,
}

#[derive(Default)]
struct Impl {
    unit: Unit,
    /// `None` where the default body serves.
    bodies: Vec<Option<Toks>>,
}

struct TraitFn {
    name: usize,
    sig: Sig,
    default: Option<Toks>,
    cost: usize,
}

const TRAITS: [&str; 3] = ["A", "B", "C"];
/// The trait whose bound the own parameters and nothing else have.
const C: usize = 2;
/// The types: two structs, an enum and `G`.
const TYPES: [&str; 4] = ["S0", "S1", "E", "G"];
fn type_index(o: &Obj) -> Option<usize> {
    match o {
        Param(_) => None,
        Obj::Struct(i) => Some(*i),
        Obj::Enum => Some(2),
        Obj::G(..) => Some(3),
    }
}

struct World {
    traits: Vec<Vec<TraitFn>>,
    impls: HashMap<(usize, usize), Impl>,
    /// Names of functions that a type has outside traits.
    inherent: [Vec<usize>; 4],
    /// Names of the functions of each trait, also of those to come.
    names: [Vec<usize>; 3],
    free: Vec<Free>,
}

impl World {
    /// The function that a call means, as the name of a copy.
    fn copy_name(&self, c: &Callee) -> (String, Env) {
        match c {
            Callee::Trait(tr, f, o, own) => {
                let i = &self.impls[&(*tr, type_index(o).unwrap())];
                let inner = match o {
                    Obj::G(s, u) => Env { u: *u, objs: vec![(0, (**s).clone())] },
                    _ => Env { u: [0; 3], objs: vec![] },
                };
                let mut env = match &i.bodies[*f] {
                    Some(_) => inner,
                    None => Env { u: subst(i.unit, inner.u), objs: vec![(0, o.clone())] },
                };
                env.objs.extend(own.iter().map(|o| (OWN, o.clone())));
                let own = own.as_ref().map_or(String::new(), mangle);
                (format!("t_{}_f{}_{}_{}", TRAITS[*tr], self.traits[*tr][*f].name, mangle(o), own), env)
            }
            Callee::Free(i, env) => {
                let objs: Vec<String> = env.objs.iter().map(|(_, o)| mangle(o)).collect();
                (format!("g{}_{}_{}", i, mangle_unit(env.u), objs.join("_")), env.clone())
            }
        }
    }
}

fn mangle_unit(u: Unit) -> String {
    format!("{}{}", u[1], u[2]).replace('-', "n")
}
fn mangle(o: &Obj) -> String {
    match o {
        Param(i) => panic!("{} is open", PARAMS[*i]),
        Obj::Struct(i) => format!("S{}", i),
        Obj::Enum => "E".into(),
        Obj::G(o, u) => format!("G{}{}", mangle_unit(*u), mangle(o)),
    }
}

/// Where the text stands: names of parameters, or the types in the copy.
#[derive(Clone, Copy)]
enum At<'a> {
    Free,
    Trait,
    Impl,
    Copy(&'a Env),
}

struct Printer<'a> {
    w: &'a World,
    todo: Vec<(Callee, String, Env)>,
    seen: HashMap<String, ()>,
    structs: String,
}

impl Printer<'_> {
    fn obj(&mut self, o: &Obj, at: At) -> String {
        match (o, at) {
            (_, At::Copy(env)) => {
                let o = env.obj(o);
                let name = mangle(&o);
                if let Obj::G(inner, u) = &o {
                    if self.seen.insert(name.clone(), ()).is_none() {
                        let inner = self.obj(inner, at);
                        let _ =
                            writeln!(self.structs, "struct {} {{ s: {}, k: f32[{}], a: i32 }}", name, inner, unit(*u));
                    }
                }
                name
            }
            (Param(0), At::Trait) => "Self".into(),
            (Param(i), _) => PARAMS[*i].into(),
            (Obj::G(o, u), _) => format!("G<{}, [{}]>", self.obj(o, at), unit(*u)),
            _ => TYPES[type_index(o).unwrap()].into(),
        }
    }
    fn ty(&mut self, t: &Ty, at: At) -> String {
        match (t, at) {
            (Ty::Int, _) => "i32".into(),
            (Ty::Num(u), At::Copy(env)) => format!("f32[{}]", unit(subst(*u, env.u))),
            (Ty::Num(u), _) => format!("f32[{}]", unit(*u)),
            (Ty::Obj(o), _) => self.obj(o, at),
        }
    }
    fn text(&mut self, toks: &[Tok], at: At) -> String {
        let mut out = String::new();
        for t in toks {
            match t {
                Tok::S(x) => match at {
                    At::Copy(env) if x.starts_with("1.5[") => {
                        let u: Vec<i32> = x[4..].split(',').map(|e| e.parse().unwrap()).collect();
                        let _ = write!(out, "1.5[{}]", unit(subst([u[0], u[1], u[2]], env.u)));
                    }
                    At::Copy(_) => out.push_str(&x.replace("self", "me")),
                    _ if x.starts_with("1.5[") => {
                        let u: Vec<i32> = x[4..].split(',').map(|e| e.parse().unwrap()).collect();
                        let _ = write!(out, "1.5[{}]", unit([u[0], u[1], u[2]]));
                    }
                    _ => out.push_str(x),
                },
                Tok::Ty(t) => out.push_str(&self.ty(t, at)),
                Tok::New(o) => match (o, at) {
                    (Obj::Enum, _) => out.push_str("E::X"),
                    (Obj::G(..), At::Free | At::Trait | At::Impl) => out.push('G'),
                    _ => out.push_str(&self.obj(o, at)),
                },
                Tok::Call(c, form, args) => {
                    let texts: Vec<String> = args.iter().map(|a| self.text(a, at)).collect();
                    let At::Copy(env) = at else {
                        let name = match c {
                            Callee::Trait(tr, f, ..) => format!("f{}", self.w.traits[*tr][*f].name),
                            Callee::Free(i, _) => format!("g{}", i),
                        };
                        out.push_str(&match (c, form) {
                            (Callee::Trait(..), Form::Method) => {
                                let me = texts[0].trim_start_matches("mut ");
                                format!("{}.{}({})", me, name, texts[1..].join(", "))
                            }
                            (Callee::Trait(_, _, o, _), Form::Type) => {
                                let o = self.obj(o, at).replacen("G<", "G::<", 1);
                                format!("{}::{}({})", o, name, texts.join(", "))
                            }
                            (Callee::Trait(tr, ..), Form::Trait) => {
                                format!("{}::{}({})", TRAITS[*tr], name, texts.join(", "))
                            }
                            (Callee::Free(i, env), form) if self.w.free[*i].method => match form {
                                Form::Method => {
                                    let me = texts[0].trim_start_matches("mut ");
                                    format!("{}.{}({})", me, name, texts[1..].join(", "))
                                }
                                Form::Type => {
                                    let o = self.obj(&Obj::G(Box::new(env.objs[0].1.clone()), env.u), at);
                                    format!("{}::{}({})", o.replacen("G<", "G::<", 1), name, texts.join(", "))
                                }
                                Form::Trait => format!("G::{}({})", name, texts.join(", ")),
                            },
                            (Callee::Free(..), _) => format!("{}({})", name, texts.join(", ")),
                        });
                        continue;
                    };
                    let c = match c {
                        Callee::Trait(tr, f, o, own) => {
                            Callee::Trait(*tr, *f, env.obj(o), own.as_ref().map(|o| env.obj(o)))
                        }
                        Callee::Free(i, e) => {
                            let objs = e.objs.iter().map(|(n, o)| (*n, env.obj(o))).collect();
                            Callee::Free(*i, Env { u: subst(e.u, env.u), objs })
                        }
                    };
                    let (name, inner) = self.w.copy_name(&c);
                    if self.seen.insert(name.clone(), ()).is_none() {
                        self.todo.push((c, name.clone(), inner));
                    }
                    let _ = write!(out, "{}({})", name, texts.join(", "));
                }
            }
        }
        out
    }
    fn signature(&mut self, sig: &Sig, at: At, own: &str) -> String {
        let mut ps: Vec<String> = match sig.me {
            Me::No => vec![],
            Me::Read => vec!["self".into()],
            Me::Write => vec!["mut self".into()],
        };
        ps.extend(sig.own.then(|| "v: V".to_string()));
        for (i, (m, t)) in sig.args.iter().enumerate() {
            let t = self.ty(t, at);
            ps.push(format!("{}p{}: {}", if *m { "mut " } else { "" }, i, t));
        }
        let ret = self.ty(&sig.ret, at);
        format!("{}({}) -> {}", if sig.own { own } else { "" }, ps.join(", "), ret)
    }
    /// The next function of the copy.
    fn copy(&mut self, c: &Callee, name: &str, env: &Env) -> String {
        let at = At::Copy(env);
        let w = self.w;
        let mut texts = Vec::new();
        let (args, ret, body, env) = match c {
            Callee::Free(i, _) => (&w.free[*i].args, &w.free[*i].ret, &w.free[*i].body, env.clone()),
            Callee::Trait(tr, f, o, own) => {
                let (d, i) = (&w.traits[*tr][*f], &w.impls[&(*tr, type_index(o).unwrap())]);
                let u = match o {
                    Obj::G(_, u) => subst(i.unit, *u),
                    _ => i.unit,
                };
                match d.sig.me {
                    Me::No => {}
                    Me::Read => texts.push(format!("me: {}", self.obj(o, at))),
                    Me::Write => texts.push(format!("mut me: {}", self.obj(o, at))),
                }
                texts.extend(own.as_ref().map(|o| format!("v: {}", self.obj(o, at))));
                let body = i.bodies[*f].as_ref().or(d.default.as_ref()).unwrap();
                // the signature is that of the trait
                (&d.sig.args, &d.sig.ret, body, Env { u, objs: vec![(0, o.clone())] })
            }
        };
        for (i, (m, t)) in args.iter().enumerate() {
            let name = match c {
                Callee::Free(f, _) if i == 0 && w.free[*f].method => "me".to_string(),
                _ => format!("p{}", i),
            };
            texts.push(format!("{}{}: {}", if *m { "mut " } else { "" }, name, self.ty(t, At::Copy(&env))));
        }
        let ret = self.ty(ret, At::Copy(&env));
        let body = self.text(body, at);
        format!("fn {}({}) -> {} {{\n{}}}\n", name, texts.join(", "), ret, body)
    }
}

#[derive(Clone, Debug)]
struct Var {
    text: String,
    ty: Ty,
    mutable: bool,
    /// Variables with the same root overlap.
    root: String,
}

struct Gen<'a> {
    r: &'a mut Rng,
    w: World,
    vars: Vec<Var>,
    /// Bounds of the type parameters in scope.
    bounds: Vec<(usize, Vec<(usize, Unit)>)>,
    /// Trait functions before this one may be called.
    rank: usize,
    free_unit: bool,
    next: usize,
    cost: usize,
    /// The error to plant, and how many places for it to pass by first.
    bug: Option<(Bug, usize)>,
    planted: bool,
    /// The program must be refused.
    sure: bool,
}

const RANKS: usize = 12;

#[derive(Clone, Copy, PartialEq)]
enum Bug {
    /// A value of another type, or with another unit.
    Int,
    Unit,
    /// A call of a trait's function for a type without the trait.
    Missing,
    /// An own argument, or an argument of a generic function, without the trait.
    Own,
    Bound,
    /// The trait, but with another unit; two units for one parameter.
    Argument,
    Conflict,
    /// A function that another one hides.
    Name,
    /// A bound left out of a declaration.
    Drop,
}
const BUGS: [Bug; 9] =
    [Bug::Int, Bug::Unit, Bug::Missing, Bug::Own, Bug::Bound, Bug::Argument, Bug::Conflict, Bug::Name, Bug::Drop];

impl Gen<'_> {
    fn bug(&mut self, kind: Bug) -> bool {
        let Some((k, n)) = &mut self.bug else { return false };
        if *k != kind {
            return false;
        }
        if *n > 0 {
            *n -= 1;
            return false;
        }
        self.bug = None;
        self.planted = true;
        self.sure = true;
        true
    }
    /// The same for what may turn out to be right.
    fn change(&mut self, kind: Bug) -> bool {
        let before = self.sure;
        let yes = self.bug(kind);
        self.sure = before;
        yes
    }
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("x{}", self.next)
    }
    /// The unit with which `o` has the trait, if it has.
    fn has(&self, o: &Obj, tr: usize) -> Option<Unit> {
        match o {
            Param(i) => {
                let bs = &self.bounds.iter().find(|(n, _)| n == i)?.1;
                bs.iter().find(|(t, _)| *t == tr).map(|(_, u)| *u)
            }
            _ => {
                let u = self.w.impls.get(&(tr, type_index(o)?))?.unit;
                Some(if let Obj::G(_, a) = o { subst(u, *a) } else { u })
            }
        }
    }
    fn unit(&mut self) -> Unit {
        let u = if self.free_unit && self.r.chance(70) { 1 } else { 0 };
        [u, self.r.below(3) as i32 - 1, if self.r.chance(30) { 1 } else { 0 }]
    }
    /// A value of the type, from variables without the roots in `not`.
    fn value(&mut self, t: &Ty, not: &[String]) -> Toks {
        let t = match t {
            Ty::Int if self.bug(Bug::Int) => &Ty::Num([0; 3]),
            Ty::Num(u) if self.bug(Bug::Unit) => &Ty::Num([u[0], u[1] + 1, u[2]]),
            t => t,
        };
        let vs: Vec<String> =
            self.vars.iter().filter(|v| v.ty == *t && !not.contains(&v.root)).map(|v| v.text.clone()).collect();
        let only = matches!(t, Ty::Obj(o) if !self.can_build(o, not));
        if !vs.is_empty() && (only || self.r.chance(75)) {
            return vec![s(self.r.pick(&vs))];
        }
        match t {
            Ty::Int => vec![s(self.r.below(100).to_string())],
            Ty::Num(u) => vec![s(format!("1.5[{},{},{}", u[0], u[1], u[2]))],
            Ty::Obj(o) => self.object(o, not),
        }
    }
    fn object(&mut self, o: &Obj, not: &[String]) -> Toks {
        let mut out = vec![Tok::New(o.clone())];
        let a = self.r.below(50);
        match o {
            Param(_) => panic!("no value of a parameter's type"),
            Obj::Enum => {}
            Obj::Struct(_) => out.push(s(format!(" {{ a: {}, b: {}.5[m] }}", a, self.r.below(9)))),
            Obj::G(i, u) => {
                out.push(s(" { s: "));
                out.extend(self.value(&Ty::Obj((**i).clone()), not));
                out.push(s(", k: "));
                out.extend(self.value(&Ty::Num(*u), not));
                out.push(s(format!(", a: {} }}", a)));
            }
        }
        out
    }
    /// Whether `value` can make one.
    fn can_make(&self, o: &Obj, not: &[String]) -> bool {
        self.can_build(o, not) || self.vars.iter().any(|v| v.ty == Ty::Obj(o.clone()) && !not.contains(&v.root))
    }
    fn can_build(&self, o: &Obj, not: &[String]) -> bool {
        match o {
            Param(_) => false,
            Obj::G(i, _) => self.can_make(i, not),
            _ => true,
        }
    }
    /// Some type of an object that can be made here.
    fn some_object(&mut self, not: &[String]) -> Obj {
        let mut all = vec![Obj::Struct(0), Obj::Struct(1), Obj::Enum];
        for v in &self.vars {
            if let Ty::Obj(o) = &v.ty {
                if !not.contains(&v.root) {
                    all.extend([o.clone(), o.clone()]);
                }
            }
        }
        let o = self.r.pick(&all);
        match self.has(&o, 0) {
            Some(u) if self.r.chance(25) && depth(&o) < 2 => Obj::G(Box::new(o), u),
            _ => o,
        }
    }

    /// An argument next to `others`. `roots` are those of `mut` arguments and the receiver.
    fn arg(&mut self, m: bool, t: &Ty, roots: &mut Vec<String>, others: &[Toks]) -> Option<Toks> {
        if m {
            let mut not = roots.clone();
            for t in others.iter().flatten() {
                if let Tok::S(x) = t {
                    not.extend(x.split('.').next().map(str::to_string));
                }
            }
            let vs: Vec<Var> =
                self.vars.iter().filter(|v| v.mutable && v.ty == *t && !not.contains(&v.root)).cloned().collect();
            if vs.is_empty() {
                return None;
            }
            let v = self.r.pick(&vs);
            roots.push(v.root.clone());
            return Some(vec![s(format!("mut {}", v.text))]);
        }
        if let Ty::Obj(o) = t {
            if !self.can_make(o, roots) {
                return None;
            }
        }
        Some(self.value(t, roots))
    }

    /// A call of a trait function and the type of its result.
    fn trait_call(&mut self) -> Option<(Toks, Ty)> {
        let rank = self.r.below(self.rank.max(1));
        let (tr, f) = place(rank);
        if rank >= self.rank || f >= self.w.traits[tr].len() || self.cost + self.w.traits[tr][f].cost > 300 {
            return None;
        }
        let sig = self.w.traits[tr][f].sig.clone();
        let mut roots = Vec::new();
        let mut args = Vec::new();
        let o = if sig.me == Me::No {
            self.some_object(&[])
        } else {
            let vs: Vec<Var> = self
                .vars
                .iter()
                .filter(|v| matches!(v.ty, Ty::Obj(_)) && (sig.me == Me::Read || v.mutable))
                .cloned()
                .collect();
            if vs.is_empty() {
                return None;
            }
            let v = self.r.pick(&vs);
            // nothing else in the call may touch it
            roots.push(v.root.clone());
            args.push(vec![s(format!("{}{}", if sig.me == Me::Write { "mut " } else { "" }, v.text))]);
            let Ty::Obj(o) = v.ty else { unreachable!() };
            o
        };
        let has = self.has(&o, tr);
        let u = match has {
            Some(u) => u,
            None if self.bug(Bug::Missing) => [0; 3],
            None => return None,
        };
        let missing = has.is_none();
        let env = Env { u, objs: vec![(0, o.clone())] };
        let mut own = None;
        if sig.own {
            let v = self.some_object(&roots);
            if self.has(&v, C).is_none() && !self.bug(Bug::Own) {
                return None;
            }
            args.push(self.value(&Ty::Obj(v.clone()), &roots));
            own = Some(v);
        }
        for (m, t) in &sig.args {
            let t = env.ty(t);
            let arg = self.arg(*m, &t, &mut roots, &args)?;
            args.push(arg);
        }
        let name = self.w.traits[tr][f].name;
        let taken = type_index(&o).is_some_and(|t| self.w.inherent[t].contains(&name));
        let same = (0..3).filter(|t| self.has(&o, *t).is_some() && self.w.names[*t].contains(&name)).count();
        let clear = !taken && same == 1 || self.change(Bug::Name);
        let mentions = sig.me != Me::No || sig.args.iter().any(|(_, t)| *t == Ty::Obj(Param(0)));
        let form = match self.r.below(3) {
            0 if clear && sig.me != Me::No => Form::Method,
            1 if clear => Form::Type,
            _ if mentions || sig.ret == Ty::Obj(Param(0)) => Form::Trait,
            _ => return None,
        };
        if missing && !matches!(form, Form::Trait) && (taken || same > 0) {
            self.sure = false; // it calls another function of that name
        }
        self.cost += self.w.traits[tr][f].cost;
        Some((vec![Tok::Call(Callee::Trait(tr, f, o, own), form, args)], env.ty(&sig.ret)))
    }

    /// A call of a generic function and the type of its result.
    fn free_call(&mut self) -> Option<(Toks, Ty)> {
        let i = self.r.below(self.w.free.len().max(1));
        if i >= self.w.free.len() || self.cost + self.w.free[i].cost > 300 {
            return None;
        }
        let bounds = self.w.free[i].bounds.clone();
        let mut env = Env { u: [0; 3], objs: vec![] };
        let mut known = None;
        let mut roots = Vec::new();
        let mut args = Vec::new();
        let method = self.w.free[i].method;
        if method {
            let m = self.w.free[i].args[0].0;
            let vs: Vec<Var> = self
                .vars
                .iter()
                .filter(|v| matches!(v.ty, Ty::Obj(Obj::G(..))) && (v.mutable || !m))
                .cloned()
                .collect();
            if vs.is_empty() {
                return None;
            }
            let v = self.r.pick(&vs);
            args.push(vec![s(format!("{}{}", if m { "mut " } else { "" }, v.text))]);
            roots.push(v.root);
            let Ty::Obj(Obj::G(o, u)) = v.ty else { unreachable!() };
            env.objs.push((0, *o));
            known = Some(u);
        }
        for (n, bs) in bounds.iter().enumerate().skip(usize::from(method)) {
            let o = self.some_object(&roots);
            for (tr, want) in bs {
                let u = match self.has(&o, *tr) {
                    Some(have) if *tr != C && want[0] != 0 => Some(solve(*want, have)?),
                    Some(have) if *tr != C && have != *want && !self.bug(Bug::Argument) => return None,
                    Some(_) => None,
                    None if self.bug(Bug::Bound) => None,
                    None => return None,
                };
                if u.is_some() && known.is_some() && u != known && !self.bug(Bug::Conflict) {
                    return None;
                }
                known = known.or(u);
            }
            env.objs.push((n, o));
        }
        env.u = known.unwrap_or([0; 3]);
        let others = self.w.free[i].args[usize::from(method)..].to_vec();
        for (m, t) in others {
            let arg = self.arg(m, &env.ty(&t), &mut roots, &args)?;
            args.push(arg);
        }
        let ret = env.ty(&self.w.free[i].ret);
        self.cost += self.w.free[i].cost;
        let form = self.r.pick(&[Form::Method, Form::Type, Form::Trait]);
        Some((vec![Tok::Call(Callee::Free(i, env), form, args)], ret))
    }

    /// Statements that end in a `return` of the type.
    fn body(&mut self, ret: Option<&Ty>, tag: String) -> Toks {
        self.cost = 1;
        let mut out = Vec::new();
        if self.r.chance(40) {
            let o = self.some_object(&[]);
            let x = self.fresh();
            out.extend([s(format!("    let mut {}: ", x)), Tok::Ty(Ty::Obj(o.clone())), s(" = ")]);
            out.extend(self.value(&Ty::Obj(o.clone()), &[]));
            out.push(s(";\n"));
            self.vars.push(Var { text: x.clone(), ty: Ty::Obj(o), mutable: true, root: x });
        }
        let mut show = Vec::new();
        let n = if ret.is_some() { 8 } else { 25 };
        for _ in 0..self.r.below(n) + n {
            let before = (self.bug, self.planted, self.sure);
            let call = if self.r.chance(60) { self.trait_call() } else { self.free_call() };
            let Some((call, t)) = call else {
                (self.bug, self.planted, self.sure) = before;
                continue;
            };
            let x = self.fresh();
            out.extend([s(format!("    let mut {}: ", x)), Tok::Ty(t.clone()), s(" = ")]);
            out.extend(call);
            out.push(s(";\n"));
            if !matches!(t, Ty::Obj(_)) {
                show.push(x.clone());
            }
            self.vars.push(Var { text: x.clone(), ty: t, mutable: true, root: x });
            let places: Vec<String> =
                self.vars.iter().filter(|v| v.mutable && v.ty == Ty::Int).map(|v| v.text.clone()).collect();
            if !places.is_empty() && self.r.chance(50) {
                let (p, q) = (self.r.pick(&places), self.r.pick(&places));
                out.push(s(format!("    {} = ({} + {} + {}) % 997;\n", p, p, q, self.r.below(100))));
            }
        }
        show.extend(self.vars.iter().filter(|v| v.text.contains('.') && v.ty == Ty::Int).map(|v| v.text.clone()));
        out.push(s(format!("    println(\"{}{}\"", tag, " {}".repeat(show.len()))));
        out.extend(show.iter().map(|x| s(format!(", {}", x))));
        out.push(s(");\n"));
        if let Some(ret) = ret {
            out.push(s("    return "));
            out.extend(self.value(ret, &[]));
            out.push(s(";\n"));
        }
        out
    }

    fn type_at(&mut self) -> Ty {
        match self.r.below(5) {
            0 | 1 => Ty::Int,
            2 | 3 => Ty::Num(self.unit()),
            _ => Ty::Obj(Param(0)),
        }
    }

    fn fields(&mut self, name: &str, o: &Obj, mutable: bool) {
        let mut add = |f: &str, ty: Ty| {
            self.vars.push(Var { text: format!("{}{}", name, f), ty, mutable, root: name.to_string() });
        };
        add("", Ty::Obj(o.clone()));
        match o {
            Param(_) | Obj::Enum => {}
            Obj::Struct(_) => {
                add(".a", Ty::Int);
                add(".b", Ty::Num(M));
            }
            Obj::G(i, u) => {
                add(".s", Ty::Obj((**i).clone()));
                add(".k", Ty::Num(*u));
                add(".a", Ty::Int);
            }
        }
    }

    /// The variables at the start of a body for `me`, whose trait has `u`.
    fn enter(&mut self, sig: &Sig, me: &Obj, u: Unit) {
        self.vars.clear();
        if sig.me != Me::No {
            self.fields("self", me, sig.me == Me::Write);
        }
        if sig.own {
            self.fields("v", &Param(OWN), false);
        }
        let env = Env { u, objs: vec![(0, me.clone())] };
        for (i, (m, t)) in sig.args.iter().enumerate() {
            match env.ty(t) {
                Ty::Obj(o) => self.fields(&format!("p{}", i), &o, *m),
                ty => {
                    let x = format!("p{}", i);
                    self.vars.push(Var { text: x.clone(), ty, mutable: *m, root: x });
                }
            }
        }
    }

    /// Function `f` of trait `tr`, and its bodies in all types.
    fn trait_fn(&mut self, tr: usize, f: usize) {
        self.free_unit = tr != C;
        let me = self.r.pick(&[Me::Read, Me::Read, Me::Write, Me::Write, Me::No]);
        let args = (0..self.r.below(3)).map(|_| (self.r.chance(25), self.type_at())).collect();
        let mut sig = Sig { me, own: tr != C && self.r.chance(25), args, ret: self.type_at() };
        if me == Me::No && sig.ret == Ty::Obj(Param(0)) && self.w.impls.contains_key(&(tr, 3)) {
            sig.ret = Ty::Int; // nothing to put into a `G`
        }
        let name = self.w.names[tr][f];
        let own = if sig.own { vec![(OWN, vec![(C, [0; 3])])] } else { vec![] };
        self.rank = tr * RANKS / 3 + f;
        // the trait's own functions come before those of the rank
        let mut cost = 0;
        let can_return = me != Me::No || sig.ret != Ty::Obj(Param(0));
        let default = (can_return && self.r.chance(50)).then(|| {
            self.bounds = own.clone();
            self.bounds.push((0, vec![(tr, U)]));
            self.enter(&sig, &Param(0), U);
            let body = self.body(Some(&sig.ret), format!("{}.f{}", TRAITS[tr], name));
            cost = self.cost;
            body
        });
        for (t, type_name) in TYPES.iter().enumerate() {
            let Some(i) = self.w.impls.get(&(tr, t)) else { continue };
            let u = i.unit;
            let body = (default.is_none() || self.r.chance(50)).then(|| {
                self.free_unit = t == 3;
                self.bounds = own.clone();
                self.bounds.push((0, vec![(0, U)]));
                self.enter(&sig, &this(t), u);
                let ret = Env { u, objs: vec![(0, this(t))] }.ty(&sig.ret);
                let body = self.body(Some(&ret), format!("{}.{}.f{}", type_name, TRAITS[tr], name));
                cost = cost.max(self.cost);
                body
            });
            self.w.impls.get_mut(&(tr, t)).unwrap().bodies.push(body);
        }
        self.w.traits[tr].push(TraitFn { name, sig, default, cost });
    }

    fn free_fn(&mut self) {
        let method = self.r.chance(35);
        self.free_unit = method || self.r.chance(70);
        let mut bounds = if method { vec![vec![(0, U)]] } else { vec![] };
        for i in bounds.len()..self.r.below(2) + 1 + bounds.len() {
            let mut bs = Vec::new();
            for tr in [0, 1, C] {
                if self.r.chance(60) {
                    let mut u = if self.r.chance(60) && self.free_unit { U } else { self.unit() };
                    if self.free_unit && i == 0 && tr == 0 {
                        u[0] = 1;
                    }
                    bs.push((tr, if tr == C { [0; 3] } else { u }));
                }
            }
            bounds.push(bs);
        }
        self.free_unit = bounds.iter().flatten().any(|(_, u)| u[0] != 0);
        let mut args: Vec<(bool, Ty)> = (0..bounds.len()).map(|i| (self.r.chance(50), Ty::Obj(Param(i)))).collect();
        if method {
            args[0].1 = Ty::Obj(this(3));
        }
        for _ in 0..self.r.below(3) {
            args.push((self.r.chance(25), if self.r.chance(50) { Ty::Int } else { Ty::Num(self.unit()) }));
        }
        let ret = self.type_at();
        self.bounds = bounds.iter().cloned().enumerate().collect();
        let own = bounds.iter().enumerate().skip(usize::from(method));
        let all: Vec<(usize, usize)> = own.flat_map(|(i, b)| (0..b.len()).map(move |j| (i, j))).collect();
        let drop = (!all.is_empty() && self.change(Bug::Drop)).then(|| self.r.pick(&all));
        self.vars.clear();
        let sig = Sig { me: Me::No, own: false, args: vec![], ret: Ty::Int };
        self.enter(&sig, &Param(0), U);
        for (i, (m, t)) in args.iter().enumerate() {
            let x = if method && i == 0 { "self".to_string() } else { format!("p{}", i) };
            match t {
                Ty::Obj(o) => self.fields(&x, o, *m),
                _ => self.vars.push(Var { text: x.clone(), ty: t.clone(), mutable: *m, root: x }),
            }
        }
        let body = self.body(Some(&ret), format!("g{}", self.w.free.len()));
        let cost = self.cost;
        self.w.free.push(Free { bounds, args, ret, body, cost, drop, method });
    }
}

/// The trait function with a rank.
fn place(rank: usize) -> (usize, usize) {
    (rank / (RANKS / 3), rank % (RANKS / 3))
}
fn depth(o: &Obj) -> usize {
    match o {
        Obj::G(o, _) => 1 + depth(o),
        _ => 0,
    }
}
/// The type of `self` in an `impl` for type `t`.
fn this(t: usize) -> Obj {
    match t {
        0 | 1 => Obj::Struct(t),
        2 => Obj::Enum,
        _ => Obj::G(Box::new(Param(0)), U),
    }
}

/// An error in the signature of a function in an `impl`.
fn spoil(r: &mut Rng, sig: &Sig, at: &Env) -> Sig {
    let mut sig = sig.clone();
    sig.ret = at.ty(&sig.ret);
    for (_, t) in &mut sig.args {
        *t = at.ty(t);
    }
    let other = |t: &Ty| match t {
        Ty::Int => Ty::Num([0; 3]),
        Ty::Num(u) => Ty::Num([u[0], u[1], u[2] + 1]),
        Ty::Obj(_) => Ty::Int,
    };
    match r.below(5) {
        0 if !sig.args.is_empty() => {
            let i = r.below(sig.args.len());
            sig.args[i].1 = other(&sig.args[i].1);
        }
        1 if !sig.args.is_empty() => {
            let i = r.below(sig.args.len());
            sig.args[i].0 = !sig.args[i].0;
        }
        2 => sig.args.push((false, Ty::Int)),
        3 => sig.me = if sig.me == Me::Read { Me::Write } else { Me::Read },
        _ => sig.ret = other(&sig.ret),
    }
    sig
}

#[derive(Clone, Copy, PartialEq)]
enum Plant {
    Nothing,
    Bug,
    Signature,
}

/// The program with traits, and the copy or whether it must be refused.
fn programs(seed: usize, plant: Plant) -> Option<(String, String, bool)> {
    let mut r = Rng(seed as u64 * 7919 + 29);
    for _ in 0..20 {
        r.below(2);
    }
    let bug = (plant == Plant::Bug).then(|| (r.pick(&BUGS), r.below(4)));
    let mut impls = HashMap::new();
    for tr in 0..3 {
        for t in 0..4 {
            // the numbers of `S0` and what `G` holds always have the first one
            if (tr == 0 && t == 0) || r.chance(65) {
                let unit = match (tr, t) {
                    (C, _) => [0; 3],
                    (_, 3) => [r.pick(&[0, 1, 1, 1, 2, -1]), r.below(2) as i32, 0],
                    _ => [0, r.below(3) as i32, -(r.below(2) as i32)],
                };
                impls.insert((tr, t), Impl { unit, bodies: vec![] });
            }
        }
    }
    let inherent = std::array::from_fn(|_| (0..5).filter(|_| r.chance(25)).collect());
    let names = std::array::from_fn(|_| {
        let mut all = vec![0, 1, 2, 3, 4];
        (0..r.below(RANKS / 3) + 1).map(|_| all.remove(r.below(all.len()))).collect()
    });
    let mut g = Gen {
        r: &mut r,
        w: World { traits: vec![vec![], vec![], vec![]], impls, inherent, names, free: vec![] },
        vars: vec![],
        bounds: vec![],
        rank: 0,
        free_unit: false,
        next: 0,
        cost: 0,
        bug,
        planted: false,
        sure: false,
    };
    for tr in 0..3 {
        for f in 0..g.w.names[tr].len() {
            g.trait_fn(tr, f);
            if g.r.chance(30) {
                g.rank += 1;
                g.free_fn();
            }
        }
    }
    g.rank = RANKS;
    for _ in 0..2 {
        g.free_fn();
    }
    if bug.is_some() && !g.planted {
        return None; // the program is too short
    }
    g.free_unit = false;
    let sure = g.sure;
    g.bounds.clear();
    g.vars.clear();
    let mut start = String::new();
    for (i, o) in ["S0", "S1"].iter().enumerate() {
        let _ = writeln!(start, "    let mut o{}: {} = {} {{ a: {}, b: 0.5[m] }};", i, o, o, i + 3);
        g.fields(&format!("o{}", i), &Obj::Struct(i), true);
    }
    start.push_str("    let mut o2: E = E::X;\n");
    g.fields("o2", &Obj::Enum, true);
    // `S0` always has the first trait
    let o = Obj::G(Box::new(Obj::Struct(0)), g.has(&Obj::Struct(0), 0).unwrap());
    let mut main = vec![s(start), s("    let mut o3: "), Tok::Ty(Ty::Obj(o.clone())), s(" = ")];
    main.extend(g.object(&o, &[]));
    main.push(s(";\n"));
    g.fields("o3", &o, true);
    main.extend(g.body(None, "main".into()));
    let w = g.w;

    let mut p = Printer { w: &w, todo: vec![], seen: HashMap::new(), structs: String::new() };
    let types = "enum E { X, Y }\nstruct S0 { a: i32, b: f32[m] }\nstruct S1 { a: i32, b: f32[m] }\n";
    let mut text = format!("{}struct G<P0: A<[U]>, [U]> {{ s: P0, k: f32[U], a: i32 }}\n", types);
    let bound =
        |(tr, u): &(usize, Unit)| if *tr == C { "C".into() } else { format!("{}<[{}]>", TRAITS[*tr], unit(*u)) };
    for (tr, fns) in w.traits.iter().enumerate() {
        let _ = writeln!(text, "trait {}{} {{", TRAITS[tr], if tr == C { "" } else { "<[U]>" });
        for f in fns {
            let sig = p.signature(&f.sig, At::Trait, "<V: C>");
            let _ = match &f.default {
                None => writeln!(text, "fn f{}{};", f.name, sig),
                Some(b) => writeln!(text, "fn f{}{} {{\n{}}}", f.name, sig, p.text(b, At::Trait)),
            };
        }
        text.push_str("}\n");
    }
    let spoilt: Vec<(usize, usize, usize)> = {
        let mut all: Vec<_> = w
            .impls
            .iter()
            .flat_map(|((tr, t), i)| i.bodies.iter().enumerate().filter(|b| b.1.is_some()).map(|(f, _)| (*tr, *t, f)))
            .collect();
        all.sort();
        if plant == Plant::Signature && !all.is_empty() {
            vec![r.pick(&all)]
        } else {
            vec![]
        }
    };
    let mut keys: Vec<_> = w.impls.keys().copied().collect();
    keys.sort();
    for (tr, t) in keys {
        let i = &w.impls[&(tr, t)];
        let name = if t == 3 { "G<P0, [U]>" } else { TYPES[t] };
        let _ = writeln!(text, "impl {} for {} {{", bound(&(tr, i.unit)), name);
        for (f, body) in i.bodies.iter().enumerate() {
            let Some(body) = body else { continue };
            let d = &w.traits[tr][f];
            let env = Env { u: i.unit, objs: vec![(0, this(t))] };
            let mut sig = d.sig.clone();
            sig.ret = env.ty(&sig.ret);
            for (_, t) in &mut sig.args {
                *t = env.ty(t);
            }
            if spoilt.contains(&(tr, t, f)) {
                sig = spoil(&mut r, &d.sig, &env);
            }
            let _ = writeln!(text, "fn f{}{} {{", d.name, p.signature(&sig, At::Impl, "<V: C>"));
            let _ = writeln!(text, "{}}}", p.text(body, At::Impl));
        }
        text.push_str("}\n");
    }
    for (t, names) in w.inherent.iter().enumerate() {
        let name = if t == 3 { "G<P0, [U]>" } else { TYPES[t] };
        let _ = writeln!(text, "impl {} {{", name);
        for n in names {
            let _ = writeln!(text, "fn f{}(self) -> i32 {{ println(\"wrong\"); return 0; }}", n);
        }
        text.push_str("}\n");
    }
    for (i, f) in w.free.iter().enumerate() {
        let mut ps = Vec::new();
        for (n, bs) in f.bounds.iter().enumerate().skip(usize::from(f.method)) {
            let bs: Vec<String> =
                bs.iter().enumerate().filter(|(j, _)| f.drop != Some((n, *j))).map(|(_, b)| bound(b)).collect();
            ps.push(format!("{}{}{}", PARAMS[n], if bs.is_empty() { "" } else { ": " }, bs.join(" + ")));
        }
        if !f.method && f.bounds.iter().flatten().any(|(_, u)| u[0] != 0) {
            ps.push("[U]".into());
        }
        let mut sig =
            p.signature(&Sig { me: Me::No, own: false, args: f.args.clone(), ret: f.ret.clone() }, At::Free, "");
        if f.method {
            sig = sig.replacen("p0: G<P0, [U]>", "self", 1);
        }
        let decl = format!("fn g{}<{}>{} {{\n{}}}", i, ps.join(", "), sig, p.text(&f.body, At::Free));
        let _ = match f.method {
            true => writeln!(text, "impl G<P0, [U]> {{ {} }}", decl),
            false => writeln!(text, "{}", decl),
        };
    }
    let _ = writeln!(text, "fn main() {{\n{}}}", p.text(&main, At::Free));
    if plant != Plant::Nothing {
        return Some((text, String::new(), sure));
    }

    let none = Env { u: [0; 3], objs: vec![] };
    let mut copy = format!("{}fn main() {{\n{}}}\n", types, p.text(&main, At::Copy(&none)));
    while let Some((c, name, env)) = p.todo.pop() {
        let f = p.copy(&c, &name, &env);
        copy.push_str(&f);
    }
    copy.push_str(&p.structs);
    Some((text, copy, false))
}

fn analyze(text: &str) -> Analysis {
    analyze_here("t.ty", text, &Loader::None, &Options::default())
}

fn errors(a: &Analysis) -> String {
    a.diags.items.iter().take(5).map(|d| a.file.render(d)).collect()
}

fn run(a: &Analysis, name: &str) -> String {
    let dir = std::env::temp_dir().join(format!("tachyon-traits-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let (c, exe) = (dir.join("t.c"), dir.join("t"));
    std::fs::write(&c, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let out = Command::new("cc")
        .args(["-pedantic", "-Wall", "-Wextra", "-Werror", "-std=c11", "-O0", "-DTY_HOST"])
        .arg(&c)
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = Command::new(&exe).output().unwrap();
    assert!(out.status.success());
    let _ = std::fs::remove_dir_all(&dir);
    String::from_utf8(out.stdout).unwrap()
}

#[derive(Default)]
struct Stats {
    lines: usize,
    instances: usize,
    refused: usize,
    harmless: usize,
    signatures: usize,
}

fn check(from: usize, cases: usize) -> Stats {
    let mut st = Stats::default();
    for seed in from..from + cases {
        let (text, copy, _) = programs(seed, Plant::Nothing).unwrap();
        let (a, b) = (analyze(&text), analyze(&copy));
        assert!(a.ok(), "seed {}: the program is refused\n{}\n{}", seed, errors(&a), text);
        assert!(b.ok(), "seed {}: the copy is refused\n{}\n{}", seed, errors(&b), copy);
        st.instances += a.program.as_ref().unwrap().fns.iter().filter(|f| f.instance_of.is_some()).count();
        if seed % 8 == 0 {
            let (x, y) = (run(&a, &format!("{}a", seed)), run(&b, &format!("{}b", seed)));
            assert!(x == y, "seed {}: the programs differ\n{}\n{}\n---\n{}\n---\n{}", seed, text, copy, x, y);
            st.lines += x.lines().count();
        }

        let (text, ..) = programs(seed, Plant::Signature).unwrap();
        let a = analyze(&text);
        if text.contains("impl") && a.ok() {
            let (same, ..) = programs(seed, Plant::Nothing).unwrap();
            assert!(same == text, "seed {}: a wrong signature is accepted\n{}", seed, text);
        } else {
            st.signatures += a.diags.items.iter().any(|d| d.code == "E2021") as usize;
        }

        let Some((text, _, sure)) = programs(seed, Plant::Bug) else { continue };
        let a = analyze(&text);
        if a.diags.items.iter().any(|d| !d.in_instance) {
            st.refused += 1;
            continue;
        }
        assert!(a.ok(), "seed {}: the error shows only in an instance\n{}\n{}", seed, errors(&a), text);
        assert!(!sure, "seed {}: a planted error is accepted\n{}", seed, text);
        st.harmless += 1;
    }
    st
}

#[test]
fn programs_with_traits_match_their_copies() {
    let cases: usize = std::env::var("TRAITS_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(400);
    let all: Vec<Stats> = std::thread::scope(|sc| {
        let work = |w: usize| {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(sc, move || check(w * cases / 4, cases / 4))
                .unwrap()
        };
        let hs: Vec<_> = (0..4).map(work).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let sum = |f: fn(&Stats) -> usize| all.iter().map(f).sum::<usize>();
    let (instances, refused, signatures) = (sum(|t| t.instances), sum(|t| t.refused), sum(|t| t.signatures));
    eprintln!(
        "{} programs with {} instances; {} lines match; {} planted errors refused at the definition, {} harmless; {} wrong signatures refused",
        cases,
        instances,
        sum(|t| t.lines),
        refused,
        sum(|t| t.harmless),
        signatures
    );
    assert!(instances > cases * 5 && refused > cases / 4 && signatures > cases / 2, "the programs do not test much");
}

/// Reports name a function after the type, and after the trait if it must.
#[test]
fn names_tell_functions_apart() {
    let a = analyze(
        "trait R { fn r(self) -> i32; fn d(self) -> i32 { return 1; } fn own<T>(self, t: T) {} }
         trait Q { fn q(self) -> i32; fn d(self) -> i32 { return 2; } }
         fsm Door initial(Shut) { state Shut -> Open; state Open -> Shut; }
         trait New { fn new() -> Self; }
         struct A { x: i32 }
         struct G<T> { t: T }
         impl A { fn r(self) -> i32 { return 3; } }
         impl R for A { fn r(self) -> i32 { return 4; } }
         impl Q for A { fn q(self) -> i32 { return 5; } }
         impl R for G<T> { fn r(self) -> i32 { return 6; } }
         impl New for Door { fn new() -> Door { return Door::new(); } }
         fn all<X: R>(x: X) { x.r(); x.d(); x.own(1.0[m]); }
         fn main() { let a = A { x: 1 }; all(a); all(G { t: true }); Q::d(a); a.q(); let d: Door = New::new(); }",
    );
    assert!(a.ok(), "{}", errors(&a));
    let p = a.program.as_ref().unwrap();
    let mut names: Vec<&str> = p.fns.iter().filter(|f| f.name.contains("::")).map(|f| f.name.as_str()).collect();
    names.sort();
    let want = [
        "A::Q::d",
        "A::R::d",
        "A::R::r",
        "A::own<f64[m]>",
        "A::q",
        "A::r",
        "Door::New::new",
        "G<bool>::d",
        "G<bool>::own<f64[m]>",
        "G<bool>::r",
    ];
    assert_eq!(names, want);
}

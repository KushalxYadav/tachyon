//! Random generic programs against copies written out by hand.
//!
//! Each program has generic functions, a generic struct and methods, which use
//! number types, units and sizes as parameters and call one another. The same
//! program is also written without generics, with one copy of every item per
//! list of arguments. Both must be accepted and print the same.
//!
//! Then a type error is planted. If the generic definitions are still accepted,
//! so must be every instance of them, whatever the arguments are: a definition
//! that is accepted has no hidden type errors.
//!
//! `GENERICS_CASES=N` sets the number of programs.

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

/// Exponents of the parameters `U` and `X`, of `m` and of `s`.
type Vec4 = [i32; 4];
const ONE: Vec4 = [0; 4];
const U: Vec4 = [1, 0, 0, 0];

fn mul(a: Vec4, b: Vec4) -> Vec4 {
    std::array::from_fn(|i| a[i] + b[i])
}
fn inv(a: Vec4) -> Vec4 {
    a.map(|e| -e)
}
/// Whether a number of this type can have a unit.
fn has_units(k: Kind) -> bool {
    matches!(k, Kind::T | Kind::Named("f32" | "f64" | "i32" | "i64"))
}
fn small(a: Vec4) -> bool {
    a.iter().all(|e| e.abs() <= 3)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Kind {
    /// The parameter `T`.
    T,
    Named(&'static str),
}
const F32: Kind = Kind::Named("f32");
const I32: Kind = Kind::Named("i32");

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Len {
    N,
    Is(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Ty {
    Num(Kind, Vec4),
    Bool,
    Arr(Kind, Vec4, Len),
    Opt(Kind, Vec4),
    /// The generic struct `S<T: Num[1], [U], const N>`.
    S(Kind, Vec4, Len),
}

/// Arguments for `T`, `[U]`, `[X]` and `N`, perhaps in terms of a caller's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Args {
    t: Kind,
    u: Vec4,
    v: Vec4,
    n: Len,
}

impl Args {
    fn vec(&self, a: Vec4) -> Vec4 {
        std::array::from_fn(|i| a[0] * self.u[i] + a[1] * self.v[i] + if i >= 2 { a[i] } else { 0 })
    }
    fn kind(&self, k: Kind) -> Kind {
        if k == Kind::T {
            self.t
        } else {
            k
        }
    }
    fn len(&self, n: Len) -> Len {
        if n == Len::N {
            self.n
        } else {
            n
        }
    }
    fn ty(&self, t: Ty) -> Ty {
        match t {
            Ty::Num(k, u) => Ty::Num(self.kind(k), self.vec(u)),
            Ty::Bool => Ty::Bool,
            Ty::Arr(k, u, n) => Ty::Arr(self.kind(k), self.vec(u), self.len(n)),
            Ty::Opt(k, u) => Ty::Opt(self.kind(k), self.vec(u)),
            Ty::S(k, u, n) => Ty::S(self.kind(k), self.vec(u), self.len(n)),
        }
    }
    /// These arguments, given to a call inside an instance for `outer`.
    fn within(&self, outer: &Args) -> Args {
        Args { t: outer.kind(self.t), u: outer.vec(self.u), v: outer.vec(self.v), n: outer.len(self.n) }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Class {
    Num,
    Signed,
    Int,
    Float,
}

impl Class {
    fn holds(self, inner: Class) -> bool {
        self == Class::Num || self == inner || self == Class::Signed && inner == Class::Float
    }
    fn of(kind: &str) -> Class {
        match kind {
            "f32" | "f64" => Class::Float,
            _ => Class::Int,
        }
    }
    fn has(self, kind: &str) -> bool {
        self.holds(Class::of(kind)) || self == Class::Signed && kind.starts_with('i')
    }
}

#[derive(Clone, Debug)]
enum Tok {
    S(String),
    Ty(Ty),
    /// A type to cast to, which leaves the unit alone.
    Kind(Kind),
    /// `[unit]`
    Unit(Vec4),
    N,
    /// The name of a function, perhaps with its arguments written out.
    Fn(usize, Args, bool),
    /// The name of the struct in an expression.
    Struct(Ty, bool),
}

type Toks = Vec<Tok>;

macro_rules! toks {
    ($($x:expr),* $(,)?) => {{
        let mut v: Toks = Vec::new();
        $( v.extend(Part::from($x).0); )*
        v
    }};
}

struct Part(Toks);
impl From<&str> for Part {
    fn from(s: &str) -> Part {
        Part(vec![Tok::S(s.to_string())])
    }
}
impl From<String> for Part {
    fn from(s: String) -> Part {
        Part(vec![Tok::S(s)])
    }
}
impl From<Toks> for Part {
    fn from(t: Toks) -> Part {
        Part(t)
    }
}
impl From<Tok> for Part {
    fn from(t: Tok) -> Part {
        Part(vec![t])
    }
}

struct Func {
    class: Class,
    /// `T` has a unit of its own, which is what `U` stands for here.
    free: bool,
    /// Mentions no concrete unit, so `T` may be a type without units.
    pure_units: bool,
    /// A method of `S`.
    method: bool,
    uses_v: bool,
    uses_n: bool,
    params: Vec<(String, bool, Ty)>,
    ret: Ty,
    body: Toks,
    /// Rough number of steps.
    cost: usize,
}

fn unit(a: Vec4) -> String {
    let names = ["U", "X", "m", "s"];
    let s: Vec<String> = (0..4)
        .filter(|&i| a[i] != 0)
        .map(|i| if a[i] == 1 { names[i].to_string() } else { format!("{}^{}", names[i], a[i]) })
        .collect();
    if s.is_empty() {
        "1".into()
    } else {
        s.join("*")
    }
}

/// Writes the program out, generic or not.
struct Printer<'a> {
    fns: &'a [Func],
    /// Instances in the written-out program: their names, by arguments.
    names: HashMap<(usize, Args), String>,
    todo: Vec<(usize, Args)>,
    structs: HashMap<Ty, String>,
    struct_defs: String,
}

impl Printer<'_> {
    fn num(&self, k: Kind, u: Vec4, free: bool) -> String {
        match k {
            Kind::T if free => match mul(u, inv(U)) {
                ONE => "T".into(),
                rest => format!("T[{}]", unit(rest)),
            },
            Kind::T if u == ONE => "T".into(),
            Kind::T => format!("T[{}]", unit(u)),
            Kind::Named(n) if u == ONE => n.into(),
            Kind::Named(n) => format!("{}[{}]", n, unit(u)),
        }
    }

    fn struct_name(&mut self, t: Ty) -> String {
        if let Some(n) = self.structs.get(&t) {
            return n.clone();
        }
        let Ty::S(k, u, Len::Is(n)) = t else { unreachable!() };
        let name = format!("S_{}", self.structs.len());
        self.structs.insert(t, name.clone());
        let (x, y) = (self.num(k, u, false), self.num(k, inv(u), false));
        let _ = writeln!(self.struct_defs, "struct {} {{ xs: Array<{}, {}>, k: {}, n: i32 }}", name, x, n, y);
        name
    }

    fn len(n: Len) -> String {
        match n {
            Len::N => "N".into(),
            Len::Is(n) => n.to_string(),
        }
    }

    /// The type `t` in a function, generic or in the instance `args`.
    fn ty(&mut self, t: Ty, args: Option<&Args>, free: bool) -> String {
        let t = args.map_or(t, |a| a.ty(t));
        let free = free && args.is_none();
        match t {
            Ty::Num(k, u) => self.num(k, u, free),
            Ty::Bool => "bool".into(),
            Ty::Arr(k, u, n) => format!("Array<{}, {}>", self.num(k, u, free), Self::len(n)),
            Ty::Opt(k, u) => format!("Option<{}>", self.num(k, u, free)),
            Ty::S(k, u, n) if args.is_none() => {
                format!("S<{}, [{}], {}>", self.num(k, ONE, false), unit(u), Self::len(n))
            }
            Ty::S(..) => self.struct_name(t),
        }
    }

    fn text(&mut self, toks: &[Tok], args: Option<&Args>, free: bool) -> String {
        let mut out = String::new();
        for t in toks {
            match t {
                Tok::S(s) => out.push_str(s),
                Tok::Ty(t) => out.push_str(&self.ty(*t, args, free)),
                Tok::Kind(k) => match args.map_or(*k, |a| a.kind(*k)) {
                    Kind::T => out.push('T'),
                    Kind::Named(n) => out.push_str(n),
                },
                Tok::Unit(u) => {
                    let u = args.map_or(*u, |a| a.vec(*u));
                    let _ = write!(out, "[{}]", unit(u));
                }
                Tok::N => out.push_str(&args.map_or("N".into(), |a| Self::len(a.n))),
                Tok::Fn(f, inner, explicit) => match args {
                    None => {
                        let _ = write!(out, "f{}", f);
                        if *explicit {
                            out.push_str(&self.written(*f, inner, free));
                        }
                    }
                    Some(a) => {
                        let inner = inner.within(a);
                        out.push_str(&self.instance(*f, inner));
                    }
                },
                Tok::Struct(t, explicit) => match args {
                    None if *explicit => {
                        out.push_str("S::");
                        let s = self.ty(*t, None, free);
                        out.push_str(&s[1..]);
                    }
                    None => out.push('S'),
                    Some(_) => out.push_str(&self.ty(*t, args, free)),
                },
            }
        }
        out
    }

    /// `::<..>` for a call of function `f` in generic code.
    fn written(&self, f: usize, a: &Args, free: bool) -> String {
        let f = &self.fns[f];
        let mut parts = Vec::new();
        if f.free {
            parts.push(self.num(a.t, a.u, free));
        } else if !f.method {
            parts.push(self.num(a.t, ONE, false));
            parts.push(format!("[{}]", unit(a.u)));
        }
        if f.uses_v {
            parts.push(format!("[{}]", unit(a.v)));
        }
        if f.uses_n && !f.method {
            parts.push(Self::len(a.n));
        }
        if parts.is_empty() {
            String::new()
        } else {
            format!("::<{}>", parts.join(", "))
        }
    }

    fn instance(&mut self, f: usize, mut a: Args) -> String {
        // arguments that the function does not have make no difference
        if !self.fns[f].uses_v {
            a.v = ONE;
        }
        if !self.fns[f].uses_n {
            a.n = Len::Is(1);
        }
        let k = self.names.len();
        let new = !self.names.contains_key(&(f, a));
        let name = self.names.entry((f, a)).or_insert_with(|| format!("f{}_{}", f, k)).clone();
        if new {
            self.todo.push((f, a));
        }
        name
    }

    fn function(&mut self, i: usize, args: Option<&Args>) -> String {
        let f = &self.fns[i];
        let mut head = match args {
            Some(a) => format!("fn {}", self.names[&(i, *a)]),
            None => {
                let mut g = Vec::new();
                if !f.method {
                    g.push(format!("T: {:?}{}", f.class, if f.free { "" } else { "[1]" }));
                    if !f.free {
                        g.push("[U]".to_string());
                    }
                }
                if f.uses_v {
                    g.push("[X]".to_string());
                }
                if f.uses_n && !f.method {
                    g.push("const N".to_string());
                }
                let g = if g.is_empty() { String::new() } else { format!("<{}>", g.join(", ")) };
                format!("fn f{}{}", i, g)
            }
        };
        let mut ps = Vec::new();
        for (n, m, t) in &f.params {
            let m = if *m { "mut " } else { "" };
            if n == "self" {
                ps.push(format!("{}self", m));
            } else {
                ps.push(format!("{}{}: {}", m, n, self.ty(*t, args, f.free)));
            }
        }
        let _ = write!(head, "({}) -> {} ", ps.join(", "), self.ty(f.ret, args, f.free));
        let body = self.text(&f.body, args, f.free);
        if !f.method {
            return format!("{}{{\n{}}}\n", head, body);
        }
        let target = match args {
            None => "S<T, [U], N>".to_string(),
            Some(_) => self.ty(f.params[0].2, args, false),
        };
        format!("impl {} {{ {}{{\n{}}} }}\n", target, head, body)
    }
}

#[derive(Clone)]
struct Var {
    name: String,
    ty: Ty,
    mutable: bool,
}

struct Gen<'a> {
    r: &'a mut Rng,
    fns: Vec<Func>,
    class: Class,
    free: bool,
    pure_units: bool,
    has_v: bool,
    has_n: bool,
    in_main: bool,
    vars: Vec<Var>,
    /// Loop variables below `N`.
    below_n: Vec<String>,
    next: usize,
    cost: usize,
    /// The program gets a type error at this expression, counting down.
    bug: Option<usize>,
    with_errors: bool,
    planted: bool,
}

impl Gen<'_> {
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("x{}", self.next)
    }

    fn class_of(&self, k: Kind) -> Class {
        match k {
            Kind::T => self.class,
            Kind::Named(n) => Class::of(n),
        }
    }

    fn unit(&mut self) -> Vec4 {
        let mut u = ONE;
        u[0] = self.r.pick(&[0, 1, 1, 1, -1, 2]);
        if self.has_v {
            u[1] = self.r.pick(&[0, 0, 1, -1]);
        }
        if !self.pure_units {
            u[2] = self.r.pick(&[0, 0, 0, 1, -1]);
            u[3] = self.r.pick(&[0, 0, 0, 1, -1]);
        }
        if self.in_main {
            u[0] = 0;
            u[1] = 0;
        }
        u
    }

    /// Whether the unit can be written: the unit of a free `T` has no name.
    fn nameable(&self, k: Kind, u: Vec4) -> bool {
        !self.free || u[0] == i32::from(k == Kind::T)
    }

    fn nameable_struct(&self, k: Kind, u: Vec4) -> bool {
        !self.free || k != Kind::T && u[0] == 0
    }

    fn number(&mut self) -> Ty {
        let k = if self.in_main {
            Kind::Named(self.r.pick(&["f32", "f64", "i32", "i64"]))
        } else {
            self.r.pick(&[Kind::T, Kind::T, Kind::T, F32, I32])
        };
        let mut u = self.unit();
        if self.free {
            u[0] = i32::from(k == Kind::T);
        }
        Ty::Num(k, u)
    }

    fn ty(&mut self) -> Ty {
        let Ty::Num(k, u) = self.number() else { unreachable!() };
        let len = if self.has_n && self.r.chance(70) { Len::N } else { Len::Is(3) };
        match self.r.below(10) {
            0 => Ty::Bool,
            1 | 2 => Ty::Arr(k, u, len),
            3 => Ty::Opt(k, u),
            4 | 5 if !self.free => Ty::S(k, u, len),
            _ => Ty::Num(k, u),
        }
    }

    fn literal(&mut self, k: Kind, u: Vec4) -> Toks {
        let n = 1 + self.r.below(9);
        let text = if self.class_of(k) == Class::Float { format!("({}.5", n) } else { format!("({}", n) };
        let zero = self.free && u[0] != 0;
        assert!(!zero);
        let mut t = toks![text];
        if u != ONE {
            t.push(Tok::Unit(u));
        }
        toks![t, " as ", Tok::Kind(k), ")"]
    }

    /// Any value of this type that needs no luck.
    fn simple(&mut self, k: Kind, u: Vec4) -> Toks {
        if !self.free || u[0] == 0 {
            return self.literal(k, u);
        }
        // the first parameter of these functions is a `T`
        let cast = |t: &str| match k {
            Kind::T => toks![t],
            _ => toks!["(", t, " as ", Tok::Kind(k), ")"],
        };
        let mut rest = u;
        rest[0] = 0;
        let mut out = toks!["(", self.literal(k, rest)];
        for _ in 0..u[0].abs() {
            out = toks![out, if u[0] > 0 { " * " } else { " / " }, cast("p")];
        }
        toks![out, ")"]
    }

    fn places(&mut self, t: Ty) -> Vec<Toks> {
        let mut out = Vec::new();
        for v in &self.vars {
            let n = v.name.as_str();
            if v.ty == t {
                out.push(toks![n]);
            }
            let mut element = |of: String, len: Len| {
                match len {
                    Len::N => {
                        for i in &self.below_n {
                            out.push(toks![format!("{}[{}]", of, i)]);
                        }
                        out.push(toks![format!("{}[0]", of)]);
                    }
                    Len::Is(k) => out.push(toks![format!("{}[{}]", of, k - 1)]),
                };
            };
            match v.ty {
                Ty::Arr(k, u, len) if t == Ty::Num(k, u) => element(n.to_string(), len),
                Ty::S(k, u, len) => {
                    if t == Ty::Num(k, u) {
                        element(format!("{}.xs", n), len);
                    }
                    if t == Ty::Num(k, inv(u)) {
                        out.push(toks![format!("{}.k", n)]);
                    }
                    if t == Ty::Arr(k, u, len) {
                        out.push(toks![format!("{}.xs", n)]);
                    }
                    if t == Ty::Num(I32, ONE) {
                        out.push(toks![format!("{}.n", n)]);
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// A wrong expression for a number of type `(k, u)`.
    fn wrong(&mut self, k: Kind, u: Vec4) -> Toks {
        let mut v = u;
        // `u8` and the like cannot have a unit, which only an instance can tell
        v[if self.pure_units { 0 } else { self.r.pick(&[0, 2, 3]) }] += 1;
        match self.r.below(7) {
            0 => self.simple(k, v),
            1 => self.simple(if k == F32 { I32 } else { F32 }, u),
            2 => toks!["(-", self.simple(k, u), ")"],
            3 => toks!["(", self.simple(k, u), " & ", self.simple(k, u), ")"],
            4 => toks!["sqrt(", self.simple(k, mul(u, u)), ")"],
            5 => toks!["(", self.simple(k, u), " + 1.5", Tok::Unit(if self.free { ONE } else { u }), ")"],
            _ => toks!["[", self.simple(k, u), "; 2]"],
        }
    }

    fn num(&mut self, k: Kind, u: Vec4, depth: usize) -> Toks {
        self.cost += 1;
        if let Some(n) = self.bug {
            self.bug = n.checked_sub(1);
            if n == 0 {
                self.planted = true;
                return self.wrong(k, u);
            }
        }
        let places = self.places(Ty::Num(k, u));
        if !places.is_empty() && self.r.chance(if depth == 0 { 90 } else { 30 }) {
            return self.r.pick(&places);
        }
        if depth == 0 || !small(u) {
            return self.simple(k, u);
        }
        let d = depth - 1;
        let signed = matches!(self.class_of(k), Class::Signed | Class::Float) || k == I32;
        match self.r.below(13) {
            0 | 1 => {
                let op = self.r.pick(&[" + ", " - ", " % "]);
                toks!["(", self.num(k, u, d), op, self.num(k, u, d), ")"]
            }
            2 => {
                let f = self.r.pick(&["min(", "max("]);
                toks![f, self.num(k, u, d), ", ", self.num(k, u, d), ")"]
            }
            3 | 4 => {
                let v = if has_units(k) { self.unit() } else { ONE };
                let (a, b) = (self.num(k, v, d), self.num(k, mul(u, inv(v)), d));
                toks!["(", a, " * ", b, ")"]
            }
            5 => {
                let v = if has_units(k) { self.unit() } else { ONE };
                let (a, b) = (self.num(k, mul(u, v), d), self.num(k, v, d));
                toks!["(", a, " / ", b, ")"]
            }
            6 if self.class_of(k) == Class::Float && small(mul(u, u)) && self.r.chance(50) => {
                toks!["sqrt(abs(", self.num(k, mul(u, u), d), "))"]
            }
            6 if self.class_of(k) == Class::Int && u == ONE => {
                let op = self.r.pick(&[" & ", " | ", " ^ "]);
                toks!["(", self.num(k, u, d), op, self.num(k, u, d), ")"]
            }
            6 if signed => {
                let f = self.r.pick(&["(-", "abs("]);
                toks![f, self.num(k, u, d), ")"]
            }
            7 => toks!["(if ", self.cond(d), " { ", self.num(k, u, d), " } else { ", self.num(k, u, d), " })"],
            8 => {
                let from = match k {
                    Kind::T => self.r.pick(&[F32, I32]),
                    _ if self.in_main => I32,
                    _ => Kind::T,
                };
                toks!["(", self.num(from, u, d), " as ", Tok::Kind(k), ")"]
            }
            9 => {
                let x = self.fresh();
                let o = self.value(Ty::Opt(k, u), d);
                self.vars.push(Var { name: x.clone(), ty: Ty::Num(k, u), mutable: false });
                let some = self.num(k, u, d);
                self.vars.retain(|v| v.name != x);
                toks!["(match ", o, " { Some(", x, ") => ", some, ", None => ", self.num(k, u, d), " })"]
            }
            10 => toks![self.value(Ty::Opt(k, u), d), ".unwrap_or(", self.num(k, u, d), ")"],
            _ => self.call(Ty::Num(k, u), d).unwrap_or_else(|| self.simple(k, u)),
        }
    }

    fn cond(&mut self, d: usize) -> Toks {
        let Ty::Num(k, u) = self.number() else { unreachable!() };
        let op = self.r.pick(&[" < ", " >= ", " == ", " != "]);
        toks!["(", self.num(k, u, d), op, self.num(k, u, d), ")"]
    }

    fn value(&mut self, t: Ty, depth: usize) -> Toks {
        let places = self.places(t);
        if !matches!(t, Ty::Num(..)) && !places.is_empty() && self.r.chance(60) {
            return self.r.pick(&places);
        }
        let d = depth.saturating_sub(1);
        if !matches!(t, Ty::Num(..)) && depth > 0 && self.r.chance(25) {
            if let Some(c) = self.call(t, d) {
                return c;
            }
        }
        match t {
            Ty::Num(k, u) => self.num(k, u, depth),
            Ty::Bool => self.cond(d),
            Ty::Opt(k, u) => toks!["Some(", self.num(k, u, d), ")"],
            Ty::Arr(k, u, Len::Is(3)) if self.r.chance(60) => {
                toks!["[", self.num(k, u, d), ", ", self.num(k, u, 0), ", ", self.num(k, u, 0), "]"]
            }
            Ty::Arr(k, u, Len::N) => toks!["[", self.num(k, u, d), "; ", Tok::N, "]"],
            Ty::Arr(k, u, Len::Is(n)) => toks!["[", self.num(k, u, d), format!("; {}]", n)],
            Ty::S(k, u, n) => {
                let explicit = self.r.chance(30) && self.nameable_struct(k, u);
                let xs = self.value(Ty::Arr(k, u, n), d);
                let (kk, nn) = (self.num(k, inv(u), d), self.num(I32, ONE, 0));
                toks![Tok::Struct(t, explicit), " { xs: ", xs, ", k: ", kk, ", n: ", nn, " }"]
            }
        }
    }

    /// Whether the arguments of `f` can be found from its parameters.
    fn inferable(f: &Func) -> bool {
        let (mut t, mut u, mut v, mut n) = (false, f.method, !f.uses_v, !f.uses_n);
        for _ in 0..2 {
            for (_, _, p) in &f.params {
                let (k, w, len) = match *p {
                    Ty::Num(k, w) | Ty::Opt(k, w) => (k, w, Len::Is(0)),
                    Ty::Arr(k, w, len) | Ty::S(k, w, len) => (k, w, len),
                    Ty::Bool => continue,
                };
                t |= k == Kind::T;
                n |= len == Len::N;
                u |= w[0].abs() == 1 && (v || w[1] == 0);
                v |= w[1].abs() == 1 && (u || w[0] == 0);
            }
        }
        t && u && v && n
    }

    /// A call of an earlier function with this result.
    fn call(&mut self, want: Ty, depth: usize) -> Option<Toks> {
        if self.fns.is_empty() {
            return None;
        }
        for _ in 0..8 {
            let i = self.r.below(self.fns.len());
            let f = &self.fns[i];
            if self.cost + f.cost > 3000 {
                continue;
            }
            let args = self.args_for(i, Some(want));
            let f = &self.fns[i];
            let Some(args) = args.filter(|a| a.ty(f.ret) == want) else { continue };
            return self.call_with(i, args, depth);
        }
        None
    }

    /// Arguments under which function `i` can be called here, perhaps for a
    /// certain result.
    fn args_for(&mut self, i: usize, want: Option<Ty>) -> Option<Args> {
        let ret = self.fns[i].ret;
        let mut a = Args {
            t: if self.in_main || self.r.chance(20) {
                Kind::Named(self.r.pick(&["f32", "f64", "i32", "i64", "u8", "i16", "u32"]))
            } else {
                Kind::T
            },
            u: self.unit(),
            v: self.unit(),
            n: if self.has_n && self.r.chance(50) { Len::N } else { Len::Is(self.r.pick(&[1, 2, 3, 3, 5])) },
        };
        let parts = |t: Ty| match t {
            Ty::Num(k, u) | Ty::Opt(k, u) => Some((k, u, Len::Is(0))),
            Ty::Arr(k, u, n) | Ty::S(k, u, n) => Some((k, u, n)),
            Ty::Bool => None,
        };
        if let Some((want, ret)) = want.and_then(parts).zip(parts(ret)) {
            if ret.0 == Kind::T {
                a.t = want.0;
            }
            if ret.2 == Len::N {
                a.n = want.2;
            }
            if ret.1[0].abs() == 1 {
                let mut rest = ret.1;
                rest[0] = 0;
                let u = mul(want.1, inv(a.vec(rest)));
                a.u = if ret.1[0] == 1 { u } else { inv(u) };
            }
        }
        let f = &self.fns[i];
        let (class, pure_units) = (f.class, f.pure_units);
        let mut fits = match a.t {
            Kind::T => class.holds(self.class),
            Kind::Named(k) => class.has(k),
        };
        if !fits && self.with_errors && self.r.chance(10) {
            // another planted error: an argument that breaks the bound
            self.planted = true;
            fits = true;
        }
        let fits = fits && (has_units(a.t) || pure_units && a.u == ONE && a.v == ONE);
        // a type without units in place of the caller's `T` must do as well
        let keeps = !self.pure_units || pure_units && a.u[2..] == [0, 0] && a.v[2..] == [0, 0];
        (fits && keeps && small(a.u) && small(a.v)).then_some(a)
    }

    fn call_with(&mut self, i: usize, args: Args, depth: usize) -> Option<Toks> {
        let f = &self.fns[i];
        let (params, method, free) = (f.params.clone(), f.method, f.free);
        let mut explicit = !Self::inferable(f) || self.r.chance(25);
        // what cannot be written has to be inferred
        let writable = if free { self.nameable(args.t, args.u) } else { self.nameable_struct(args.t, args.u) }
            && (!self.free || args.v[0] == 0);
        if !writable {
            if !Self::inferable(f) {
                return None;
            }
            explicit = false;
        }
        self.cost += f.cost;
        let mut out: Vec<Toks> = Vec::new();
        let mut hidden: Vec<Var> = Vec::new();
        for (_, m, t) in &params {
            if *m {
                let t = args.ty(*t);
                let k = self.vars.iter().position(|v| v.mutable && v.ty == t)?;
                // no other argument may use the variable
                let v = self.vars.remove(k);
                hidden.push(v);
            }
        }
        let mut given = hidden.clone().into_iter();
        for (_, m, t) in &params {
            if *m {
                out.push(toks!["mut ", given.next().unwrap().name]);
            } else {
                let t = args.ty(*t);
                out.push(self.value(t, depth.min(1)));
            }
        }
        self.vars.extend(hidden);
        let name = Tok::Fn(i, args, explicit);
        let list = |xs: &[Toks]| {
            let mut t = Toks::new();
            for (i, x) in xs.iter().enumerate() {
                t = toks![t, if i > 0 { ", " } else { "" }, x.clone()];
            }
            t
        };
        if !method {
            return Some(toks![name, "(", list(&out), ")"]);
        }
        let is_place = out[0].len() == 1 && matches!(&out[0][0], Tok::S(_));
        if is_place && self.r.chance(70) {
            let Tok::S(s) = &out[0][0] else { unreachable!() };
            let recv = s.trim_start_matches("mut ").to_string();
            return Some(toks![recv, ".", name, "(", list(&out[1..]), ")"]);
        }
        let s = Ty::S(args.t, args.u, args.n);
        let written = self.nameable_struct(args.t, args.u) && self.r.chance(50);
        Some(toks![Tok::Struct(s, written), "::", name, "(", list(&out), ")"])
    }

    fn stmts(&mut self, n: usize, nested: bool) -> Toks {
        let mut out = Toks::new();
        // calls change the order of the variables
        let outer: Vec<String> = self.vars.iter().map(|v| v.name.clone()).collect();
        for _ in 0..n {
            let line = match self.r.below(10) {
                0..=3 => {
                    let t = self.ty();
                    let (m, note) = (self.r.chance(60), self.r.chance(50));
                    let e = self.value(t, 2);
                    let name = self.fresh();
                    self.vars.push(Var { name: name.clone(), ty: t, mutable: m });
                    let ann = if note { toks![": ", Tok::Ty(t)] } else { Toks::new() };
                    toks![if m { "let mut " } else { "let " }, name, ann, " = ", e, ";\n"]
                }
                4..=6 => {
                    let vs: Vec<Var> = self.vars.iter().filter(|v| v.mutable).cloned().collect();
                    if vs.is_empty() {
                        continue;
                    }
                    let v = self.r.pick(&vs);
                    match v.ty {
                        Ty::Num(k, u) => {
                            let op = self.r.pick(&[" = ", " += ", " -= "]);
                            toks![v.name, op, self.num(k, u, 2), ";\n"]
                        }
                        Ty::Arr(k, u, _) => {
                            let i = self.r.pick(&["0", "1", "7"]);
                            // the value may not use the array
                            let all = self.vars.clone();
                            self.vars.retain(|w| w.name != v.name);
                            let e = self.num(k, u, 1);
                            self.vars = all;
                            toks![v.name, ".set(", i, ", ", e, ");\n"]
                        }
                        t => toks![v.name, " = ", self.value(t, 1), ";\n"],
                    }
                }
                7 if !nested && self.has_n => {
                    let i = self.fresh();
                    let before = self.cost;
                    self.below_n.push(i.clone());
                    let body = self.stmts(2, true);
                    self.below_n.pop();
                    self.cost = before + (self.cost - before) * 5;
                    toks!["for ", i, " in 0..", Tok::N, " {\n", body, "}\n"]
                }
                8 if !nested => toks!["if ", self.cond(1), " {\n", self.stmts(2, true), "}\n"],
                _ => {
                    let i = if self.fns.is_empty() { continue } else { self.r.below(self.fns.len()) };
                    if self.cost + self.fns[i].cost > 3000 {
                        continue;
                    }
                    let Some(args) = self.args_for(i, None) else { continue };
                    let saved = self.vars.clone();
                    let Some(c) = self.call_with(i, args, 1) else {
                        self.vars = saved;
                        continue;
                    };
                    let name = self.fresh();
                    let ty = args.ty(self.fns[i].ret);
                    self.vars.push(Var { name: name.clone(), ty, mutable: false });
                    toks!["let ", name, " = ", c, ";\n"]
                }
            };
            out.extend(line);
        }
        if nested {
            self.vars.retain(|v| outer.contains(&v.name));
        }
        out
    }

    fn function(&mut self) {
        self.free = self.r.chance(30);
        let method = !self.free && self.r.chance(35);
        self.class = if method {
            Class::Num
        } else {
            self.r.pick(&[Class::Num, Class::Num, Class::Signed, Class::Int, Class::Float])
        };
        self.pure_units = self.r.chance(50);
        self.has_v = self.r.chance(40);
        self.has_n = method || self.r.chance(60);
        self.in_main = false;
        self.vars.clear();
        self.cost = 1;
        let mut params: Vec<(String, bool, Ty)> = Vec::new();
        if method {
            params.push(("self".into(), self.r.chance(50), Ty::S(Kind::T, U, Len::N)));
        } else {
            // a free `T` is found from a value of just that type
            let u = if self.free { U } else { self.unit() };
            params.push(("p".into(), false, Ty::Num(Kind::T, u)));
        }
        for _ in 0..self.r.below(4) {
            let (name, m, t) = (self.fresh(), self.r.chance(25), self.ty());
            params.push((name, m, t));
        }
        for (n, m, t) in &params {
            self.vars.push(Var { name: n.clone(), ty: *t, mutable: *m });
        }
        let ret = self.ty();
        let n = 1 + self.r.below(4);
        let body = self.stmts(n, false);
        let e = self.value(ret, 2);
        self.fns.push(Func {
            class: self.class,
            free: self.free,
            pure_units: self.pure_units,
            method,
            uses_v: self.has_v,
            uses_n: self.has_n,
            params,
            ret,
            body: toks![body, "return ", e, ";\n"],
            cost: self.cost,
        });
    }

    /// `main` calls the functions with concrete arguments and prints.
    fn main(&mut self) -> Toks {
        self.free = false;
        self.in_main = true;
        self.pure_units = false;
        (self.has_v, self.has_n) = (false, false);
        let mut out = Toks::new();
        for i in 0..self.fns.len() {
            for _ in 0..4 {
                self.vars.clear();
                self.cost = 0;
                let Some(args) = self.args_for(i, None) else { continue };
                let mut line = Toks::new();
                let params = self.fns[i].params.clone();
                for (_, m, t) in &params {
                    if *m {
                        let t = args.ty(*t);
                        let e = self.value(t, 1);
                        let name = self.fresh();
                        line = toks![line, "let mut ", name.clone(), ": ", Tok::Ty(t), " = ", e, ";\n"];
                        self.vars.push(Var { name, ty: t, mutable: true });
                    }
                }
                let Some(c) = self.call_with(i, args, 1) else { continue };
                let name = self.fresh();
                line = toks![line, "let ", name.clone(), " = ", c, ";\n"];
                self.vars.push(Var { name, ty: args.ty(self.fns[i].ret), mutable: false });
                for v in self.vars.clone() {
                    let n = &v.name;
                    let shown = match v.ty {
                        Ty::Num(..) | Ty::Bool => n.clone(),
                        Ty::Arr(..) => format!("{}[0]", n),
                        Ty::Opt(..) => format!("{}.is_some()", n),
                        Ty::S(..) => format!("{0}.xs[0], {0}.k, {0}.n", n),
                    };
                    let holes = "{} ".repeat(shown.matches(", ").count() + 1);
                    line = toks![line, format!("println(\"{}\", {});\n", holes.trim_end(), shown)];
                }
                out = toks![out, line];
            }
        }
        out
    }
}

/// The generic program and its written-out copy.
fn programs(seed: usize, bug: bool) -> Option<(String, String)> {
    let mut r = Rng(seed as u64 * 7919 + 13);
    for _ in 0..20 {
        r.below(2);
    }
    let bug = bug.then(|| r.below(60));
    let mut g = Gen {
        r: &mut r,
        fns: Vec::new(),
        class: Class::Num,
        free: false,
        pure_units: false,
        has_v: false,
        has_n: false,
        in_main: false,
        vars: Vec::new(),
        below_n: Vec::new(),
        next: 0,
        cost: 0,
        bug,
        with_errors: bug.is_some(),
        planted: false,
    };
    for _ in 0..5 {
        g.function();
    }
    if bug.is_some() && !g.planted {
        return None; // the program is too short
    }
    g.bug = None;
    let main = g.main();
    let fns = g.fns;
    let mut p = Printer {
        fns: &fns,
        names: HashMap::new(),
        todo: Vec::new(),
        structs: HashMap::new(),
        struct_defs: String::new(),
    };
    let mut generic = String::from("struct S<T: Num[1], [U], const N> { xs: Array<T[U], N>, k: T[1/U], n: i32 }\n");
    for i in 0..fns.len() {
        generic.push_str(&p.function(i, None));
    }
    let _ = write!(generic, "fn main() {{\n{}}}\n", p.text(&main, None, false));
    let none = Args { t: F32, u: ONE, v: ONE, n: Len::Is(1) };
    let mut copy = format!("fn main() {{\n{}}}\n", p.text(&main, Some(&none), false));
    while let Some((f, a)) = p.todo.pop() {
        let text = p.function(f, Some(&a));
        copy.push_str(&text);
    }
    copy.push_str(&p.struct_defs);
    Some((generic, copy))
}

fn analyze(text: &str) -> Analysis {
    analyze_here("g.ty", text, &Loader::None, &Options::default())
}

fn errors(a: &Analysis) -> String {
    a.diags.items.iter().take(5).map(|d| a.file.render(d)).collect()
}

fn run(a: &Analysis, name: &str) -> String {
    let dir = std::env::temp_dir().join(format!("tachyon-generics-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let (c, exe) = (dir.join("g.c"), dir.join("g"));
    std::fs::write(&c, generate(a.program.as_ref().unwrap(), &CodegenOptions::default())).unwrap();
    let out = Command::new("cc")
        .args(["-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
        .args(["-Wno-float-equal", "-std=c11", "-O0", "-DTY_HOST"])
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
}

fn check(from: usize, cases: usize) -> Stats {
    let mut st = Stats::default();
    for seed in from..from + cases {
        let (generic, copy) = programs(seed, false).unwrap();
        let (a, b) = (analyze(&generic), analyze(&copy));
        assert!(a.ok(), "seed {}: the generic program is refused\n{}\n{}", seed, errors(&a), generic);
        assert!(b.ok(), "seed {}: the copy is refused\n{}\n{}", seed, errors(&b), copy);
        st.instances += a.program.as_ref().unwrap().fns.iter().filter(|f| f.instance_of.is_some()).count();
        if seed % 8 == 0 {
            let (x, y) = (run(&a, &format!("{}a", seed)), run(&b, &format!("{}b", seed)));
            assert!(x == y, "seed {}: the programs differ\n{}\n{}\n---\n{}\n---\n{}", seed, generic, copy, x, y);
            st.lines += x.lines().count();
        }

        let Some((generic, _)) = programs(seed, true) else { continue };
        let a = analyze(&generic);
        if a.diags.items.iter().any(|d| !d.in_instance) {
            st.refused += 1;
            continue;
        }
        assert!(a.ok(), "seed {}: the error shows only in an instance\n{}\n{}", seed, errors(&a), generic);
        st.harmless += 1;
    }
    st
}

#[test]
fn generic_programs_match_their_copies() {
    let cases: usize = std::env::var("GENERICS_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(400);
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
    let (instances, refused, harmless) = (sum(|t| t.instances), sum(|t| t.refused), sum(|t| t.harmless));
    eprintln!(
        "{} programs with {} instances; {} lines match; {} planted errors refused at the definition, {} harmless",
        cases,
        instances,
        sum(|t| t.lines),
        refused,
        harmless
    );
    assert!(instances > cases * 5 && refused > cases / 4, "the programs do not test much");
}

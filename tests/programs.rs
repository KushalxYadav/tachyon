//! Differential testing of whole programs: random programs with nested
//! control flow, aggregates and side effects are run by a reference
//! interpreter that shares no code with the compiler, and by the compiled C.
//!
//! The C is built with GCC and Clang (warnings are errors) and with the
//! address and undefined-behaviour sanitizers. `PROGRAM_CASES=N` sets the
//! number of programs.

use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::fmt::Write as _;
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze_with, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn pick<'t, T>(&mut self, xs: &'t [T]) -> &'t T {
        &xs[self.below(xs.len())]
    }
    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}

// ------------------------------------------------------------ the language

#[derive(Clone, Copy, PartialEq, Debug)]
enum T {
    I32,
    U8,
    I64,
    Bool,
    /// `enum E { A, B, C }`
    En,
    /// `Option<i32>`, `Option<S>`, `Result<i32, E>`
    Opt,
    OptS,
    Res,
    /// `Array<i32, 3>`, `Array<S, 2>`
    Arr,
    ArrS,
    S,
    P,
    /// The state machine, and a struct that holds two of them.
    M,
    D,
    /// `RingBuf<i32, 3>`
    Ring,
}

const TYPES: [T; 15] =
    [T::I32, T::U8, T::I64, T::Bool, T::En, T::Opt, T::OptS, T::Res, T::Arr, T::ArrS, T::S, T::P, T::M, T::D, T::Ring];
const INTS: [T; 3] = [T::I32, T::U8, T::I64];
const S_FIELDS: [(&str, T); 3] = [("x", T::I32), ("o", T::Opt), ("a", T::Arr)];
const P_FIELDS: [(&str, T); 4] = [("s", T::S), ("k", T::U8), ("b", T::Bool), ("e", T::En)];
const D_FIELDS: [(&str, T); 3] = [("m", T::M), ("n", T::M), ("x", T::I32)];
const VARIANTS: [&str; 3] = ["A", "B", "C"];
/// The machine shares its first state names with the variants of `E`.
const STATES: [&str; 4] = ["A", "B", "C", "D"];
const SUCC: [&[usize]; 4] = [&[1, 2], &[2], &[0, 3], &[0]];

// ------------------------------------------------------------ layout

/// The user types, and names for them. Several would run together in C if
/// `m::T` were simply spelled `m__T`, or clash with the compiler's own names.
const USER: [(T, [&str; 4]); 5] = [
    (T::En, ["E", "E", "A_", "unit"]),
    (T::S, ["S", "S", "A", "_S"]),
    (T::P, ["P", "P", "_A", "ty_A"]),
    (T::M, ["M", "M", "M_", "X_"]),
    (T::D, ["D", "D", "ty_M_", "Option_"]),
];
/// The root file and two modules, which import each other.
const MODULES: [[&str; 3]; 4] = [["", "b", "lib::x"], ["", "b", "lib::x"], ["", "b_", "b"], ["", "A", "A::A_"]];

/// How a program is written down, which must not change what it means: the
/// module of each item, and whether a function is free, a method or an
/// associated function.
#[derive(Clone, Default)]
struct Layout {
    modules: [&'static str; 3],
    /// Module and name of each of `USER`.
    types: [(usize, &'static str); 5],
    statics: usize,
    fns: Vec<FnForm>,
    /// `local[i][j]`: what module `i` calls module `j`.
    local: Vec<Vec<String>>,
    /// The module being printed.
    here: usize,
    /// Alternates between spellings that mean the same.
    spin: usize,
}

#[derive(Clone)]
struct FnForm {
    module: usize,
    /// Declared in `impl T`.
    of: Option<T>,
    /// Its first parameter is `self`.
    method: bool,
    name: String,
}

thread_local! {
    static LAYOUT: RefCell<Layout> = RefCell::default();
}

fn spin(n: usize) -> usize {
    LAYOUT.with_borrow_mut(|l| {
        l.spin = l.spin.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (l.spin >> 16) % n
    })
}

/// `item` of `module`, as the current module spells it.
fn path(module: usize, item: &str) -> String {
    LAYOUT
        .with_borrow(|l| if module == l.here { item.into() } else { format!("{}::{}", l.local[l.here][module], item) })
}

fn user(t: T) -> String {
    let i = USER.iter().position(|u| u.0 == t).unwrap();
    let (module, name) = LAYOUT.with_borrow(|l| l.types[i]);
    path(module, name)
}

fn tname(t: T) -> String {
    match t {
        T::I32 => "i32".into(),
        T::U8 => "u8".into(),
        T::I64 => "i64".into(),
        T::Bool => "bool".into(),
        T::En | T::S | T::P | T::M | T::D => user(t),
        T::Opt => "Option<i32>".into(),
        T::OptS => format!("Option<{}>", user(T::S)),
        T::Res => format!("Result<i32, {}>", user(T::En)),
        T::Arr => "Array<i32, 3>".into(),
        T::ArrS => format!("Array<{}, 2>", user(T::S)),
        T::Ring => "RingBuf<i32, 3>".into(),
    }
}

/// A random layout for `fns`.
fn layout(r: &mut Rng, fns: &[Func]) -> Layout {
    let split = !r.one_in(4);
    let module = |r: &mut Rng| if split { 1 + r.below(2) } else { 0 };
    let types = std::array::from_fn(|i| (module(r), *r.pick(&USER[i].1)));
    let mut local = Vec::new();
    for i in 0..3 {
        // some are also names of local variables, or the last path segment
        let mut pool = vec!["a", "b", "c", "d", "x", "util", "o"];
        local.push(
            (0..3).map(|j| if i == j { String::new() } else { pool.remove(r.below(pool.len())).into() }).collect(),
        );
    }
    let mut forms: Vec<FnForm> = Vec::new();
    let mut in_root: Vec<bool> = vec![true; fns.len()];
    for (i, f) in fns.iter().enumerate().rev() {
        let of = match f.params.first() {
            Some((n, t, _)) if n == "self" => Some(*t),
            _ if r.one_in(3) => Some(r.pick(&USER).0),
            _ => None,
        };
        // the root file cannot be imported, so only it can use its functions
        let calls = |g: &Func| format!("{:?}", g.body).contains(&format!("Call({},", i));
        let called = (i + 1..fns.len()).any(|j| !in_root[j] && calls(&fns[j]));
        let module = match of {
            Some(t) => types[USER.iter().position(|u| u.0 == t).unwrap()].0,
            None if !split || !called && r.one_in(2) => 0,
            None => module(r),
        };
        in_root[i] = module == 0;
        // methods may be called like fields, built-in methods and variables
        let pool: &[&str] =
            if of.is_some() { &["x", "k", "a", "len", "get", "m", "push"] } else { &["f", "g", "new", "step", "len"] };
        let mut name = r.pick(pool).to_string();
        if forms.iter().any(|g: &FnForm| g.module == module && g.of == of && g.name == name) {
            name = format!("f{}", i);
        }
        let method = f.params.first().is_some_and(|p| p.0 == "self");
        forms.insert(0, FnForm { module, of, method, name });
    }
    Layout { modules: *r.pick(&MODULES), types, statics: module(r), fns: forms, local, here: 0, spin: r.below(1 << 30) }
}

/// The source files of a program; `main` goes to the root file.
fn files(layout: Layout, fns: &[Func], main: &str) -> Files {
    LAYOUT.set(layout.clone());
    let mut out = Vec::new();
    for (m, name) in layout.modules.iter().enumerate() {
        LAYOUT.with_borrow_mut(|l| l.here = m);
        let mut src = String::new();
        for (j, other) in layout.modules.iter().enumerate().skip(1).filter(|(j, _)| *j != m) {
            let local = &layout.local[m][j];
            let short = other.rsplit("::").next() == Some(local);
            writeln!(src, "import {}{};", other, if short { String::new() } else { format!(" as {}", local) }).unwrap();
        }
        for (i, f) in fns.iter().enumerate().filter(|(i, _)| layout.fns[*i].module == m) {
            let form = &layout.fns[i];
            let ps: Vec<String> = f
                .params
                .iter()
                .map(|(n, t, by_ref)| {
                    let ty = if n == "self" { String::new() } else { format!(": {}", tname(*t)) };
                    format!("{}{}{}", if *by_ref { "mut " } else { "" }, n, ty)
                })
                .collect();
            let text = format!("pub fn {}({}) -> {} {}", form.name, ps.join(", "), tname(f.ret), block(&f.body));
            match form.of {
                Some(t) => writeln!(src, "impl {} {{\n{}\n}}", tname(t), text).unwrap(),
                None => writeln!(src, "{}", text).unwrap(),
            }
        }
        if layout.statics == m {
            writeln!(src, "pub static mut H: i32 = 7;").unwrap();
            writeln!(src, "pub static mut G: {0} = {0} {{ x: 3, o: None, a: [1, 2, 3] }};", tname(T::S)).unwrap();
        }
        for ((t, _), (_, name)) in USER.iter().zip(layout.types).filter(|(_, at)| at.0 == m) {
            let (e, s, fsm) = (tname(T::En), tname(T::S), tname(T::M));
            let text = match t {
                T::En => format!("enum {name} {{ A, B, C }}"),
                T::S => format!("struct {name} {{ x: i32, o: Option<i32>, a: Array<i32, 3> }}"),
                T::P => format!("struct {name} {{ s: {s}, k: u8, b: bool, e: {e} }}"),
                T::D => format!("struct {name} {{ m: {fsm}, n: {fsm}, x: i32 }}"),
                _ => format!(
                    "fsm {name} initial(A) {{ state A -> B | C; state B -> C; state C -> A | D; state D -> A; }}
impl {name} {{
pub fn at_1() -> {name} {{ let mut m = {name}::new(); m -> B; return m; }}
pub fn at_2() -> {name} {{ let mut m = {name}::new(); m -> C; return m; }}
pub fn at_3() -> {name} {{ let mut m = {name}::at_2(); if m == {name}::C {{ m -> D; }} return m; }}
}}"
                ),
            };
            writeln!(src, "pub {}", text).unwrap();
        }
        if m == 0 {
            src.push_str(main);
        }
        out.push((format!("{}.ty", name.replace("::", "/")), src));
    }
    LAYOUT.with_borrow_mut(|l| l.here = 0);
    out
}

/// Files by path; the first is the root.
type Files = Vec<(String, String)>;

#[derive(Clone, PartialEq, Debug)]
enum V {
    Int(i128),
    Bool(bool),
    En(usize),
    Opt(Option<Box<V>>),
    Res(Result<Box<V>, usize>),
    /// Fields or elements.
    Agg(Vec<V>),
    Ring(VecDeque<V>),
}

#[derive(Clone, Debug)]
enum Proj {
    Field(usize, &'static str),
    Elem(usize),
    /// `[i % n]` for a loop variable `i`
    Loop(String, usize),
}

#[derive(Clone, Debug)]
struct Place {
    root: String,
    path: Vec<Proj>,
}

#[derive(Clone, Debug)]
enum Arg {
    Val(X),
    Mut(Place),
}

#[derive(Clone, Debug)]
enum Pat {
    Any,
    Bind(String),
    Int(i128),
    Bool(bool),
    Variant(usize),
    State(usize),
    Some(Box<Pat>),
    None,
    Ok(Box<Pat>),
    Err(Box<Pat>),
}

#[derive(Clone, Debug)]
enum X {
    Int(i128, T),
    Bool(bool),
    Variant(usize),
    /// A machine in this state, and the state as an operand of `==`.
    Machine(usize),
    State(usize),
    Read(Place),
    Bin(&'static str, T, Box<X>, Box<X>),
    Cmp(&'static str, Box<X>, Box<X>),
    And(Box<X>, Box<X>),
    Or(Box<X>, Box<X>),
    Not(Box<X>),
    Neg(T, Box<X>),
    Cast(T, Box<X>),
    If(Box<X>, Block, Block),
    Do(Block),
    Match(Box<X>, Vec<(Pat, Block)>),
    Call(usize, Vec<Arg>),
    /// Field numbers and values, in the order they are written.
    Struct(T, Vec<(usize, X)>),
    Array(Vec<X>),
    Repeat(Box<X>, usize),
    Some(Box<X>),
    None,
    Ok(Box<X>),
    Err(Box<X>),
    Try(Box<X>),
    UnwrapOr(Box<X>, Box<X>),
    /// `is_some`, `is_none`, `is_ok`, `is_err`
    Is(&'static str, Box<X>),
    Get(Box<X>, Box<X>),
    Set(Place, Box<X>, Box<X>),
    RingNew,
    Latest(Box<X>),
    Len(Box<X>),
}

#[derive(Clone, Debug, Default)]
struct Block {
    stmts: Vec<St>,
    tail: Option<Box<X>>,
}

#[derive(Clone, Debug)]
enum St {
    Let(String, bool, Option<T>, X),
    Assign(Place, X),
    /// `place op= e`
    Update(Place, &'static str, T, X),
    Expr(X),
    Push(Place, X),
    Clear(Place),
    /// `place -> state`
    Go(Place, usize),
    /// counter name, limit, extra condition
    While(String, usize, X, Block),
    For(String, X, X, Block),
    Loop(usize, Block),
    Critical(Block),
    Break,
    Continue,
    Return(X),
}

struct Func {
    params: Vec<(String, T, bool)>,
    ret: T,
    body: Block,
    /// The statics that it uses, itself or through other functions.
    uses: Vec<String>,
}

// ------------------------------------------------------------ interpreter

enum Stop {
    Break,
    Continue,
    Return(V),
    /// The program runs for too long; it is not used.
    Fuel,
}

type R<A> = Result<A, Stop>;

fn wrap(v: i128, t: T) -> i128 {
    match t {
        T::I32 => v as i32 as i128,
        T::U8 => v as u8 as i128,
        T::I64 => v as i64 as i128,
        _ => unreachable!(),
    }
}

fn int(v: V) -> i128 {
    match v {
        V::Int(i) => i,
        _ => panic!("not an integer: {:?}", v),
    }
}

fn truth(v: V) -> bool {
    match v {
        V::Bool(b) => b,
        _ => panic!("not a bool: {:?}", v),
    }
}

fn binop(op: &str, t: T, a: i128, b: i128) -> i128 {
    let bits = [32, 8, 64][INTS.iter().position(|k| *k == t).unwrap()];
    let r = match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a.wrapping_mul(b),
        // division is total
        "/" => a.checked_div(b).unwrap_or(0),
        "%" => a.checked_rem(b).unwrap_or(0),
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "<<" => a << (b.rem_euclid(bits)),
        ">>" => a >> (b.rem_euclid(bits)),
        _ => unreachable!(),
    };
    wrap(r, t)
}

/// A `mut` parameter names a place of the caller: values are copied in and,
/// when the call returns, copied out (exclusivity makes the two equivalent).
struct Interp<'p> {
    fns: &'p [Func],
    env: Vec<(String, V)>,
    /// First variable of the running function; statics sit at 0 and 1.
    base: usize,
    fuel: u32,
}

impl Interp<'_> {
    fn slot(&self, name: &str) -> usize {
        (self.base..self.env.len())
            .rev()
            .chain((0..2).rev())
            .find(|&i| self.env[i].0 == name)
            .unwrap_or_else(|| panic!("no variable {}", name))
    }

    fn place(&mut self, p: &Place) -> &mut V {
        let path: Vec<usize> = p
            .path
            .iter()
            .map(|s| match s {
                Proj::Field(i, _) | Proj::Elem(i) => *i,
                Proj::Loop(v, n) => match &self.env[self.slot(v)].1 {
                    V::Int(i) => *i as usize % n,
                    _ => unreachable!(),
                },
            })
            .collect();
        let s = self.slot(&p.root);
        let mut v = &mut self.env[s].1;
        for i in path {
            let V::Agg(xs) = v else { panic!("not an aggregate") };
            v = &mut xs[i];
        }
        v
    }

    fn block(&mut self, b: &Block) -> R<V> {
        let depth = self.env.len();
        let r = self.block_open(b);
        self.env.truncate(depth);
        r
    }

    fn block_open(&mut self, b: &Block) -> R<V> {
        for s in &b.stmts {
            self.stmt(s)?;
        }
        match &b.tail {
            Some(t) => self.eval(t),
            None => Ok(V::Agg(Vec::new())),
        }
    }

    /// Runs a loop body; `false` ends the loop.
    fn body(&mut self, b: &Block) -> R<bool> {
        let depth = self.env.len();
        let r = self.block(b);
        self.env.truncate(depth);
        match r {
            Ok(_) | Err(Stop::Continue) => Ok(true),
            Err(Stop::Break) => Ok(false),
            Err(e) => Err(e),
        }
    }

    fn stmt(&mut self, s: &St) -> R<()> {
        match s {
            St::Let(n, _, _, x) => {
                let v = self.eval(x)?;
                self.env.push((n.clone(), v));
            }
            St::Assign(p, x) => {
                let v = self.eval(x)?;
                *self.place(p) = v;
            }
            St::Update(p, op, t, x) => {
                let old = int(self.place(p).clone());
                let v = int(self.eval(x)?);
                *self.place(p) = V::Int(binop(op, *t, old, v));
            }
            St::Expr(x) => {
                self.eval(x)?;
            }
            St::Push(p, x) => {
                let v = self.eval(x)?;
                let V::Ring(q) = self.place(p) else { unreachable!() };
                if q.len() == 3 {
                    q.pop_front();
                }
                q.push_back(v);
            }
            St::Clear(p) => *self.place(p) = V::Ring(VecDeque::new()),
            St::Go(p, to) => {
                let V::En(s) = self.place(p) else { unreachable!() };
                assert!(SUCC[*s].contains(to), "the generator made an undeclared transition");
                *s = *to;
            }
            St::While(n, max, c, b) => {
                // let mut n = 0; while n < max && c { n = n + 1; b }
                self.env.push((n.clone(), V::Int(0)));
                let at = self.env.len() - 1;
                while int(self.env[at].1.clone()) < *max as i128 && truth(self.eval(c)?) {
                    let k = int(self.env[at].1.clone());
                    self.env[at].1 = V::Int(k + 1);
                    if !self.body(b)? {
                        break;
                    }
                }
            }
            St::For(n, a, z, b) => {
                let (a, z) = (int(self.eval(a)?), int(self.eval(z)?));
                for i in a..z {
                    self.env.push((n.clone(), V::Int(i)));
                    let go = self.body(b)?;
                    self.env.pop();
                    if !go {
                        break;
                    }
                }
            }
            St::Loop(max, b) => {
                for _ in 0..*max {
                    if !self.body(b)? {
                        break;
                    }
                }
            }
            St::Critical(b) => {
                self.block(b)?;
            }
            St::Break => return Err(Stop::Break),
            St::Continue => return Err(Stop::Continue),
            St::Return(x) => {
                let v = self.eval(x)?;
                return Err(Stop::Return(v));
            }
        }
        Ok(())
    }

    fn matches(p: &Pat, v: &V, binds: &mut Vec<(String, V)>) -> bool {
        match (p, v) {
            (Pat::Any, _) => true,
            (Pat::Bind(n), _) => {
                binds.push((n.clone(), v.clone()));
                true
            }
            (Pat::Int(a), V::Int(b)) => a == b,
            (Pat::Bool(a), V::Bool(b)) => a == b,
            (Pat::Variant(a) | Pat::State(a), V::En(b)) => a == b,
            (Pat::Some(p), V::Opt(Some(v))) => Self::matches(p, v, binds),
            (Pat::None, V::Opt(o)) => o.is_none(),
            (Pat::Ok(p), V::Res(Ok(v))) => Self::matches(p, v, binds),
            (Pat::Err(p), V::Res(Err(e))) => Self::matches(p, &V::En(*e), binds),
            _ => false,
        }
    }

    fn eval(&mut self, x: &X) -> R<V> {
        if self.fuel == 0 {
            return Err(Stop::Fuel);
        }
        self.fuel -= 1;
        Ok(match x {
            X::Int(i, _) => V::Int(*i),
            X::Bool(b) => V::Bool(*b),
            X::Variant(i) | X::Machine(i) | X::State(i) => V::En(*i),
            X::Read(p) => self.place(p).clone(),
            X::Bin(op, t, a, b) => {
                let (a, b) = (int(self.eval(a)?), int(self.eval(b)?));
                V::Int(binop(op, *t, a, b))
            }
            X::Cmp(op, a, b) => {
                let (a, b) = (self.eval(a)?, self.eval(b)?);
                V::Bool(match (*op, &a, &b) {
                    ("==", ..) => a == b,
                    ("!=", ..) => a != b,
                    ("<", V::Int(a), V::Int(b)) => a < b,
                    (">=", V::Int(a), V::Int(b)) => a >= b,
                    _ => unreachable!(),
                })
            }
            X::And(a, b) => V::Bool(truth(self.eval(a)?) && truth(self.eval(b)?)),
            X::Or(a, b) => V::Bool(truth(self.eval(a)?) || truth(self.eval(b)?)),
            X::Not(a) => V::Bool(!truth(self.eval(a)?)),
            X::Neg(t, a) => V::Int(wrap(-int(self.eval(a)?), *t)),
            X::Cast(t, a) => V::Int(wrap(int(self.eval(a)?), *t)),
            X::If(c, a, b) => {
                if truth(self.eval(c)?) {
                    self.block(a)?
                } else {
                    self.block(b)?
                }
            }
            X::Do(b) => self.block(b)?,
            X::Match(s, arms) => {
                let v = self.eval(s)?;
                for (p, b) in arms {
                    let mut binds = Vec::new();
                    if Self::matches(p, &v, &mut binds) {
                        let depth = self.env.len();
                        self.env.extend(binds);
                        let r = self.block(b);
                        self.env.truncate(depth);
                        return r;
                    }
                }
                panic!("match is not exhaustive");
            }
            X::Call(f, args) => {
                let mut vals = Vec::new();
                for a in args {
                    vals.push(match a {
                        Arg::Val(x) => self.eval(x)?,
                        Arg::Mut(p) => self.place(p).clone(),
                    });
                }
                let f = &self.fns[*f];
                let (depth, base) = (self.env.len(), self.base);
                for ((n, _, _), v) in f.params.iter().zip(vals) {
                    self.env.push((n.clone(), v));
                }
                self.base = depth;
                // parameters stay reachable for the copy-out under their slot
                let r = match self.block(&f.body) {
                    Ok(_) => unreachable!("function without return"),
                    Err(Stop::Return(v)) => v,
                    Err(Stop::Fuel) => return Err(Stop::Fuel),
                    Err(_) => unreachable!("loop exit outside a loop"),
                };
                let finals: Vec<V> = self.env.drain(depth..).take(args.len()).map(|e| e.1).collect();
                self.base = base;
                for (a, v) in args.iter().zip(finals) {
                    if let Arg::Mut(p) = a {
                        *self.place(p) = v;
                    }
                }
                r
            }
            X::Struct(_, fields) => {
                let mut vals = Vec::new();
                for (i, x) in fields {
                    vals.push((*i, self.eval(x)?));
                }
                vals.sort_by_key(|v| v.0);
                V::Agg(vals.into_iter().map(|v| v.1).collect())
            }
            X::Array(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    out.push(self.eval(x)?);
                }
                V::Agg(out)
            }
            X::Repeat(x, n) => V::Agg(vec![self.eval(x)?; *n]),
            X::Some(x) => V::Opt(Some(Box::new(self.eval(x)?))),
            X::None => V::Opt(None),
            X::Ok(x) => V::Res(Ok(Box::new(self.eval(x)?))),
            X::Err(x) => match self.eval(x)? {
                V::En(e) => V::Res(Err(e)),
                _ => unreachable!(),
            },
            X::Try(x) => match self.eval(x)? {
                V::Opt(Some(v)) | V::Res(Ok(v)) => *v,
                other => return Err(Stop::Return(other)),
            },
            X::UnwrapOr(x, d) => {
                let (v, d) = (self.eval(x)?, self.eval(d)?);
                match v {
                    V::Opt(Some(v)) | V::Res(Ok(v)) => *v,
                    _ => d,
                }
            }
            X::Is(m, x) => {
                let v = self.eval(x)?;
                let full = matches!(v, V::Opt(Some(_)) | V::Res(Ok(_)));
                V::Bool(full == matches!(*m, "is_some" | "is_ok"))
            }
            X::Get(x, i) => {
                let (v, i) = (self.eval(x)?, int(self.eval(i)?));
                let at = usize::try_from(i).ok();
                V::Opt(match v {
                    V::Agg(xs) => at.and_then(|i| xs.get(i).cloned()).map(Box::new),
                    V::Ring(q) => at.and_then(|i| q.get(i).cloned()).map(Box::new),
                    _ => unreachable!(),
                })
            }
            X::Set(p, i, x) => {
                let (i, v) = (int(self.eval(i)?), self.eval(x)?);
                let V::Agg(xs) = self.place(p) else { unreachable!() };
                match usize::try_from(i).ok().and_then(|i| xs.get_mut(i)) {
                    Some(e) => {
                        *e = v;
                        V::Bool(true)
                    }
                    None => V::Bool(false),
                }
            }
            X::RingNew => V::Ring(VecDeque::new()),
            X::Latest(x) => match self.eval(x)? {
                V::Ring(q) => V::Opt(q.back().cloned().map(Box::new)),
                _ => unreachable!(),
            },
            X::Len(x) => match self.eval(x)? {
                V::Ring(q) => V::Int(q.len() as i128),
                V::Agg(xs) => V::Int(xs.len() as i128),
                _ => unreachable!(),
            },
        })
    }
}

// ------------------------------------------------------------ printer

fn place(p: &Place) -> String {
    let mut s = match p.root.as_str() {
        "G" | "H" => path(LAYOUT.with_borrow(|l| l.statics), &p.root),
        _ => p.root.clone(),
    };
    for x in &p.path {
        match x {
            Proj::Field(_, n) => write!(s, ".{}", n).unwrap(),
            Proj::Elem(i) => write!(s, "[{}]", i).unwrap(),
            Proj::Loop(v, n) => write!(s, "[{} % {}]", v, n).unwrap(),
        }
    }
    s
}

/// A variant or state where its type is known: `A`, `E::A` or `m::E::A`.
fn named(t: T, name: &str) -> String {
    if spin(2) == 0 {
        name.into()
    } else {
        format!("{}::{}", user(t), name)
    }
}

fn pat(p: &Pat) -> String {
    match p {
        Pat::Any => "_".into(),
        Pat::Bind(n) => n.clone(),
        Pat::Int(i) => i.to_string(),
        Pat::Bool(b) => b.to_string(),
        Pat::Variant(i) => named(T::En, VARIANTS[*i]),
        Pat::State(i) => named(T::M, STATES[*i]),
        Pat::Some(p) => format!("Some({})", pat(p)),
        Pat::None => "None".into(),
        Pat::Ok(p) => format!("Ok({})", pat(p)),
        Pat::Err(p) => format!("Err({})", pat(p)),
    }
}

/// Untyped literals take their type from the context, so they are used only
/// where that is plainly `i32`.
fn bare(x: &X) -> String {
    match x {
        X::Int(i, T::I32) if *i >= 0 => i.to_string(),
        _ => show(x),
    }
}

fn list(xs: &[X]) -> String {
    xs.iter().map(bare).collect::<Vec<_>>().join(", ")
}

fn block(b: &Block) -> String {
    let mut s = String::from("{\n");
    for st in &b.stmts {
        s.push_str(&stmt(st));
        s.push('\n');
    }
    if let Some(t) = &b.tail {
        s.push_str(&show(t));
        s.push('\n');
    }
    s + "}"
}

fn stmt(s: &St) -> String {
    match s {
        St::Let(n, m, t, x) => {
            let t = t.map(|t| format!(": {}", tname(t))).unwrap_or_default();
            format!("let {}{}{} = {};", if *m { "mut " } else { "" }, n, t, show(x))
        }
        St::Assign(p, x) => format!("{} = {};", place(p), show(x)),
        St::Update(p, op, _, x) => format!("{} {}= {};", place(p), op, show(x)),
        St::Expr(x) => format!("{};", show(x)),
        St::Push(p, x) => format!("{}.push({});", place(p), show(x)),
        St::Clear(p) => format!("{}.clear();", place(p)),
        St::Go(p, to) => format!("{} -> {};", place(p), named(T::M, STATES[*to])),
        St::While(n, max, c, b) => {
            let body = block(b);
            format!("let mut {n} = 0;\nwhile {n} < {max} && {} {{\n{n} = {n} + 1;\n{}", show(c), &body[2..])
        }
        St::For(n, a, z, b) => format!("for {} in {}..{} {}", n, show(a), show(z), block(b)),
        St::Loop(n, b) => format!("loop(max = {}) {}", n, block(b)),
        St::Critical(b) => format!("critical {}", block(b)),
        St::Break => "break;".into(),
        St::Continue => "continue;".into(),
        St::Return(x) => format!("return {};", show(x)),
    }
}

fn show(x: &X) -> String {
    match x {
        X::Int(i, t) => format!("({} as {})", i, tname(*t)),
        X::Bool(b) => b.to_string(),
        X::Variant(i) => format!("{}::{}", user(T::En), VARIANTS[*i]),
        X::Machine(0) => format!("{}::new()", user(T::M)),
        X::Machine(i) => format!("{}::at_{}()", user(T::M), i),
        X::State(i) => format!("{}::{}", user(T::M), STATES[*i]),
        X::Read(p) => place(p),
        X::Bin(op, _, a, b) | X::Cmp(op, a, b) => format!("({} {} {})", show(a), op, show(b)),
        X::And(a, b) => format!("({} && {})", show(a), show(b)),
        X::Or(a, b) => format!("({} || {})", show(a), show(b)),
        X::Not(a) => format!("(!{})", show(a)),
        // `-2 as u8` would be a literal that does not fit
        X::Neg(t, a) if matches!(**a, X::Int(..)) => format!("(-({} as {}))", show(a), tname(*t)),
        X::Neg(_, a) => format!("(-{})", show(a)),
        X::Cast(t, a) => format!("({} as {})", show(a), tname(*t)),
        X::If(c, a, b) => {
            let e = if b.stmts.is_empty() && b.tail.is_none() { String::new() } else { format!(" else {}", block(b)) };
            format!("if {} {}{}", show(c), block(a), e)
        }
        X::Do(b) => block(b),
        X::Match(s, arms) => {
            let mut out = format!("match {} {{\n", show(s));
            for (p, b) in arms {
                writeln!(out, "{} => {}", pat(p), block(b)).unwrap();
            }
            out + "}"
        }
        X::Call(f, args) => {
            let mut a: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Arg::Val(x) => bare(x),
                    Arg::Mut(p) => format!("mut {}", place(p)),
                })
                .collect();
            let form = LAYOUT.with_borrow(|l| l.fns[*f].clone());
            let Some(t) = form.of else { return format!("{}({})", path(form.module, &form.name), a.join(", ")) };
            // `x.f(..)` where `x` can stand before a dot in any context
            let dot = match args.first() {
                Some(Arg::Mut(p)) => Some(place(p)),
                Some(Arg::Val(x @ (X::Read(_) | X::Call(..) | X::Variant(_) | X::Machine(_)))) => Some(show(x)),
                _ => None,
            };
            match dot {
                Some(x) if form.method && spin(3) > 0 => {
                    a.remove(0);
                    format!("{}.{}({})", x, form.name, a.join(", "))
                }
                _ => format!("{}::{}({})", user(t), form.name, a.join(", ")),
            }
        }
        X::Struct(t, xs) => {
            let f: Vec<String> = xs.iter().map(|(i, x)| format!("{}: {}", sub(*t)[*i].0, bare(x))).collect();
            format!("{} {{ {} }}", tname(*t), f.join(", "))
        }
        X::Array(xs) => format!("[{}]", list(xs)),
        X::Repeat(x, n) => format!("[{}; {}]", show(x), n),
        X::Some(x) => format!("Some({})", show(x)),
        X::None => "None".into(),
        X::Ok(x) => format!("Ok({})", show(x)),
        X::Err(x) => format!("Err({})", show(x)),
        X::Try(x) => format!("{}?", show(x)),
        X::UnwrapOr(x, d) => format!("{}.unwrap_or({})", show(x), show(d)),
        X::Is(m, x) => format!("{}.{}()", show(x), m),
        X::Get(x, i) => format!("{}.get({})", show(x), show(i)),
        X::Set(p, i, x) => format!("{}.set({}, {})", place(p), show(i), show(x)),
        X::RingNew => "RingBuf::new()".into(),
        X::Latest(x) => format!("{}.latest()", show(x)),
        X::Len(x) => format!("{}.len()", show(x)),
    }
}

// ------------------------------------------------------------ generator

#[derive(Clone)]
struct Var {
    name: String,
    ty: T,
    mutable: bool,
    /// A `for` variable counting up from a constant that is not negative.
    index: bool,
}

struct Gen<'r> {
    r: &'r mut Rng,
    vars: Vec<Var>,
    fns: Vec<Func>,
    ret: T,
    fresh: usize,
    /// `break` / `continue` allowed here; `return` / `?` allowed here.
    in_loop: bool,
    can_return: bool,
    /// Variables an operand must not mention: they are passed `mut` alongside.
    taboo: Vec<String>,
    /// Statics used by the functions that the current one calls.
    uses: Vec<String>,
}

fn sub(t: T) -> &'static [(&'static str, T)] {
    match t {
        T::S => &S_FIELDS,
        T::P => &P_FIELDS,
        T::D => &D_FIELDS,
        _ => &[],
    }
}

fn boxed(x: X) -> Box<X> {
    Box::new(x)
}

impl Gen<'_> {
    /// Mostly names from a small pool, so that shadowing is common.
    fn name(&mut self) -> String {
        if self.r.one_in(2) {
            return self.r.pick(&["a", "b", "c", "d"]).to_string();
        }
        self.fresh += 1;
        format!("v{}", self.fresh)
    }

    fn places(&mut self, t: T, write: bool) -> Vec<Place> {
        let mut out = Vec::new();
        let mut seen: Vec<&str> = Vec::new();
        let mut work: Vec<(T, Place)> = Vec::new();
        let indices: Vec<String> = {
            let mut s: Vec<&str> = Vec::new();
            let mut v = Vec::new();
            for x in self.vars.iter().rev() {
                if !s.contains(&x.name.as_str()) {
                    s.push(&x.name);
                    if x.index {
                        v.push(x.name.clone());
                    }
                }
            }
            v
        };
        for v in self.vars.iter().rev() {
            if seen.contains(&v.name.as_str()) {
                continue; // shadowed
            }
            seen.push(&v.name);
            if (v.mutable || !write) && !self.taboo.contains(&v.name) {
                work.push((v.ty, Place { root: v.name.clone(), path: Vec::new() }));
            }
        }
        while let Some((ty, p)) = work.pop() {
            if ty == t {
                out.push(p.clone());
            }
            let ext = |s: Proj| {
                let mut q = p.clone();
                q.path.push(s);
                q
            };
            for (i, (n, ft)) in sub(ty).iter().enumerate() {
                work.push((*ft, ext(Proj::Field(i, n))));
            }
            let elem = match ty {
                T::Arr => (T::I32, 3),
                T::ArrS => (T::S, 2),
                _ => continue,
            };
            let s = if !indices.is_empty() && self.r.one_in(2) {
                Proj::Loop(self.r.pick(&indices).clone(), elem.1)
            } else {
                Proj::Elem(self.r.below(elem.1))
            };
            work.push((elem.0, ext(s)));
        }
        out
    }

    fn lit(&mut self, t: T) -> X {
        match t {
            T::I32 | T::I64 => {
                let small = self.r.below(9) as i128 - 2;
                let big = if t == T::I32 { i32::MIN as i128 } else { i64::MIN as i128 };
                X::Int(*self.r.pick(&[small, small, small, small, big, -(big + 1), 1000]), t)
            }
            T::U8 => X::Int(*self.r.pick(&[0, 1, 2, 7, 200, 255]), t),
            T::Bool => X::Bool(self.r.one_in(2)),
            T::En => X::Variant(self.r.below(3)),
            T::Opt | T::OptS if self.r.one_in(3) => X::None,
            T::Opt => X::Some(boxed(self.lit(T::I32))),
            T::OptS => X::Some(boxed(self.lit(T::S))),
            T::Res if self.r.one_in(3) => X::Err(boxed(self.lit(T::En))),
            T::Res => X::Ok(boxed(self.lit(T::I32))),
            T::Arr => X::Array((0..3).map(|_| self.lit(T::I32)).collect()),
            T::ArrS => X::Repeat(boxed(self.lit(T::S)), 2),
            T::S | T::P | T::D => X::Struct(t, sub(t).iter().map(|f| self.lit(f.1)).enumerate().collect()),
            T::M => X::Machine(self.r.below(4)),
            T::Ring => X::RingNew,
        }
    }

    fn call(&mut self, t: T, d: u32) -> Option<X> {
        let free = |f: &Func| !f.uses.iter().any(|g| self.taboo.contains(g));
        let fits: Vec<usize> = (0..self.fns.len()).filter(|&i| self.fns[i].ret == t && free(&self.fns[i])).collect();
        if fits.is_empty() {
            return None;
        }
        let f = *self.r.pick(&fits);
        let params: Vec<(T, bool)> = self.fns[f].params.iter().map(|p| (p.1, p.2)).collect();
        let kept = self.taboo.len();
        let mut muts = Vec::new();
        for (t, _) in params.iter().filter(|p| p.1) {
            // a static can be passed if the callee does not use it by its own name
            let ps = self.places(*t, true);
            let ps: Vec<Place> = ps.into_iter().filter(|p| !self.fns[f].uses.contains(&p.root)).collect();
            if ps.is_empty() {
                self.taboo.truncate(kept);
                return None;
            }
            let statics: Vec<Place> = ps.iter().filter(|p| p.root == "G" || p.root == "H").cloned().collect();
            let any = statics.is_empty() || self.r.one_in(2);
            let p = self.r.pick(if any { &ps } else { &statics }).clone();
            self.taboo.push(p.root.clone());
            muts.push(p);
        }
        let mut muts = muts.into_iter();
        let args = params
            .iter()
            .map(
                |(t, m)| if *m { Arg::Mut(muts.next().unwrap()) } else { Arg::Val(self.expr(*t, d.saturating_sub(1))) },
            )
            .collect();
        self.taboo.truncate(kept);
        self.uses.extend(self.fns[f].uses.iter().cloned());
        Some(X::Call(f, args))
    }

    /// A block that yields a `t`.
    fn value_block(&mut self, t: T, d: u32) -> Block {
        let depth = self.vars.len();
        let mut stmts = Vec::new();
        for _ in 0..self.r.below(3) {
            self.stmt(d, &mut stmts);
        }
        let tail = self.expr(t, d);
        self.vars.truncate(depth);
        Block { stmts, tail: Some(boxed(tail)) }
    }

    fn pats(&mut self, t: T) -> Vec<(Pat, Vec<(String, T)>)> {
        let n = self.name();
        let last = |r: &mut Rng, n: String, t: T| {
            if r.one_in(2) {
                (Pat::Any, vec![])
            } else {
                (Pat::Bind(n.clone()), vec![(n, t)])
            }
        };
        match t {
            T::Bool => vec![(Pat::Bool(true), vec![]), (Pat::Bool(false), vec![])],
            T::En if self.r.one_in(2) => (0..3).rev().map(|i| (Pat::Variant(i), vec![])).collect(),
            T::En => vec![(Pat::Variant(self.r.below(3)), vec![]), last(self.r, n, t)],
            T::M if self.r.one_in(2) => (0..4).rev().map(|i| (Pat::State(i), vec![])).collect(),
            T::M => vec![(Pat::State(self.r.below(4)), vec![]), last(self.r, n, t)],
            T::Opt | T::OptS => {
                let inner = if t == T::Opt { T::I32 } else { T::S };
                let some = (Pat::Some(Box::new(Pat::Bind(n.clone()))), vec![(n, inner)]);
                match self.r.below(4) {
                    0 => vec![some, (Pat::None, vec![])],
                    1 => vec![(Pat::None, vec![]), some],
                    2 if t == T::Opt => {
                        vec![(Pat::Some(Box::new(Pat::Int(self.r.below(4) as i128))), vec![]), some, (Pat::Any, vec![])]
                    }
                    _ => vec![some, (Pat::Any, vec![])],
                }
            }
            T::Res => {
                let ok = (Pat::Ok(Box::new(Pat::Bind(n.clone()))), vec![(n, T::I32)]);
                let m = self.name();
                match self.r.below(3) {
                    0 => vec![ok, (Pat::Err(Box::new(Pat::Any)), vec![])],
                    1 => vec![(Pat::Err(Box::new(Pat::Bind(m.clone()))), vec![(m, T::En)]), ok],
                    _ => {
                        let v = Pat::Err(Box::new(Pat::Variant(self.r.below(3))));
                        vec![(v, vec![]), ok, (Pat::Err(Box::new(Pat::Any)), vec![])]
                    }
                }
            }
            _ => vec![(Pat::Int(0), vec![]), (Pat::Int(1 + self.r.below(4) as i128), vec![]), last(self.r, n, t)],
        }
    }

    fn matching(&mut self, d: u32, mut arm: impl FnMut(&mut Self) -> Block) -> X {
        let st = *self.r.pick(&[T::I32, T::U8, T::Bool, T::En, T::M, T::Opt, T::OptS, T::Res]);
        let s = match st {
            T::Opt | T::OptS | T::Res => self.recv(st, d.min(1)),
            _ => self.expr(st, d.min(1)),
        };
        let arms = self
            .pats(st)
            .into_iter()
            .map(|(p, binds)| {
                let depth = self.vars.len();
                for (name, ty) in binds {
                    self.vars.push(Var { name, ty, mutable: false, index: false });
                }
                let b = arm(self);
                self.vars.truncate(depth);
                (p, b)
            })
            .collect();
        X::Match(boxed(s), arms)
    }

    fn expr(&mut self, t: T, d: u32) -> X {
        if d == 0 || self.r.one_in(4) {
            let ps = self.places(t, false);
            if !ps.is_empty() && !self.r.one_in(4) {
                return X::Read(self.r.pick(&ps).clone());
            }
            if d == 0 {
                return self.lit(t);
            }
        }
        if self.r.one_in(4) {
            if let Some(c) = self.call(t, d) {
                return c;
            }
        }
        let e = d - 1;
        if self.taboo.is_empty() {
            match self.r.below(14) {
                0 => {
                    let c = self.expr(T::Bool, e);
                    return X::If(boxed(c), self.value_block(t, e), self.value_block(t, e));
                }
                1 => return self.matching(e, |g| g.value_block(t, e)),
                2 => return X::Do(self.value_block(t, e)),
                _ => {}
            }
        }
        if self.can_return && self.r.one_in(8) {
            let from = match (self.ret, t) {
                (T::Opt, T::S) => Some(T::OptS),
                (T::Opt, T::I32) => Some(T::Opt),
                (T::OptS, T::I32) => Some(T::Opt),
                (T::OptS, T::S) => Some(T::OptS),
                (T::Res, T::I32) => Some(T::Res),
                _ => None,
            };
            if let Some(f) = from {
                return X::Try(boxed(self.recv(f, e)));
            }
        }
        match t {
            T::I32 | T::U8 | T::I64 => match self.r.below(9) {
                0 => {
                    let f = *self.r.pick(&INTS);
                    if f == t {
                        return X::Neg(T::I32, boxed(self.expr(T::I32, e))).cast(t);
                    }
                    X::Cast(t, boxed(self.expr(f, e)))
                }
                1 if t == T::I32 => X::UnwrapOr(boxed(self.recv(T::Opt, e)), boxed(self.expr(t, e))),
                2 if t == T::I32 => X::UnwrapOr(boxed(self.recv(T::Res, e)), boxed(self.expr(t, e))),
                3 if t == T::I32 => {
                    let r = *self.r.pick(&[T::Ring, T::Arr]);
                    let p = self.places(r, false);
                    if p.is_empty() || self.r.one_in(3) {
                        let xs = (0..3).map(|_| self.expr(T::I32, e)).collect();
                        return X::Len(boxed(X::Array(xs)));
                    }
                    X::Len(boxed(X::Read(self.r.pick(&p).clone())))
                }
                _ => {
                    let op = *self.r.pick(&["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "+", "-"]);
                    X::Bin(op, t, boxed(self.expr(t, e)), boxed(self.expr(t, e)))
                }
            },
            T::Bool => match self.r.below(8) {
                0 => X::And(boxed(self.expr(t, e)), boxed(self.expr(t, e))),
                1 => X::Or(boxed(self.expr(t, e)), boxed(self.expr(t, e))),
                2 => X::Not(boxed(self.expr(t, e))),
                3 => X::Is(self.r.pick(&["is_some", "is_none"]), boxed(self.recv(T::Opt, e))),
                4 => X::Is(self.r.pick(&["is_ok", "is_err"]), boxed(self.recv(T::Res, e))),
                5 => {
                    let k = *self.r.pick(&[T::Arr, T::ArrS]);
                    let ps = self.places(k, true);
                    if ps.is_empty() {
                        return self.lit(t);
                    }
                    let p = self.r.pick(&ps).clone();
                    self.taboo.push(p.root.clone());
                    let i = self.expr(T::I32, e.min(1));
                    let v = self.expr(if k == T::Arr { T::I32 } else { T::S }, e);
                    self.taboo.pop();
                    X::Set(p, boxed(i), boxed(v))
                }
                6 if self.r.one_in(2) => {
                    let (m, s) = (boxed(self.expr(T::M, e)), boxed(X::State(self.r.below(4))));
                    let op = self.r.pick(&["==", "!="]);
                    if self.r.one_in(3) {
                        X::Cmp(op, s, m)
                    } else {
                        X::Cmp(op, m, s)
                    }
                }
                6 => X::Cmp(self.r.pick(&["==", "!="]), boxed(self.expr(T::En, e)), boxed(self.expr(T::En, e))),
                _ => {
                    let k = *self.r.pick(&INTS);
                    X::Cmp(self.r.pick(&["==", "!=", "<", ">="]), boxed(self.expr(k, e)), boxed(self.expr(k, e)))
                }
            },
            T::Opt | T::OptS => {
                let (from, inner) = if t == T::Opt { (T::Arr, T::I32) } else { (T::ArrS, T::S) };
                let from = if t == T::Opt && self.r.one_in(2) { T::Ring } else { from };
                let ps = self.places(from, false);
                if ps.is_empty() || self.r.one_in(2) {
                    return X::Some(boxed(self.expr(inner, e)));
                }
                let p = boxed(X::Read(self.r.pick(&ps).clone()));
                if from == T::Ring && self.r.one_in(2) {
                    return X::Latest(p);
                }
                X::Get(p, boxed(self.expr(T::I32, e.min(1))))
            }
            T::Res if self.r.one_in(4) => X::Err(boxed(self.expr(T::En, e))),
            T::Res => X::Ok(boxed(self.expr(T::I32, e))),
            T::Arr => X::Array((0..3).map(|_| self.expr(T::I32, e)).collect()),
            T::ArrS if self.r.one_in(2) => X::Repeat(boxed(self.expr(T::S, e)), 2),
            T::ArrS => X::Array((0..2).map(|_| self.expr(T::S, e)).collect()),
            T::S | T::P | T::D => {
                let mut fields: Vec<(usize, X)> = sub(t).iter().map(|f| self.expr(f.1, e)).enumerate().collect();
                if self.r.one_in(2) {
                    let k = self.r.below(fields.len());
                    fields.rotate_left(k);
                    fields.swap(0, 1);
                }
                X::Struct(t, fields)
            }
            T::En | T::M | T::Ring => self.lit(t),
        }
    }

    /// A method receiver: its type must be known without context.
    fn recv(&mut self, t: T, d: u32) -> X {
        let ps = self.places(t, false);
        if self.r.one_in(2) {
            if let Some(c) = self.call(t, d) {
                return c;
            }
        }
        if !ps.is_empty() {
            return X::Read(self.r.pick(&ps).clone());
        }
        // a call-free fallback with a full type: an element of a literal array
        X::Get(boxed(X::Array(vec![self.lit(T::I32), self.lit(T::I32), self.lit(T::I32)])), boxed(self.lit(T::I32)))
            .into_type(t)
    }

    fn block(&mut self, d: u32) -> Block {
        let depth = self.vars.len();
        let mut stmts = Vec::new();
        for _ in 0..1 + self.r.below(3) {
            self.stmt(d, &mut stmts);
        }
        if self.in_loop && self.r.one_in(5) {
            stmts.push(if self.r.one_in(2) { St::Break } else { St::Continue });
        } else if self.can_return && self.r.one_in(8) {
            stmts.push(St::Return(self.expr(self.ret, d)));
        }
        self.vars.truncate(depth);
        Block { stmts, tail: None }
    }

    fn loop_body(&mut self, d: u32) -> Block {
        let was = std::mem::replace(&mut self.in_loop, true);
        let b = self.block(d);
        self.in_loop = was;
        b
    }

    /// `H = H * 31 + e`: makes the value and the order of `e` observable.
    fn observe(&mut self, d: u32) -> St {
        let e = self.expr(T::I32, d);
        let h = Place { root: "H".into(), path: vec![] };
        let mixed = X::Bin("*", T::I32, boxed(X::Read(h.clone())), boxed(X::Int(31, T::I32)));
        St::Assign(h, X::Bin("+", T::I32, boxed(mixed), boxed(e)))
    }

    fn stmt(&mut self, d: u32, out: &mut Vec<St>) {
        let e = d.saturating_sub(1);
        let s = match self.r.below(if d == 0 { 12 } else { 21 }) {
            0..=2 => {
                let t = *self.r.pick(&TYPES);
                let x = self.expr(t, d);
                let (name, mutable) = (self.name(), t == T::Ring || !self.r.one_in(3));
                self.vars.push(Var { name: name.clone(), ty: t, mutable, index: false });
                St::Let(name, mutable, Some(t), x)
            }
            3..=5 => {
                let t = *self.r.pick(&TYPES);
                let ps = self.places(t, true);
                if ps.is_empty() {
                    return;
                }
                let p = self.r.pick(&ps).clone();
                match t {
                    T::M => return self.transition(p, d, out),
                    T::D => return, // machines cannot be assigned
                    T::Ring if self.r.one_in(6) => St::Clear(p),
                    T::Ring => {
                        self.taboo.push(p.root.clone());
                        let x = self.expr(T::I32, d);
                        self.taboo.pop();
                        St::Push(p, x)
                    }
                    T::I32 | T::U8 | T::I64 if self.r.one_in(2) => {
                        St::Update(p, self.r.pick(&["+", "-", "*"]), t, self.expr(t, d))
                    }
                    _ => St::Assign(p, self.expr(t, d)),
                }
            }
            6..=9 => self.observe(d),
            10 | 11 => {
                let ps = self.places(T::M, true);
                if !ps.is_empty() {
                    let p = self.r.pick(&ps).clone();
                    self.transition(p, d, out);
                }
                return;
            }
            12 | 13 => {
                let c = self.expr(T::Bool, e);
                let a = self.block(e);
                let b = if self.r.one_in(2) { self.block(e) } else { Block::default() };
                St::Expr(X::If(boxed(c), a, b))
            }
            14 => St::Expr(self.matching(e, |g| g.block(e))),
            15 | 16 => {
                let constant = self.r.one_in(2);
                let (a, z) = if constant {
                    (X::Int(self.r.below(2) as i128, T::I32), X::Int(self.r.below(5) as i128, T::I32))
                } else {
                    let z = X::Bin("%", T::I32, boxed(self.expr(T::I32, e)), boxed(X::Int(4, T::I32)));
                    (X::Int(0, T::I32), z)
                };
                let name = self.name();
                self.vars.push(Var { name: name.clone(), ty: T::I32, mutable: false, index: constant });
                let b = self.loop_body(e);
                self.vars.pop();
                St::For(name, a, z, b)
            }
            17 => {
                self.fresh += 1;
                let n = format!("w{}", self.fresh);
                let c = self.expr(T::Bool, e);
                St::While(n, 1 + self.r.below(4), c, self.loop_body(e))
            }
            18 => St::Loop(1 + self.r.below(4), self.loop_body(e)),
            _ => {
                let was = (self.in_loop, self.can_return);
                (self.in_loop, self.can_return) = (false, false);
                let b = self.block(e);
                (self.in_loop, self.can_return) = was;
                St::Critical(b)
            }
        };
        out.push(s);
    }

    /// Declared steps from state `s` of `p`, with unrelated work in between.
    fn steps(&mut self, p: &Place, mut s: usize, d: u32, out: &mut Vec<St>) {
        for _ in 0..1 + self.r.below(3) {
            s = *self.r.pick(SUCC[s]);
            out.push(St::Go(p.clone(), s));
            if self.r.one_in(3) {
                self.taboo.push(p.root.clone());
                out.push(self.observe(d.min(1)));
                self.taboo.pop();
            }
        }
    }

    /// A block that runs only when `p` is in state `s`.
    fn known(&mut self, p: &Place, s: usize, d: u32) -> Block {
        let mut stmts = Vec::new();
        self.steps(p, s, d, &mut stmts);
        if d > 0 && self.r.one_in(2) {
            stmts.extend(self.block(d - 1).stmts);
        }
        Block { stmts, tail: None }
    }

    /// Moves the machine `p`, wherever the code proves its state.
    fn transition(&mut self, p: Place, d: u32, out: &mut Vec<St>) {
        let s = self.r.below(4);
        let read = boxed(X::Read(p.clone()));
        let is = |op| X::Cmp(op, read.clone(), boxed(X::State(s)));
        let e = d.saturating_sub(1);
        match self.r.below(5) {
            0 | 1 => {
                let n = if self.r.one_in(3) { 1 + self.r.below(3) } else { 4 };
                let mut arms: Vec<(Pat, Block)> = (0..n).map(|s| (Pat::State(s), self.known(&p, s, e))).collect();
                if n < 4 {
                    arms.push((Pat::Any, if d > 0 { self.block(e) } else { Block::default() }));
                }
                out.push(St::Expr(X::Match(read, arms)));
            }
            2 => {
                let mut c = is("==");
                if self.r.one_in(2) {
                    self.taboo.push(p.root.clone());
                    let more = boxed(self.expr(T::Bool, d.min(1)));
                    self.taboo.pop();
                    c = if self.r.one_in(2) { X::And(boxed(c), more) } else { X::And(more, boxed(c)) };
                }
                let b = if d > 0 && self.r.one_in(2) { self.block(e) } else { Block::default() };
                out.push(St::Expr(X::If(boxed(c), self.known(&p, s, e), b)));
            }
            3 => {
                let b = if d > 0 { self.block(e) } else { Block { stmts: vec![self.observe(0)], tail: None } };
                out.push(St::Expr(X::If(boxed(is("!=")), b, self.known(&p, s, e))));
            }
            _ if self.in_loop || self.can_return => {
                // the rest of the block runs only in state `s`
                let leave = if !self.in_loop || self.can_return && self.r.one_in(2) {
                    St::Return(self.expr(self.ret, d.min(1)))
                } else {
                    [St::Break, St::Continue][self.r.below(2)].clone()
                };
                out.push(St::Expr(X::If(boxed(is("!=")), Block { stmts: vec![leave], tail: None }, Block::default())));
                self.steps(&p, s, d, out);
            }
            _ => {}
        }
    }

    fn func(&mut self) {
        self.vars = vec![
            Var { name: "H".into(), ty: T::I32, mutable: true, index: false },
            Var { name: "G".into(), ty: T::S, mutable: true, index: false },
        ];
        if self.r.one_in(3) {
            self.vars.clear(); // can be called with them
        }
        self.ret = *self.r.pick(&TYPES[..14]);
        let mut params = Vec::new();
        for i in 0..self.r.below(4) {
            let (mut t, mut m) = (*self.r.pick(&TYPES), self.r.one_in(2));
            if i == 0 && self.r.one_in(3) {
                (t, m) = (*self.r.pick(&[T::M, T::D]), true);
            }
            let method = i == 0 && USER.iter().any(|u| u.0 == t) && !self.r.one_in(4);
            let name = if method { "self".into() } else { ["a", "p1", "p2", "p3"][i].to_string() };
            self.vars.push(Var { name: name.clone(), ty: t, mutable: m, index: false });
            params.push((name, t, m));
        }
        let mut stmts = Vec::new();
        for _ in 0..1 + self.r.below(5) {
            self.stmt(3, &mut stmts);
        }
        stmts.push(St::Return(self.expr(self.ret, 2)));
        let body = Block { stmts, tail: None };
        let mut uses = std::mem::take(&mut self.uses);
        let text = format!("{:?}", body);
        uses.extend(["G", "H"].iter().filter(|g| text.contains(&format!("root: \"{}\"", g))).map(|g| g.to_string()));
        self.fns.push(Func { params, ret: self.ret, body, uses });
    }
}

impl X {
    fn cast(self, t: T) -> X {
        X::Cast(t, boxed(self))
    }
    /// Turns an `Option<i32>` expression into one of type `t`.
    fn into_type(self, t: T) -> X {
        match t {
            T::Opt => self,
            T::OptS => X::Some(boxed(X::Struct(
                T::S,
                vec![(0, X::Int(4, T::I32)), (1, self), (2, X::Repeat(boxed(X::Int(2, T::I32)), 3))],
            ))),
            // `Result` has no constructor whose type is known on its own
            _ => X::Call(0, vec![Arg::Val(self)]),
        }
    }
}

// ------------------------------------------------------------ driver

/// Printable leaves of a value held in `path`.
fn leaves(t: T, path: &str, v: &V, src: &mut Vec<String>, want: &mut Vec<String>) {
    match (t, v) {
        (_, V::Int(i)) => {
            src.push(path.into());
            want.push(i.to_string());
        }
        (_, V::Bool(b)) => {
            src.push(path.into());
            want.push(b.to_string());
        }
        (T::M, V::En(i)) => {
            src.push(path.into());
            want.push(STATES[*i].into());
        }
        (_, V::En(i)) => {
            src.push(path.into());
            want.push(VARIANTS[*i].into());
        }
        (T::OptS, V::Opt(o)) => {
            src.push(format!("{}.is_some()", path));
            want.push(o.is_some().to_string());
            if let Some(v) = o {
                let d = format!("{} {{ x: 0, o: None, a: [0; 3] }}", user(T::S));
                leaves(T::S, &format!("{}.unwrap_or({})", path, d), v, src, want);
            }
        }
        (_, V::Opt(o)) => {
            src.push(format!("{}.is_some()", path));
            want.push(o.is_some().to_string());
            if let Some(v) = o {
                leaves(T::I32, &format!("{}.unwrap_or(-77)", path), v, src, want);
            }
        }
        (_, V::Res(r)) => {
            src.push(format!("code({})", path));
            want.push(match r {
                Ok(v) => int((**v).clone()).to_string(),
                Err(e) => (-1000 - *e as i128).to_string(),
            });
        }
        (T::Ring, V::Ring(q)) => {
            src.push(format!("{}.len()", path));
            want.push(q.len().to_string());
            for (i, v) in q.iter().enumerate() {
                src.push(format!("{}.get({}).unwrap_or(-77)", path, i));
                want.push(int(v.clone()).to_string());
            }
        }
        (T::Arr | T::ArrS, V::Agg(xs)) => {
            for (i, x) in xs.iter().enumerate() {
                let et = if t == T::Arr { T::I32 } else { T::S };
                leaves(et, &format!("{}[{}]", path, i), x, src, want);
            }
        }
        (_, V::Agg(xs)) => {
            for ((n, ft), x) in sub(t).iter().zip(xs) {
                leaves(*ft, &format!("{}.{}", path, n), x, src, want);
            }
        }
        _ => unreachable!(),
    }
}

/// A random program: its files and the output it must print.
fn program(seed: u64) -> (Files, String) {
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5eed);
    r.below(2);
    // f0: Option<i32> -> Result<i32, E>, always there (see `into_type`)
    let a = Place { root: "a".into(), path: vec![] };
    let arms = vec![
        (Pat::Some(Box::new(Pat::Bind("v".into()))), {
            let v = X::Read(Place { root: "v".into(), path: vec![] });
            Block { stmts: vec![St::Return(X::Ok(boxed(v)))], tail: None }
        }),
        (Pat::None, Block { stmts: vec![St::Return(X::Err(boxed(X::Variant(1))))], tail: None }),
    ];
    let f0 = Func {
        params: vec![("a".into(), T::Opt, false)],
        ret: T::Res,
        body: Block { stmts: vec![St::Expr(X::Match(boxed(X::Read(a)), arms))], tail: None },
        uses: vec![],
    };
    let mut g = Gen {
        r: &mut r,
        vars: vec![],
        fns: vec![f0],
        ret: T::I32,
        fresh: 0,
        in_loop: false,
        can_return: true,
        taboo: vec![],
        uses: vec![],
    };
    for _ in 0..6 {
        g.func();
    }
    g.vars.clear();
    let inputs: Vec<Vec<X>> = (0..g.fns.len())
        .map(|i| {
            let ts: Vec<T> = g.fns[i].params.iter().map(|p| p.1).collect();
            ts.into_iter().map(|t| g.lit(t)).collect()
        })
        .collect();
    let fns = std::mem::take(&mut g.fns);

    let layout = layout(&mut r, &fns);
    LAYOUT.set(layout.clone());
    let g0 = V::Agg(vec![V::Int(3), V::Opt(None), V::Agg(vec![V::Int(1), V::Int(2), V::Int(3)])]);
    let mut m = Interp { fns: &fns, env: vec![("H".into(), V::Int(7)), ("G".into(), g0)], base: 2, fuel: 0 };
    let (mut main, mut want) = (String::new(), String::new());
    for (i, f) in fns.iter().enumerate() {
        // run on a copy of the state: a call that takes too long is left out
        let saved = m.env.clone();
        m.fuel = 60_000;
        let mut args = Vec::new();
        let mut lets = String::new();
        for (k, ((_, t, by_ref), x)) in f.params.iter().zip(&inputs[i]).enumerate() {
            let n = format!("m{}_{}", i, k);
            writeln!(lets, "let {}{}: {} = {};", if *by_ref { "mut " } else { "" }, n, tname(*t), show(x)).unwrap();
            let v = m.eval(x).unwrap_or_else(|_| unreachable!());
            m.env.push((n.clone(), v));
            let p = Place { root: n, path: vec![] };
            args.push(if *by_ref { Arg::Mut(p) } else { Arg::Val(X::Read(p)) });
        }
        let call = X::Call(i, args);
        let v = match m.eval(&call) {
            Ok(v) => v,
            Err(_) => {
                m.env = saved;
                continue;
            }
        };
        let (mut paths, mut vals) = (Vec::new(), Vec::new());
        leaves(f.ret, &format!("r{}", i), &v, &mut paths, &mut vals);
        for (k, (_, t, by_ref)) in f.params.iter().enumerate() {
            if *by_ref {
                let n = format!("m{}_{}", i, k);
                let v = m.env[m.slot(&n)].1.clone();
                leaves(*t, &n, &v, &mut paths, &mut vals);
            }
        }
        leaves(T::I32, &path(layout.statics, "H"), &m.env[0].1.clone(), &mut paths, &mut vals);
        leaves(T::S, &path(layout.statics, "G"), &m.env[1].1.clone(), &mut paths, &mut vals);
        writeln!(main, "{}let r{} = {};", lets, i, show(&call)).unwrap();
        for (p, v) in paths.iter().zip(&vals) {
            writeln!(main, "println(\"{} {{}}\", {});", i, p).unwrap();
            writeln!(want, "{} {}", i, v).unwrap();
        }
        m.env.truncate(2);
    }
    let e = tname(T::En);
    let code = format!(
        "fn code(r: Result<i32, {e}>) -> i32 {{ match r {{ Ok(v) => {{ return v; }} Err(e) => {{ \
         if e == {e}::A {{ return -1000; }} if e == {e}::B {{ return -1001; }} return -1002; }} }} }}\n"
    );
    (files(layout, &fns, &format!("{}fn main() {{\n{}}}\n", code, main)), want)
}

fn run(dir: &std::path::Path, cc: &str, flags: &[&str]) -> Result<String, String> {
    let exe = dir.join("p");
    let out = Command::new(cc)
        .args(["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
        .args(["-DTY_HOST"])
        .args(flags)
        .arg(dir.join("p.c"))
        .args(["-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    if !out.status.success() {
        return Err(format!("does not compile:\n{}", String::from_utf8_lossy(&out.stderr)));
    }
    let out = Command::new("timeout").arg("20").arg(&exe).output().unwrap();
    if !out.status.success() {
        return Err(format!("{}:\n{}", out.status, String::from_utf8_lossy(&out.stderr)));
    }
    Ok(String::from_utf8(out.stdout).unwrap())
}

/// Builds `src` with every compiler at hand and compares what it prints.
fn compare(dir: &std::path::Path, files: &Files, want: &str, clang: bool) -> Result<(), String> {
    let modules: HashMap<String, String> = files[1..].iter().cloned().collect();
    let a = analyze_with("p.ty", &files[0].1, Loader::Map(modules), &Options::default());
    if !a.ok() {
        return if a.diags.items.iter().all(|d| d.code == "E2018") {
            Ok(()) // an operand that always returns
        } else {
            Err(format!("rejected\n{}", a.file.render_all(&a.diags)))
        };
    }
    let c = generate(a.program.as_ref().unwrap(), &CodegenOptions::default());
    std::fs::write(dir.join("p.c"), c).unwrap();
    let mut builds: Vec<(&str, Vec<&str>)> =
        vec![("cc", vec!["-O2"]), ("cc", vec!["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])];
    if clang {
        builds.push(("clang", vec!["-O2"]));
    }
    for (cc, flags) in builds {
        let what = match run(dir, cc, &flags) {
            Ok(got) if got == want => continue,
            Ok(got) => {
                let d = got.lines().zip(want.lines()).position(|(a, b)| a != b);
                let line = |s: &str| d.and_then(|i| s.lines().nth(i).map(str::to_string));
                format!("line {:?}: got {:?}, want {:?}", d, line(&got), line(want))
            }
            Err(e) => e,
        };
        let src: Vec<String> = files.iter().map(|(n, s)| format!("// ---- {}\n{}", n, s)).collect();
        return Err(format!("{} {}: {}\n{}", cc, flags.join(" "), what, src.join("\n")));
    }
    Ok(())
}

/// Checks programs `0..n` of a generator on four threads.
fn check_all(what: &str, n: u64, program: fn(u64) -> (Files, String)) {
    let clang = Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success());
    let failures: Vec<String> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4)
            .map(|w| {
                sc.spawn(move || {
                    let dir = std::env::temp_dir().join(format!("tachyon-{}-{}-{}", what, std::process::id(), w));
                    std::fs::create_dir_all(&dir).unwrap();
                    let mut bad = Vec::new();
                    for seed in (w..n).step_by(4) {
                        let (files, want) = program(seed);
                        if let Err(e) = compare(&dir, &files, &want, clang) {
                            bad.push(format!("seed {}: {}", seed, e));
                        }
                    }
                    let _ = std::fs::remove_dir_all(&dir);
                    bad
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(failures.is_empty(), "{} of {} programs failed:\n{}", failures.len(), n, failures.join("\n\n"));
}

fn cases(default: u64) -> u64 {
    std::env::var("PROGRAM_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

#[test]
fn compiled_programs_match_the_reference_interpreter() {
    check_all("programs", cases(60), program);
}

// ---------------------------------------------------------- untyped literals

/// An expression over untyped literals, with the value it has in type `ty`.
/// `h` is a parameter that is always 1, and `w` one of type `ty`.
fn untyped(r: &mut Rng, ty: &str, w: i128, d: u32) -> (String, i128) {
    let float = ty.starts_with('f');
    if d == 0 || r.one_in(6) {
        if r.one_in(5) {
            return ("w".into(), w);
        }
        let v = extreme(r, ty);
        return if float && !r.one_in(4) { (format!("{}.0", v), v) } else { (v.to_string(), v) };
    }
    let (a, va) = untyped(r, ty, w, d - 1);
    let (b, vb) = untyped(r, ty, w, d - 1);
    match r.below(14) {
        0 => (format!("[{}, {}][0]", a, b), va),
        1 => (format!("[{}, {}][1]", a, b), vb),
        2 => (format!("[{}; 3][2]", a), va),
        3 => (format!("[{}, {}].get(h).unwrap_or({})", b, a, b), va),
        4 => (format!("[{}, {}].get(h + 1).unwrap_or({})", b, b, a), va),
        5 => (format!("Some({}).unwrap_or({})", a, b), va),
        6 => (format!("(if h == 1 {{ {} }} else {{ {} }})", a, b), va),
        7 => (format!("(if h == 0 {{ {} }} else {{ {} }})", a, b), vb),
        8 => (format!("(match h {{ 1 => {}, _ => {} }})", a, b), va),
        9 => (format!("{{ {} }}", a), va),
        10 => (format!("({} + 0)", a), va),
        11 => (format!("[[{}, {}], [{}, {}]][1][0]", b, b, a, b), va),
        12 => (format!("Some([{}, {}]).unwrap_or([{}, {}])[1]", b, a, b, b), va),
        _ => (format!("(if h == 1 {{ Some({}) }} else {{ [{}].get(h) }}).unwrap_or({})", a, b, b), va),
    }
}

/// A value that the default literal type mostly cannot hold.
fn extreme(r: &mut Rng, ty: &str) -> i128 {
    let off = r.below(9) as i128;
    let (lo, hi) = match ty {
        "u8" => (0, 255),
        "u16" => (0, 65_535),
        "u32" => (0, u32::MAX as i128),
        "u64" => (0, u64::MAX as i128),
        "i8" => (-127, 127),
        "i16" => (-32_767, 32_767),
        "i32" => (-(i32::MAX as i128), i32::MAX as i128),
        "i64" => (-(i64::MAX as i128), i64::MAX as i128),
        "f32" => (0, 1 << 24),
        _ => (0, 1 << 53),
    };
    if r.one_in(3) {
        off
    } else if lo < 0 && r.one_in(2) {
        lo + off
    } else {
        hi - off
    }
}

fn literals(seed: u64) -> (Files, String) {
    const TYPES: [&str; 10] = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"];
    let r = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let (mut src, mut main, mut want) = (String::new(), String::new(), String::new());
    for i in 0..12 {
        let ty = *r.pick(&TYPES);
        let w = extreme(r, ty);
        let (x, v) = untyped(r, ty, w, 3);
        let body = match r.below(6) {
            0 => format!("let q: {} = {};\n    return q;", ty, x),
            1 => format!("return {};", x),
            2 => format!("return id{}({});", i, x),
            3 => format!("let s = S{} {{ x: {} }};\n    return s.x;", i, x),
            4 => format!("let mut q = w;\n    q = {};\n    return q;", x),
            _ => format!("let z: {} = 0;\n    return {} + z;", ty, x),
        };
        writeln!(src, "struct S{} {{ x: {} }}\nfn id{}(x: {}) -> {} {{\n    return x;\n}}", i, ty, i, ty, ty).unwrap();
        writeln!(src, "fn f{}(h: i32, w: {}) -> {} {{\n    {}\n}}", i, ty, ty, body).unwrap();
        let cast = if ty.starts_with('f') { " as i64" } else { "" };
        writeln!(main, "println(\"{} {{}}\", f{}(1, {}){});", i, i, w, cast).unwrap();
        writeln!(want, "{} {}", i, v).unwrap();
    }
    writeln!(src, "fn main() {{\n{}}}", main).unwrap();
    (vec![("p.ty".into(), src)], want)
}

#[test]
fn untyped_literals_take_the_type_of_their_context() {
    check_all("literals", cases(40), literals);
}

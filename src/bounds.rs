//! Bounds proofs: every `a[i]` must be in range (E3005).
//!
//! An abstract interpretation of each function over integer intervals, in
//! evaluation order (SPEC.md §5). It follows immutable and mutable integer
//! variables through assignments, branches and loops, and learns from
//! conditions. Everything else (fields, elements, statics, results of calls)
//! can have any value of its type.
//!
//! A `mut` parameter is like any other variable: while the function runs, no
//! one else can change what it refers to (`exclusive.rs`).
//!
//! The same analysis finds functions that cannot return, for `recursion.rs`.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::ast::{BinOp, UnOp};
use crate::check::Checker;
use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

/// Inclusive bounds.
type Iv = (i128, i128);
/// What is known about the integer variables; none: can have any value.
type Env = BTreeMap<usize, Iv>;
/// `None` where execution cannot get.
type St = Option<Env>;

/// Rounds in which the bounds of a loop grow to the next constant in the
/// function, before they are given up.
const PRECISE_ROUNDS: u32 = 8;

fn full(t: &Type) -> Iv {
    t.int_kind().map_or((i128::MIN, i128::MAX), |k| k.int_range())
}

/// `iv`, unless the machine type would wrap it.
fn fit(iv: Option<Iv>, t: &Type) -> Iv {
    let all = full(t);
    iv.filter(|iv| iv.0 >= all.0 && iv.1 <= all.1).unwrap_or(all)
}

fn hull(a: Iv, b: Iv) -> Iv {
    (a.0.min(b.0), a.1.max(b.1))
}

fn meet(a: Iv, b: Iv) -> Option<Iv> {
    let m = (a.0.max(b.0), a.1.min(b.1));
    (m.0 <= m.1).then_some(m)
}

fn join(a: St, b: St) -> St {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.iter().filter_map(|(k, x)| Some((*k, hull(*x, *b.get(k)?)))).collect()),
        (a, b) => a.or(b),
    }
}

/// The smallest range of the form `0..=2^n - 1` with `v` in it.
fn all_bits(v: i128) -> i128 {
    ((v as u128 + 1).next_power_of_two() - 1) as i128
}

fn binary(op: BinOp, (a, b): Iv, (c, d): Iv, ty: &Type) -> Iv {
    let corners = |f: &dyn Fn(i128, i128) -> Option<i128>| -> Option<Iv> {
        let xs = [f(a, c)?, f(a, d)?, f(b, c)?, f(b, d)?];
        Some((*xs.iter().min()?, *xs.iter().max()?))
    };
    let bits = ty.int_kind().map_or(0, |k| k.size() as i128 * 8);
    let iv = match op {
        BinOp::Add => corners(&i128::checked_add),
        BinOp::Sub => corners(&i128::checked_sub),
        BinOp::Mul => corners(&i128::checked_mul),
        BinOp::Div if c > 0 => corners(&i128::checked_div),
        // `x / 0` is 0
        BinOp::Div if a >= 0 && c == 0 => Some((0, b)),
        BinOp::Rem if a >= 0 && b < c => Some((a, b)),
        BinOp::Rem => {
            // the sign of the left side; `x % 0` is 0
            let m = c.unsigned_abs().max(d.unsigned_abs()).saturating_sub(1) as i128;
            Some((a.max(-m).min(0), b.min(m).max(0)))
        }
        BinOp::BitAnd if a >= 0 && c >= 0 => Some((0, b.min(d))),
        BinOp::BitAnd if a >= 0 => Some((0, b)),
        BinOp::BitAnd if c >= 0 => Some((0, d)),
        BinOp::BitOr if a >= 0 && c >= 0 => Some((a.max(c), all_bits(b.max(d)))),
        BinOp::BitXor if a >= 0 && c >= 0 => Some((0, all_bits(b.max(d)))),
        // shift counts wrap, too
        BinOp::Shl if c == d && (0..bits).contains(&c) => corners(&|x, n| x.checked_mul(1 << n)),
        BinOp::Shr if c >= 0 && d < bits => corners(&|x, n| Some(x >> n)),
        BinOp::Shr if a >= 0 => Some((0, b)),
        _ => None,
    };
    fit(iv, ty)
}

fn builtin(b: Builtin, xs: &[Iv], ty: &Type) -> Iv {
    let iv = match (b, xs) {
        (Builtin::Abs, [(a, b)]) if *a >= 0 => Some((*a, *b)),
        // `abs(MIN)` is `MIN`
        (Builtin::Abs, [(a, b)]) => a.checked_neg().map(|n| (b.saturating_neg().max(0), n.max(*b))),
        (Builtin::Min, [x, y]) => Some((x.0.min(y.0), x.1.min(y.1))),
        (Builtin::Max, [x, y]) => Some((x.0.max(y.0), x.1.max(y.1))),
        (Builtin::Clamp, [x, lo, hi]) => {
            let mut out = meet(*x, (lo.0, hi.1));
            let mut also = |iv: Iv| out = Some(out.map_or(iv, |o| hull(o, iv)));
            if x.0 < lo.1 {
                also(*lo);
            }
            if x.1 > hi.0 {
                also(*hi);
            }
            out
        }
        _ => None,
    };
    fit(iv, ty)
}

/// The values of `l` and `r` for which `l op r` holds, if there are any.
fn compare(op: BinOp, l: Iv, r: Iv) -> Option<(Iv, Iv)> {
    let below = |l: Iv, r: Iv, gap: i128| -> Option<(Iv, Iv)> {
        Some((meet(l, (i128::MIN, r.1.saturating_sub(gap)))?, meet(r, (l.0.saturating_add(gap), i128::MAX))?))
    };
    let swap = |(r, l)| (l, r);
    let without = |x: Iv, v: Iv| -> Option<Iv> {
        let lo = if v == (x.0, x.0) { x.0.saturating_add(1) } else { x.0 };
        let hi = if v == (x.1, x.1) { x.1.saturating_sub(1) } else { x.1 };
        (lo <= hi).then_some((lo, hi))
    };
    match op {
        BinOp::Lt => below(l, r, 1),
        BinOp::Le => below(l, r, 0),
        BinOp::Gt => below(r, l, 1).map(swap),
        BinOp::Ge => below(r, l, 0).map(swap),
        BinOp::Eq => meet(l, r).map(|m| (m, m)),
        BinOp::Ne => Some((without(l, r)?, without(r, l)?)),
        _ => Some((l, r)),
    }
}

fn negate(op: BinOp) -> Option<BinOp> {
    Some(match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        _ => return None,
    })
}

#[derive(Default)]
struct Exits {
    breaks: St,
    conts: St,
}

/// What holds at the top of a loop. It is kept while the loop is analysed
/// again as part of an outer one, so nesting does not multiply the work.
#[derive(Default)]
struct Head {
    st: St,
    rounds: u32,
}

struct Flow<'a> {
    prog: &'a Program,
    locals: &'a [Local],
    st: St,
    loops: Vec<Exits>,
    heads: HashMap<*const Block, Head>,
    /// Constants around which loops may settle, sorted.
    marks: Vec<i128>,
    /// Counts changes of variables.
    writes: u64,
    report: bool,
    reported: HashSet<Span>,
    diags: &'a mut Diags,
    /// For `can_return`: the functions whose calls never come back. More code
    /// is then known to be dead than for the index proof, which also covers
    /// code that a constant disables.
    stuck: Option<&'a [bool]>,
    /// Whether a `return` or a `?` can leave the function.
    returned: bool,
}

impl<'a> Flow<'a> {
    fn new(prog: &'a Program, f: &'a FnDef, body: &Block, diags: &'a mut Diags) -> Flow<'a> {
        Flow {
            prog,
            locals: &f.locals,
            st: None,
            loops: Vec::new(),
            heads: HashMap::new(),
            marks: marks(prog, body),
            writes: 0,
            report: false,
            reported: HashSet::new(),
            diags,
            stuck: None,
            returned: false,
        }
    }

    fn get(&self, id: usize) -> Iv {
        let all = full(&self.locals[id].ty);
        self.st.as_ref().and_then(|env| env.get(&id)).copied().unwrap_or(all)
    }

    fn set(&mut self, id: usize, iv: Iv) {
        let ty = &self.locals[id].ty;
        let Some(env) = &mut self.st else { return };
        if ty.int_kind().is_some() && iv != full(ty) {
            env.insert(id, iv);
        } else {
            env.remove(&id);
        }
    }

    /// The place `e` gets a new value: `iv`, if it is an integer.
    fn write(&mut self, e: &Expr, iv: Iv) {
        if let Some(Place { root: Root::Local(id), path }) = place_of(e) {
            self.writes += 1;
            if path.is_empty() {
                self.set(id, iv);
            }
        }
    }

    /// Evaluates the indices in a place, which is not read itself.
    fn place(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Local(_) | ExprKind::Static(_) => {}
            ExprKind::Field(b, _) => self.place(b),
            ExprKind::Index(b, i) => {
                self.place(b);
                let iv = self.eval(i);
                self.check(b, i, iv);
            }
            _ => {
                self.eval(e);
            }
        }
    }

    fn check(&mut self, base: &Expr, idx: &Expr, (lo, hi): Iv) {
        let Type::Array(_, n) = base.ty else { return };
        if !self.report || self.st.is_none() || idx.ty.int_kind().is_none() || (lo >= 0 && hi < n as i128) {
            return;
        }
        if !self.reported.insert(idx.span) {
            return;
        }
        if lo == hi {
            // constant expressions are reported where they are checked
            if !self.diags.items.iter().any(|d| d.code == "E3004" && d.span == idx.span) {
                self.diags.push(constant_out_of_range(idx.span, lo, n));
            }
            return;
        }
        let all = full(&idx.ty);
        let msg = if (lo, hi) == all {
            format!("cannot prove that this index is in bounds: the array has {} elements", n)
        } else {
            let show = |v: i128| match v {
                v if v == all.0 && v < 0 => "MIN".to_string(),
                v if v == all.1 => "MAX".to_string(),
                v => v.to_string(),
            };
            format!("index may be out of bounds: its range [{}, {}] exceeds 0..{}", show(lo), show(hi), n)
        };
        let help = match &idx.kind {
            ExprKind::Local(id) => {
                let name = &self.locals[*id].name;
                let low = if lo < 0 { format!("{} >= 0", name) } else { String::new() };
                let high = if hi >= n as i128 { format!("{} < {}", name, n) } else { String::new() };
                let and = if low.is_empty() || high.is_empty() { "" } else { " && " };
                format!("check it first: `if {}{}{} {{ .. }}`", low, and, high)
            }
            _ => "put the index into a local variable and check that first, or use `clamp(i, lo, hi)`".to_string(),
        };
        self.diags.push(
            Diagnostic::error("E3005", idx.span, msg)
                .help(help)
                .help("or use `.get(i)` (returns Option<T>) or `.set(i, v)` (returns bool)"),
        );
    }

    fn all<'e>(&mut self, xs: impl IntoIterator<Item = &'e Expr>) {
        for x in xs {
            self.eval(x);
        }
    }

    /// Evaluates `e`; the result is meaningful for integers only.
    fn eval(&mut self, e: &Expr) -> Iv {
        let any = full(&e.ty);
        if self.st.is_none() {
            return any;
        }
        let out = match &e.kind {
            ExprKind::Int(v) => fit(Some((*v, *v)), &e.ty),
            ExprKind::Const(id) => match self.prog.consts.get(*id).map(|c| &c.value) {
                Some(ConstVal::Int(v)) => fit(Some((*v, *v)), &e.ty),
                _ => any,
            },
            ExprKind::Local(id) => self.get(*id),
            ExprKind::Field(..) | ExprKind::Index(..) => {
                self.place(e);
                any
            }
            ExprKind::Unary(UnOp::Not, _) if e.ty == Type::Bool => self.branches(e),
            ExprKind::Unary(op, x) => {
                let (a, b) = self.eval(x);
                match (op, any.0) {
                    (UnOp::Neg, _) => fit(a.checked_neg().zip(b.checked_neg()).map(|(a, b)| (b, a)), &e.ty),
                    (UnOp::Not, 0) => (any.1 - b, any.1 - a),
                    (UnOp::Not, _) => (-1 - b, -1 - a),
                }
            }
            ExprKind::Binary(BinOp::And | BinOp::Or, ..) => self.branches(e),
            ExprKind::Binary(op, l, r) => {
                let (a, b) = (self.eval(l), self.eval(r));
                if e.ty.int_kind().is_some() {
                    binary(*op, a, b, &e.ty)
                } else {
                    any
                }
            }
            ExprKind::Assign(place, val) => {
                self.place(place);
                let iv = self.eval(val);
                self.write(place, iv);
                any
            }
            ExprKind::Transition(place, ..) => {
                self.place(place);
                any
            }
            ExprKind::Call(callee, args) => {
                for a in args {
                    if a.mutable {
                        self.place(&a.expr);
                    } else {
                        self.eval(&a.expr);
                    }
                }
                for a in args.iter().filter(|a| a.mutable) {
                    self.write(&a.expr, full(&a.expr.ty));
                }
                if self.stuck.is_some_and(|s| s[*callee]) {
                    self.st = None;
                }
                any
            }
            ExprKind::Builtin(b, xs) => {
                let ivs: Vec<Iv> = xs.iter().map(|x| self.eval(x)).collect();
                builtin(*b, &ivs, &e.ty)
            }
            ExprKind::Method(m, r, args) => {
                let recv = if m.mutates() {
                    self.place(r);
                    any
                } else {
                    self.eval(r)
                };
                self.all(args);
                if m.mutates() {
                    self.write(r, any);
                }
                match (m, &r.ty) {
                    (Method::Value, _) => fit(Some(recv), &e.ty),
                    (Method::RbLen, Type::RingBuf(_, n)) => (0, *n as i128),
                    _ => any,
                }
            }
            ExprKind::Convert(x, f) => {
                let (a, b) = self.eval(x);
                let k = f.as_integer().filter(|k| *k > 0 && x.ty.int_kind().is_some());
                fit(k.and_then(|k| a.checked_mul(k).zip(b.checked_mul(k))), &e.ty)
            }
            ExprKind::Cast(x) => {
                let iv = self.eval(x);
                fit(x.ty.int_kind().map(|_| iv), &e.ty)
            }
            ExprKind::If(c, t, els) => {
                let (yes, no) = self.cond(c);
                self.st = yes;
                let a = self.block(t);
                let after = std::mem::replace(&mut self.st, no);
                let b = els.as_ref().map_or(any, |x| self.eval(x));
                let out = match (&after, &self.st) {
                    (Some(_), Some(_)) => hull(a, b),
                    (Some(_), None) => a,
                    _ => b,
                };
                self.st = join(after, self.st.take());
                out
            }
            ExprKind::Match(s, arms) => self.matching(s, arms, any),
            ExprKind::Block(b) => self.block(b),
            ExprKind::Return(v) => {
                self.all(v.as_deref());
                self.returned |= self.st.is_some();
                self.st = None;
                any
            }
            ExprKind::Try(x) => {
                self.eval(x);
                self.returned |= self.st.is_some();
                any
            }
            ExprKind::Break | ExprKind::Continue => {
                let st = self.st.take();
                if let Some(l) = self.loops.last_mut() {
                    let to = if matches!(e.kind, ExprKind::Break) { &mut l.breaks } else { &mut l.conts };
                    *to = join(to.take(), st);
                }
                any
            }
            _ => {
                visit_children(e, &mut |x| {
                    self.eval(x);
                });
                any
            }
        };
        if e.ty == Type::Never {
            self.st = None;
        }
        // an ill-typed program can have anything here
        if e.ty.int_kind().is_some() {
            fit(Some(out), &e.ty)
        } else {
            any
        }
    }

    fn matching(&mut self, s: &Expr, arms: &[Arm], any: Iv) -> Iv {
        let truth = |v: bool| arms.iter().any(|a| matches!(a.pat, Pat::Bool(b) if b == v));
        let (mut yes, mut no, mut rest) = (None, None, None);
        let variant = match self.constant(s) {
            Some(ConstVal::Enum(v)) => Some(v),
            _ => None,
        };
        let mut iv = any;
        if s.ty == Type::Bool && (truth(true) || truth(false)) {
            (yes, no) = self.cond(s);
        } else {
            iv = self.eval(s);
            rest = self.st.take();
        }
        let mut out: Option<Iv> = None;
        let mut after = None;
        for arm in arms {
            self.st = match &arm.pat {
                Pat::Bool(b) => (if *b { &mut yes } else { &mut no }).take(),
                Pat::Int(v) => {
                    self.st = rest.clone();
                    let hit = compare(BinOp::Eq, iv, (*v, *v));
                    self.refine(s, hit.map(|h| h.0));
                    let hit = self.st.take();
                    self.st = rest.take();
                    let miss = compare(BinOp::Ne, iv, (*v, *v)).map(|m| m.0);
                    self.refine(s, miss);
                    rest = self.st.take();
                    iv = miss.unwrap_or(iv);
                    hit
                }
                Pat::Enum(v) if variant.is_some() => rest.take_if(|_| variant == Some(*v)),
                p => {
                    let st = join(rest.clone(), join(yes.clone(), no.clone()));
                    if p.irrefutable() {
                        (yes, no, rest) = (None, None, None);
                    }
                    st
                }
            };
            if let Pat::Bind(id) = arm.pat {
                self.set(id, iv);
            }
            let v = self.eval(&arm.body);
            if self.st.is_some() {
                out = Some(out.map_or(v, |o| hull(o, v)));
            }
            after = join(after, self.st.take());
        }
        self.st = after;
        out.unwrap_or(any)
    }

    fn branches(&mut self, c: &Expr) -> Iv {
        let (t, f) = self.cond(c);
        self.st = join(t, f);
        full(&c.ty)
    }

    /// The value of a constant expression, for `can_return`.
    fn constant(&self, e: &Expr) -> Option<ConstVal> {
        self.stuck.and_then(|_| Checker::const_eval_in(self.prog, e, true))
    }

    /// The outcome of a condition that is a constant expression, or compares a
    /// variable with itself. That says nothing if it is a float (NaN), or an
    /// element whose index may differ.
    fn decided(&self, c: &Expr) -> Option<bool> {
        if let (ExprKind::Binary(op, l, r), Some(_)) = (&c.kind, self.stuck) {
            let float = matches!(l.ty, Type::Num(k, _) if k.is_float());
            let own = |p: &Place| matches!(p.root, Root::Local(_)) && !p.path.contains(&PathElem::Index(None));
            if !float && place_of(l).filter(own).is_some_and(|p| Some(p) == place_of(r)) {
                return match op {
                    BinOp::Eq | BinOp::Le | BinOp::Ge => Some(true),
                    BinOp::Ne | BinOp::Lt | BinOp::Gt => Some(false),
                    _ => None,
                };
            }
        }
        match (&c.kind, self.constant(c)) {
            (ExprKind::Bool(b), _) => Some(*b),
            (_, Some(ConstVal::Bool(b))) => Some(b),
            _ => None,
        }
    }

    /// Evaluates a condition; returns the states in which it is true and false.
    fn cond(&mut self, c: &Expr) -> (St, St) {
        if self.st.is_none() {
            return (None, None);
        }
        match self.decided(c) {
            Some(true) => return (self.st.take(), None),
            Some(false) => return (None, self.st.take()),
            None => {}
        }
        match &c.kind {
            ExprKind::Unary(UnOp::Not, x) => {
                let (t, f) = self.cond(x);
                (f, t)
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), l, r) => {
                let and = *op == BinOp::And;
                let (t, f) = self.cond(l);
                let (go, skip) = if and { (t, f) } else { (f, t) };
                self.st = go;
                let (t, f) = self.cond(r);
                if and {
                    (t, join(skip, f))
                } else {
                    (join(skip, t), f)
                }
            }
            ExprKind::Binary(op, l, r) if l.ty.int_kind().is_some() && negate(*op).is_some() => {
                let a = self.eval(l);
                let before = self.writes;
                let b = self.eval(r);
                // what `l` was computed from must still be the same
                let same = self.writes == before;
                let st = self.st.take();
                let mut outcome = |op: BinOp| {
                    self.st = st.clone();
                    let ivs = compare(op, a, b);
                    if same || ivs.is_none() {
                        self.refine(l, ivs.map(|x| x.0));
                    }
                    self.refine(r, ivs.map(|x| x.1));
                    self.st.take()
                };
                (outcome(*op), outcome(negate(*op).unwrap()))
            }
            _ => {
                self.eval(c);
                (self.st.clone(), self.st.take())
            }
        }
    }

    /// The value of an expression without side effects, if it is simple.
    fn peek(&self, e: &Expr) -> Option<Iv> {
        match &e.kind {
            ExprKind::Int(v) => Some((*v, *v)),
            ExprKind::Const(id) => match self.prog.consts.get(*id)?.value {
                ConstVal::Int(v) => Some((v, v)),
                _ => None,
            },
            ExprKind::Local(id) => Some(self.get(*id)),
            ExprKind::Cast(x) => x.ty.int_kind().and(self.peek(x)).map(|iv| fit(Some(iv), &e.ty)),
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), l, r) => {
                Some(binary(*op, self.peek(l)?, self.peek(r)?, &e.ty))
            }
            _ => None,
        }
    }

    /// The value of `e` turned out to be in `iv` (`None`: impossible).
    fn refine(&mut self, e: &Expr, iv: Option<Iv>) {
        let Some(iv) = iv else {
            self.st = None;
            return;
        };
        match &e.kind {
            ExprKind::Local(id) if e.ty.int_kind().is_some() => match meet(self.get(*id), iv) {
                Some(m) => self.set(*id, m),
                None => self.st = None,
            },
            // only if the cast keeps the value
            ExprKind::Cast(x) if x.ty.int_kind().is_some() => {
                let all = full(&e.ty);
                if self.peek(x).is_some_and(|v| v.0 >= all.0 && v.1 <= all.1) {
                    self.refine(x, Some(iv));
                }
            }
            // `x + 1 < n`, only if the sum cannot wrap
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), l, r) => {
                let (Some(a), Some(b)) = (self.peek(l), self.peek(r)) else { return };
                let all = full(&e.ty);
                let (x, was, k) = match op {
                    BinOp::Add if a.0 == a.1 => (r, b, a.0),
                    BinOp::Add if b.0 == b.1 => (l, a, b.0),
                    BinOp::Sub if b.0 == b.1 => (l, a, -b.0),
                    _ => return,
                };
                if was.0.saturating_add(k) >= all.0 && was.1.saturating_add(k) <= all.1 {
                    self.refine(x, Some((iv.0.saturating_sub(k), iv.1.saturating_sub(k))));
                }
            }
            _ => {}
        }
    }

    fn block(&mut self, b: &Block) -> Iv {
        for s in &b.stmts {
            self.stmt(s);
        }
        let out = b.tail.as_ref().map_or((i128::MIN, i128::MAX), |t| self.eval(t));
        // out of scope
        if let Some(env) = self.st.as_mut().filter(|env| !env.is_empty()) {
            for s in &b.stmts {
                if let Stmt::Let(id, _) = s {
                    env.remove(id);
                }
            }
        }
        out
    }

    /// Bounds that are still growing move on to the next mark, and later to
    /// the end of the type.
    fn widen(&self, old: &St, new: St, rounds: u32) -> St {
        let (Some(old), Some(mut new)) = (old, new.clone()) else { return new };
        new.retain(|id, iv| {
            let all = full(&self.locals[*id].ty);
            let Some(was) = old.get(id) else { return true };
            let precise = rounds < PRECISE_ROUNDS;
            if iv.0 < was.0 {
                let below = self.marks.partition_point(|m| *m <= iv.0);
                iv.0 = if precise && below > 0 { self.marks[below - 1].max(all.0) } else { all.0 };
            }
            if iv.1 > was.1 {
                let above = self.marks.partition_point(|m| *m < iv.1);
                iv.1 = if precise && above < self.marks.len() { self.marks[above].min(all.1) } else { all.1 };
            }
            *iv != all
        });
        Some(new)
    }

    /// Analyses a loop until what holds at its top no longer changes. `round`
    /// runs it once and returns the state in which it ends by itself. If it runs
    /// at least `once`, it only does so after an iteration. Leaves the state
    /// after the loop.
    fn repeat(&mut self, body: &Block, once: bool, mut round: impl FnMut(&mut Self) -> St) {
        let key: *const Block = body;
        let Head { st, mut rounds } = self.heads.remove(&key).unwrap_or_default();
        let mut head = join(st, self.st.take());
        loop {
            self.loops.push(Exits::default());
            self.st = head.clone();
            let done = round(self);
            let exits = self.loops.pop().unwrap();
            let again = join(self.st.take(), exits.conts);
            let done = done.filter(|_| again.is_some() || !once || self.stuck.is_none());
            let next = join(head.clone(), again);
            if next == head {
                self.heads.insert(key, Head { st: head, rounds });
                self.st = join(done, exits.breaks);
                return;
            }
            head = self.widen(&head, next, rounds);
            rounds += 1;
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        if self.st.is_none() {
            return;
        }
        match s {
            Stmt::Let(id, e) => {
                let iv = self.eval(e);
                self.set(*id, iv);
            }
            Stmt::Expr(e) => {
                self.eval(e);
            }
            Stmt::While { cond, body, .. } => self.repeat(body, false, |f| {
                let (go, done) = f.cond(cond);
                f.st = go;
                f.block(body);
                done
            }),
            Stmt::For { var, start, end, body, .. } => {
                let (a, b) = (self.eval(start), self.eval(end));
                self.repeat(body, a.1 < b.0, |f| {
                    let done = f.st.clone();
                    if a.0 < b.1 {
                        f.set(*var, (a.0, b.1 - 1));
                        f.block(body);
                    } else {
                        f.st = None;
                    }
                    done
                });
            }
            Stmt::Loop { max: Some(0), .. } if self.stuck.is_some() => {}
            Stmt::Loop { max, body, .. } => self.repeat(body, true, |f| {
                let done = max.and(f.st.clone());
                f.block(body);
                done
            }),
            Stmt::Critical { body, .. } => {
                self.block(body);
            }
        }
    }
}

pub fn constant_out_of_range(span: Span, index: i128, len: u64) -> Diagnostic {
    Diagnostic::error("E3004", span, format!("index {} is out of bounds for an array of {} elements", index, len))
        .label(format!("valid indices are 0..{}", len))
}

/// The integers and array lengths in `b`, which are likely limits of loops.
fn marks(prog: &Program, b: &Block) -> Vec<i128> {
    fn walk(prog: &Program, e: &Expr, out: &mut Vec<i128>) {
        match &e.kind {
            ExprKind::Int(v) => out.push(*v),
            ExprKind::Const(id) => {
                if let Some(ConstVal::Int(v)) = prog.consts.get(*id).map(|c| &c.value) {
                    out.push(*v);
                }
            }
            _ => {}
        }
        if let Type::Array(_, n) | Type::RingBuf(_, n) = &e.ty {
            out.push(*n as i128);
        }
        visit_children(e, &mut |x| walk(prog, x, out));
    }
    let mut out = vec![0];
    visit_block(b, &mut |e| walk(prog, e, &mut out));
    let near = out.iter().flat_map(|v| [v.saturating_sub(1), *v, v.saturating_add(1)]);
    let mut out: Vec<i128> = near.collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Whether `e` contains an index that is not a constant.
fn computes_index(e: &Expr) -> bool {
    if matches!(&e.kind, ExprKind::Index(_, i) if !matches!(i.kind, ExprKind::Int(_) | ExprKind::Const(_))) {
        return true;
    }
    let mut any = false;
    visit_children(e, &mut |x| any = any || computes_index(x));
    any
}

pub fn verify(prog: &Program, diags: &mut Diags) {
    for f in &prog.fns {
        let Some(body) = &f.body else { continue };
        let from = diags.items.len();
        let mut any = false;
        visit_block(body, &mut |e| any = any || computes_index(e));
        if !any {
            continue;
        }
        let mut flow = Flow::new(prog, f, body, diags);
        // first settle all loops, then check every index once
        for report in [false, true] {
            flow.report = report;
            flow.st = Some(Env::new());
            flow.block(body);
        }
        diags.in_instance(from, &f.name, f.instance_of);
    }
}

/// Whether `f` can return, given that the functions in `stuck` never do. If
/// not, that is certain: only paths that are impossible are left out.
pub fn can_return(prog: &Program, f: &FnDef, stuck: &[bool]) -> bool {
    let Some(body) = &f.body else { return false };
    let mut none = Diags::new();
    let mut flow = Flow::new(prog, f, body, &mut none);
    flow.stuck = Some(stuck);
    flow.st = Some(Env::new());
    flow.block(body);
    flow.returned || flow.st.is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The result of `op` on 8 bits, as the generated C computes it.
    fn exact(op: BinOp, x: i128, y: i128, signed: bool) -> i128 {
        let v = match op {
            BinOp::Add => x + y,
            BinOp::Sub => x - y,
            BinOp::Mul => x * y,
            BinOp::Div | BinOp::Rem if y == 0 => 0,
            BinOp::Div => x / y,
            BinOp::Rem => x % y,
            BinOp::BitAnd => x & y,
            BinOp::BitOr => x | y,
            BinOp::BitXor => x ^ y,
            BinOp::Shl => x << (y & 7),
            _ => x >> (y & 7),
        };
        if signed {
            v as i8 as i128
        } else {
            v as u8 as i128
        }
    }

    /// Every pair of these intervals, and every value in them.
    fn intervals(signed: bool) -> Vec<Iv> {
        let ends: &[i128] =
            if signed { &[-128, -127, -9, -3, -1, 0, 1, 2, 5, 8, 127] } else { &[0, 1, 2, 5, 7, 8, 9, 128, 254, 255] };
        ends.iter().flat_map(|a| ends.iter().filter(move |b| a <= b).map(move |b| (*a, *b))).collect()
    }

    /// Up to 24 values, with all those near the ends.
    fn values((a, b): Iv) -> impl Iterator<Item = i128> + Clone {
        (a..=b).filter(move |v| v - a < 9 || b - v < 9 || (-3..3).contains(v))
    }

    #[test]
    fn arithmetic_covers_every_result() {
        use BinOp::*;
        for (kind, signed) in [(NumKind::I8, true), (NumKind::U8, false)] {
            let ty = Type::num(kind);
            for op in [Add, Sub, Mul, Div, Rem, BitAnd, BitOr, BitXor, Shl, Shr] {
                for l in intervals(signed) {
                    for r in intervals(signed) {
                        let (lo, hi) = binary(op, l, r, &ty);
                        for x in values(l) {
                            for y in values(r) {
                                let v = exact(op, x, y, signed);
                                assert!(lo <= v && v <= hi, "{:?} {:?} {:?} = {}..={} without {}", l, op, r, lo, hi, v);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn comparisons_keep_every_value_that_satisfies_them() {
        use BinOp::*;
        for op in [Lt, Le, Gt, Ge, Eq, Ne] {
            for l in intervals(true) {
                for r in intervals(true) {
                    let kept = compare(op, l, r);
                    for x in values(l) {
                        for y in values(r) {
                            let holds = match op {
                                Lt => x < y,
                                Le => x <= y,
                                Gt => x > y,
                                Ge => x >= y,
                                Eq => x == y,
                                _ => x != y,
                            };
                            let kept = kept.is_some_and(|(a, b)| a.0 <= x && x <= a.1 && b.0 <= y && y <= b.1);
                            assert!(!holds || kept, "{} {:?} {} with {:?} {:?}", x, op, y, l, r);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn functions_cover_every_result() {
        let ty = Type::num(NumKind::I8);
        let ivs = intervals(true);
        for x in &ivs {
            let (lo, hi) = builtin(Builtin::Abs, &[*x], &ty);
            assert!(values(*x).map(|v| (v as i8).wrapping_abs() as i128).all(|v| lo <= v && v <= hi));
            for (n, l) in ivs.iter().enumerate() {
                let (min, max) = (builtin(Builtin::Min, &[*x, *l], &ty), builtin(Builtin::Max, &[*x, *l], &ty));
                for (v, a) in values(*x).flat_map(|v| values(*l).map(move |a| (v, a))) {
                    assert!(min.0 <= v.min(a) && v.min(a) <= min.1 && max.0 <= v.max(a) && v.max(a) <= max.1);
                }
                // a third of the upper limits, in turn
                for h in ivs.iter().skip(n % 3).step_by(3) {
                    let (lo, hi) = builtin(Builtin::Clamp, &[*x, *l, *h], &ty);
                    for v in [x.0, (x.0 + x.1) / 2, x.1] {
                        for (a, b) in [(l.0, h.0), (l.0, h.1), (l.1, h.0), (l.1, h.1)] {
                            let c = if v < a { a } else { v.min(b) };
                            assert!(lo <= c && c <= hi, "clamp({}, {}, {}) with {:?} {:?} {:?}", v, a, b, x, l, h);
                        }
                    }
                }
            }
        }
    }
}

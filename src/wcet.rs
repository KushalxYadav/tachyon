//! Worst-case execution time (WCET) estimation, `@wcet_max` budgets (E4301)
//! and task-set schedulability (E4302).
//!
//! The estimate is an *abstract cycle count* from a documented per-target
//! cost table (SPEC.md §7.3), computed over the structured HIR:
//!
//! * sequences add; `if`/`match` take their most expensive branch (plus the
//!   comparisons that lead to it); calls add the callee's worst case;
//! * `for` loops with constant bounds and `loop(max = N)` multiply their body;
//! * `while`, unbounded `loop`, recursion, `print`/`println` and externs
//!   without a declared `@wcet_max` make the estimate unbounded.
//!
//! It models no caches, pipelines beyond a fixed branch penalty, or
//! interrupts: it is a design-time budget check, not a certified WCET.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::ast::{BinOp, UnOp};
use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;

/// Abstract cycle costs of the operations the C back end emits.
#[derive(Clone, Debug)]
pub struct CostModel {
    pub name: &'static str,
    pub int_op: u64,
    pub int_mul: u64,
    pub int_div: u64,
    /// 64-bit integers: add/logic/compare, multiply, shift; divide.
    pub i64_op: u64,
    pub i64_div: u64,
    pub f32_op: u64,
    pub f32_div: u64,
    pub f32_cmp: u64,
    pub f32_rem: u64,
    pub f64_add: u64,
    pub f64_mul: u64,
    pub f64_div: u64,
    pub f64_cmp: u64,
    pub f64_rem: u64,
    pub load: u64,
    pub store: u64,
    pub branch: u64,
    pub call: u64,
    pub sqrt32: u64,
    pub sqrt64: u64,
    pub trig32: u64,
    pub trig64: u64,
    pub atan32: u64,
    pub atan64: u64,
    /// float to 32-bit / 64-bit integer (saturating helper).
    pub f2i: u64,
    pub f2i64: u64,
    /// Conversions with a 64-bit integer or `f64` on either side.
    pub conv64: u64,
    /// Bytes moved per load/store pair when copying aggregates.
    pub word: u64,
    pub loop_overhead: u64,
    pub critical: u64,
}

impl CostModel {
    /// Cortex-M4F-like: single-precision FPU, `f64` in software, iterative
    /// integer divide, 3-cycle pipeline refill on taken branches.
    ///
    /// Library costs are 1.5 times the worst instruction count measured on
    /// newlib and libgcc over ordinary, huge, tiny and subnormal operands.
    pub const CORTEX_M: CostModel = CostModel {
        name: "cortex-m",
        int_op: 1,
        int_mul: 1,
        int_div: 12,
        i64_op: 12,
        i64_div: 160,
        f32_op: 1,
        f32_div: 14,
        f32_cmp: 3,
        f32_rem: 2800,
        f64_add: 160,
        f64_mul: 1000,
        f64_div: 1450,
        f64_cmp: 90,
        f64_rem: 35_000,
        load: 2,
        store: 1,
        branch: 3,
        call: 6,
        sqrt32: 50,
        sqrt64: 1900,
        trig32: 3000,
        trig64: 20_000,
        atan32: 200,
        atan64: 4800,
        f2i: 400,
        f2i64: 1100,
        conv64: 80,
        word: 4,
        loop_overhead: 3,
        critical: 6,
    };

    /// A generic out-of-order 64-bit host with worst-case branch mispredicts.
    pub const HOST: CostModel = CostModel {
        name: "host",
        int_op: 1,
        int_mul: 3,
        int_div: 25,
        i64_op: 3,
        i64_div: 40,
        f32_op: 4,
        f32_div: 12,
        f32_cmp: 3,
        f32_rem: 1500,
        f64_add: 4,
        f64_mul: 4,
        f64_div: 15,
        f64_cmp: 3,
        f64_rem: 12_000,
        load: 4,
        store: 1,
        branch: 15,
        call: 5,
        sqrt32: 15,
        sqrt64: 20,
        trig32: 200,
        trig64: 600,
        atan32: 200,
        atan64: 600,
        f2i: 12,
        f2i64: 12,
        conv64: 5,
        word: 8,
        loop_overhead: 2,
        critical: 30,
    };

    pub fn for_target(t: &Target) -> CostModel {
        if t.name == Target::HOST.name {
            CostModel::HOST
        } else {
            CostModel::CORTEX_M
        }
    }

    fn arith(&self, op: BinOp, k: NumKind) -> u64 {
        let k = k.defaulted();
        let cmp = op.is_comparison();
        match k {
            NumKind::F32 => match op {
                BinOp::Div => self.f32_div,
                BinOp::Rem => self.f32_rem,
                _ if cmp => self.f32_cmp,
                _ => self.f32_op,
            },
            NumKind::F64 => match op {
                BinOp::Div => self.f64_div,
                BinOp::Rem => self.f64_rem,
                BinOp::Mul => self.f64_mul,
                _ if cmp => self.f64_cmp,
                _ => self.f64_add,
            },
            NumKind::I64 | NumKind::U64 => match op {
                BinOp::Div | BinOp::Rem => self.i64_div + self.branch,
                _ => self.i64_op,
            },
            _ => match op {
                BinOp::Mul => self.int_mul,
                BinOp::Div | BinOp::Rem => self.int_div + self.branch, // total division checks
                _ => self.int_op,
            },
        }
    }
}

/// Saturating option arithmetic: `None` is "unbounded".
fn add(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    Some(a?.saturating_add(b?))
}

fn mul(a: Option<u64>, n: u64) -> Option<u64> {
    Some(a?.saturating_mul(n))
}

#[derive(Clone, Debug, Default)]
pub struct FnWcet {
    /// Worst case in cycles including callees; `None` if unbounded.
    pub cycles: Option<u64>,
    /// The function's own code (calls charged only their overhead).
    pub own: Option<u64>,
    /// Upper bound on how often each callee can be called per invocation.
    pub calls: BTreeMap<usize, u64>,
    /// Why the estimate is unbounded (first cause found).
    pub unbounded: Option<(Span, String)>,
}

pub struct WcetAnalysis {
    pub model: CostModel,
    pub fns: Vec<FnWcet>,
    pub cpu_mhz: Option<f64>,
}

#[derive(Clone, Copy, PartialEq)]
enum State {
    Todo,
    Busy,
    Done,
}

struct Est<'a> {
    prog: &'a Program,
    target: &'a Target,
    m: CostModel,
    out: Vec<FnWcet>,
    state: Vec<State>,
}

/// Walks one function body.
struct Walk<'e, 'a> {
    est: &'e mut Est<'a>,
    /// Charge callees' worst cases (false: own code only).
    callees: bool,
    target: &'a Target,
    locals: &'a [Local],
    mult: u64,
    calls: BTreeMap<usize, u64>,
    unbounded: Option<(Span, String)>,
}

impl<'e, 'a> Walk<'e, 'a> {
    fn unbounded(&mut self, sp: Span, why: impl Into<String>) -> Option<u64> {
        if self.unbounded.is_none() {
            self.unbounded = Some((sp, why.into()));
        }
        None
    }

    fn kind_of(t: &Type) -> NumKind {
        match t {
            Type::Num(k, _) => *k,
            _ => NumKind::I32,
        }
    }

    fn all(&mut self, xs: &[Expr]) -> Option<u64> {
        let mut c = Some(0);
        for x in xs {
            c = add(c, self.value(x));
        }
        c
    }

    /// Cost of moving a value of type `t` in memory; scalars live in registers.
    fn copy(&self, t: &Type) -> u64 {
        if !t.is_aggregate() {
            return 0;
        }
        let m = &self.est.m;
        let words = self.est.prog.layout(t, self.target).0.div_ceil(m.word);
        // past a few words the compiler calls `memcpy`
        words * (m.load + m.store) + if words > 8 { m.call + 2 * m.branch + 8 } else { 0 }
    }

    /// Evaluate `e` and hand its value on: an aggregate is copied.
    fn value(&mut self, e: &Expr) -> Option<u64> {
        add(self.expr(e), Some(self.copy(&e.ty)))
    }

    /// Evaluate the base of a field, element or method access in place;
    /// a base that is not a place is materialised first.
    fn base(&mut self, e: &Expr) -> Option<u64> {
        match e.kind {
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => self.expr(e),
            ExprKind::Static(_) => Some(self.est.m.load),
            _ => self.value(e),
        }
    }

    fn expr(&mut self, e: &Expr) -> Option<u64> {
        // operands spilled into temporaries to keep their order
        let ops = crate::order::operands(e);
        let mut spill = 0;
        for (o, h) in ops.iter().zip(crate::order::hoisted(&ops, self.locals)) {
            if h {
                spill += self.est.m.store + self.est.m.load + self.copy(&o.expr.ty);
            }
        }
        add(self.node(e), Some(spill))
    }

    fn node(&mut self, e: &Expr) -> Option<u64> {
        let m = self.est.m.clone();
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::EnumVariant(..)
            | ExprKind::FsmState(..)
            | ExprKind::FsmNew(_)
            | ExprKind::Error => Some(0),
            // the whole object is zero-filled
            ExprKind::None | ExprKind::RingNew => Some(self.copy(&e.ty)),
            ExprKind::Static(_) => Some(m.load),
            ExprKind::Field(b, _) => add(self.base(b), Some(m.load)),
            ExprKind::Index(b, i) => add(add(self.base(b), self.expr(i)), Some(m.load + m.int_op)),
            ExprKind::Unary(op, x) => {
                let c = match (op, &x.ty) {
                    (UnOp::Neg, Type::Num(k, _)) => m.arith(BinOp::Sub, *k),
                    _ => m.int_op,
                };
                add(self.expr(x), Some(c))
            }
            ExprKind::Binary(op, l, r) => {
                let c = match op {
                    BinOp::And | BinOp::Or => m.branch,
                    _ => m.arith(*op, Self::kind_of(&l.ty)),
                };
                add(add(self.expr(l), self.expr(r)), Some(c))
            }
            ExprKind::Assign(p, v) => add(add(self.value(v), self.expr(p)), Some(m.store)),
            ExprKind::Transition(p, ..) => add(self.expr(p), Some(m.store)),
            ExprKind::Call(fid, args) => {
                let mut c = Some(m.call + args.len() as u64);
                for a in args {
                    c = add(c, if a.mutable { self.expr(&a.expr) } else { self.value(&a.expr) });
                }
                *self.calls.entry(*fid).or_insert(0) += self.mult;
                if !self.callees {
                    return c;
                }
                let callee = self.est.wcet(*fid);
                if callee.is_none() {
                    let g = &self.est.prog.fns[*fid];
                    let why = match &self.est.out[*fid].unbounded {
                        _ if g.is_extern => format!("extern `{}` declares no `@wcet_max`", g.name),
                        Some((_, w)) => format!("calls `{}`, which is unbounded: {}", g.name, w),
                        None => format!("calls `{}`, which is recursive", g.name),
                    };
                    return self.unbounded(e.span, why);
                }
                add(c, callee)
            }
            ExprKind::Builtin(b, args) => {
                let k = args.first().map(|a| Self::kind_of(&a.ty)).unwrap_or(NumKind::F32).defaulted();
                let f64 = k == NumKind::F64;
                let c = match b {
                    Builtin::Abs => m.int_op,
                    Builtin::Min | Builtin::Max => m.arith(BinOp::Lt, k) + m.branch,
                    Builtin::Clamp => 2 * (m.arith(BinOp::Lt, k) + m.branch),
                    Builtin::Sqrt => {
                        if f64 {
                            m.sqrt64
                        } else {
                            m.sqrt32
                        }
                    }
                    Builtin::Sin | Builtin::Cos | Builtin::Tan => {
                        if f64 {
                            m.trig64
                        } else {
                            m.trig32
                        }
                    }
                    Builtin::Atan2 => {
                        if f64 {
                            m.atan64
                        } else {
                            m.atan32
                        }
                    }
                };
                add(self.all(args), Some(c + m.call))
            }
            ExprKind::Print { .. } => self.unbounded(e.span, "`print`/`println` has no bounded execution time"),
            ExprKind::Trace(_, x) => add(self.expr(x), Some(m.call + m.conv64 + 2 * m.load + 4 * m.store)),
            ExprKind::Method(meth, r, args) => {
                let mut base = add(self.base(r), self.all(args));
                // helpers take the receiver of `unwrap_or` and every element by
                // value, and return their result by value
                let mut moved = self.copy(&e.ty) + args.iter().map(|a| self.copy(&a.ty)).sum::<u64>();
                if matches!(meth, Method::OptUnwrapOr | Method::ResUnwrapOr) {
                    moved += self.copy(&r.ty);
                }
                base = add(base, Some(moved));
                let elem_op = match &r.ty {
                    Type::RingBuf(t, _) => m.arith(BinOp::Add, Self::kind_of(t)),
                    _ => m.int_op,
                };
                let cap = match &r.ty {
                    Type::RingBuf(_, n) | Type::Array(_, n) => *n,
                    _ => 0,
                };
                let c = match meth {
                    Method::Value => 0,
                    Method::RbLen | Method::RbCap | Method::RbIsEmpty | Method::RbIsFull => m.load + m.int_op,
                    Method::OptIsSome | Method::OptIsNone | Method::ResIsOk | Method::ResIsErr => m.load,
                    Method::OptUnwrapOr | Method::ResUnwrapOr => m.load + m.branch,
                    Method::RbClear => m.call + 2 * m.store,
                    Method::ArrGet | Method::ArrSet => m.call + 2 * m.branch + m.load + m.store,
                    Method::RbGet | Method::RbLatest => m.call + m.branch + m.int_div + 2 * m.load,
                    Method::RbPush => m.call + m.branch + m.int_div + 2 * m.load + 2 * m.store,
                    Method::RbAverage => {
                        let div = match &r.ty {
                            Type::RingBuf(t, _) => m.arith(BinOp::Div, Self::kind_of(t)),
                            _ => 0,
                        };
                        m.call + m.branch + cap * (elem_op + m.int_div + 2 * m.load + m.loop_overhead) + m.conv64 + div
                    }
                };
                add(base, Some(c))
            }
            ExprKind::Convert(x, _) => add(self.expr(x), Some(m.arith(BinOp::Mul, Self::kind_of(&e.ty)))),
            ExprKind::Cast(x) => {
                let c = match (&x.ty, &e.ty) {
                    (Type::Num(fk, _), Type::Num(tk, _)) if fk.is_float() && tk.is_int() => {
                        m.call + if tk.defaulted().size() == 8 { m.f2i64 } else { m.f2i }
                    }
                    (Type::Num(fk, _), Type::Num(tk, _))
                        if (fk.is_float() || tk.is_float())
                            && fk.defaulted().size().max(tk.defaulted().size()) == 8 =>
                    {
                        m.conv64
                    }
                    _ => 2 * m.int_op,
                };
                add(self.expr(x), Some(c))
            }
            ExprKind::StructLit(_, xs) | ExprKind::ArrayLit(xs) => add(self.all(xs), Some(xs.len() as u64 * m.store)),
            ExprKind::ArrayRepeat(x, n) => {
                let each = m.store + self.copy(&x.ty) + m.loop_overhead;
                add(self.value(x), Some(n.saturating_mul(each)))
            }
            ExprKind::Some(x) | ExprKind::Ok(x) | ExprKind::Err(x) => {
                add(self.value(x), Some(2 * m.store + self.copy(&e.ty)))
            }
            ExprKind::If(c, t, els) => {
                let cc = self.expr(c);
                let tc = self.block(t);
                let ec = match els {
                    Some(x) => self.expr(x),
                    None => Some(0),
                };
                let worst = match (tc, ec) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    _ => None,
                };
                add(add(cc, worst), Some(m.branch))
            }
            ExprKind::Match(s, arms) => {
                // the scrutinee is copied to a temporary, its payload to bindings
                let sc = add(self.value(s), Some(self.copy(&s.ty)));
                let mut worst = Some(0u64);
                let mut tests = 0u64;
                for a in arms {
                    tests += m.int_op + m.load + m.branch;
                    let body = add(self.expr(&a.body), Some(tests));
                    worst = match (worst, body) {
                        (Some(w), Some(b)) => Some(w.max(b)),
                        _ => None,
                    };
                }
                add(sc, worst)
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Try(x) => {
                add(self.value(x), Some(self.copy(&x.ty) + m.load + m.branch)) // may return it
            }
            ExprKind::Return(v) => {
                let c = match v {
                    Some(v) => self.value(v),
                    None => Some(0),
                };
                add(c, Some(m.branch))
            }
            ExprKind::Break | ExprKind::Continue => Some(m.branch),
        }
    }

    fn block(&mut self, b: &Block) -> Option<u64> {
        let m = self.est.m.clone();
        let mut c = Some(0u64);
        for s in &b.stmts {
            let sc = match s {
                Stmt::Let(_, e) => add(self.value(e), Some(m.store)),
                Stmt::Expr(e) => self.expr(e),
                Stmt::While { span, .. } => self.unbounded(*span, "`while` loop has no compile-time iteration bound"),
                Stmt::For { start, end, body, const_bounds, span, .. } => {
                    let se = add(self.expr(start), self.expr(end));
                    match const_bounds {
                        Some((a, b)) => {
                            let n = (b - a).max(0) as u64;
                            let saved = self.mult;
                            self.mult = self.mult.saturating_mul(n.max(1));
                            let bc = self.block(body);
                            self.mult = saved;
                            add(se, add(mul(add(bc, Some(m.loop_overhead)), n), Some(2 * m.int_op)))
                        }
                        None => self.unbounded(*span, "`for` loop bounds are not compile-time constants"),
                    }
                }
                Stmt::Loop { max: Some(n), body, .. } => {
                    let saved = self.mult;
                    self.mult = self.mult.saturating_mul((*n).max(1));
                    let bc = self.block(body);
                    self.mult = saved;
                    add(mul(add(bc, Some(m.loop_overhead)), *n), Some(2 * m.int_op))
                }
                Stmt::Loop { max: None, span, .. } => self.unbounded(*span, "unbounded `loop`"),
                Stmt::Critical { body, .. } => add(self.block(body), Some(m.critical)),
            };
            c = add(c, sc);
        }
        if let Some(t) = &b.tail {
            c = add(c, self.value(t));
        }
        c
    }
}

impl<'a> Est<'a> {
    fn wcet(&mut self, fid: usize) -> Option<u64> {
        match self.state[fid] {
            State::Done => return self.out[fid].cycles,
            State::Busy => return None, // recursion
            State::Todo => {}
        }
        let (prog, target) = (self.prog, self.target);
        let f = &prog.fns[fid];
        if f.is_extern {
            self.state[fid] = State::Done;
            let c = f.attrs.wcet_max.map(|(n, _)| n);
            self.out[fid].cycles = c;
            self.out[fid].own = c;
            if c.is_none() {
                self.out[fid].unbounded = Some((f.name_span, "extern without a declared `@wcet_max`".into()));
            }
            return c;
        }
        self.state[fid] = State::Busy;
        let (cycles, own, calls, unbounded) = match &f.body {
            Some(b) => {
                let mut w = Walk {
                    est: self,
                    callees: true,
                    target,
                    locals: &f.locals,
                    mult: 1,
                    calls: BTreeMap::new(),
                    unbounded: None,
                };
                let cycles = w.block(b);
                let (calls, unbounded) = (std::mem::take(&mut w.calls), w.unbounded.take());
                let mut w2 = Walk {
                    est: self,
                    callees: false,
                    target,
                    locals: &f.locals,
                    mult: 1,
                    calls: BTreeMap::new(),
                    unbounded: None,
                };
                let own = w2.block(b);
                (cycles, own, calls, unbounded)
            }
            None => (Some(0), Some(0), BTreeMap::new(), None),
        };
        let entry = add(cycles, Some(self.m.call));
        self.out[fid] = FnWcet { cycles: entry, own: add(own, Some(self.m.call)), calls, unbounded };
        self.state[fid] = State::Done;
        entry
    }
}

pub fn analyze(prog: &Program, target: &Target, cpu_mhz: Option<f64>, diags: &mut Diags) -> WcetAnalysis {
    let n = prog.fns.len();
    let mut est = Est {
        prog,
        target,
        m: CostModel::for_target(target),
        out: vec![FnWcet::default(); n],
        state: vec![State::Todo; n],
    };
    for fid in 0..n {
        est.wcet(fid);
    }
    let wa = WcetAnalysis { model: est.m.clone(), fns: est.out, cpu_mhz };

    // E4301: @wcet_max budgets
    for (fid, f) in prog.fns.iter().enumerate() {
        let Some((budget, attr_span)) = f.attrs.wcet_max else { continue };
        if f.is_extern {
            continue;
        }
        let w = &wa.fns[fid];
        match w.cycles {
            None => {
                let mut d =
                    Diagnostic::error("E4301", f.name_span, format!("cannot bound the execution time of `{}`", f.name))
                        .secondary(attr_span, "budget declared here");
                if let Some((sp, why)) = &w.unbounded {
                    d = d.secondary(*sp, why.clone());
                }
                diags.push(d.help("bound every loop, avoid `print`, and declare `@wcet_max(N)` on called externs"));
            }
            Some(c) if c > budget => {
                let mut note = format!("worst-case breakdown (cost model `{}`):\n", wa.model.name);
                let _ = writeln!(note, "  own code                 {:>8} cycles", w.own.unwrap_or(0));
                for (g, times) in &w.calls {
                    let gc = wa.fns[*g].cycles.unwrap_or(0);
                    let _ = writeln!(
                        note,
                        "  {:<24} {:>8} cycles  (up to {} call{} x {})",
                        prog.fns[*g].name,
                        gc.saturating_mul(*times),
                        times,
                        if *times == 1 { "" } else { "s" },
                        gc
                    );
                }
                let _ = write!(note, "  total {} > budget {} (over by {})", c, budget, c - budget);
                diags.push(
                    Diagnostic::error(
                        "E4301",
                        f.name_span,
                        format!("execution time budget exceeded: worst case {} cycles > @wcet_max({})", c, budget),
                    )
                    .secondary(attr_span, "budget declared here")
                    .note(note)
                    .help("reduce loop trip counts, avoid f64 and division on FPU-less paths, or raise the budget"),
                );
            }
            _ => {}
        }
    }

    // E4302: rate-monotonic task set utilization
    if let Some(mhz) = cpu_mhz {
        let hz = mhz * 1e6;
        let tasks: Vec<usize> = (0..prog.fns.len()).filter(|&i| prog.fns[i].attrs.is_task).collect();
        let mut total = 0.0;
        let mut lines = Vec::new();
        let mut known = true;
        for &t in &tasks {
            let f = &prog.fns[t];
            let rate = f.attrs.task_rate_hz.unwrap_or(0.0);
            match wa.fns[t].cycles {
                Some(c) => {
                    let u = c as f64 * rate / hz;
                    total += u;
                    lines.push(format!(
                        "  {:<24} {:>8} cycles every {:.1} us = {:.2}%",
                        f.name,
                        c,
                        1e6 / rate,
                        u * 100.0
                    ));
                }
                None => {
                    known = false;
                    let mut d = Diagnostic::error(
                        "E4302",
                        f.name_span,
                        format!("cannot bound the CPU load of task `{}`", f.name),
                    );
                    if let Some((sp, why)) = &wa.fns[t].unbounded {
                        d = d.secondary(*sp, why.clone());
                    }
                    diags.push(d.help("declare `@wcet_max(N)` on the externs it calls"));
                }
            }
        }
        if known && total > 1.0 {
            let f = &prog.fns[tasks[0]];
            diags.push(
                Diagnostic::error(
                    "E4302",
                    f.name_span,
                    format!(
                        "task set is not schedulable: total utilization {:.1}% > 100% at {} MHz",
                        total * 100.0,
                        mhz
                    ),
                )
                .note(format!("per-task load (cost model `{}`):\n{}", wa.model.name, lines.join("\n")))
                .help("lower task rates, shorten the worst-case paths, or use a faster clock"),
            );
        }
    }
    wa
}

/// Liu & Layland rate-monotonic utilization bound for `n` tasks.
pub fn rms_bound(n: usize) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let n = n as f64;
    n * (2f64.powf(1.0 / n) - 1.0)
}

/// Human-readable table for `tyc check --wcet-report`.
pub fn report(prog: &Program, wa: &WcetAnalysis) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "wcet report (cost model `{}`, SPEC.md §7.3){}",
        wa.model.name,
        wa.cpu_mhz.map(|m| format!(", clock {} MHz", m)).unwrap_or_default()
    );
    let w = prog.fns.iter().map(|f| f.name.len()).max().unwrap_or(0).max(24);
    let _ = writeln!(out, "{:<w$} {:>12} {:>10} {:>10} {:>9}", "function", "worst case", "budget", "time", "load");
    let mut total = 0.0;
    let mut ntasks = 0;
    for (fid, f) in prog.fns.iter().enumerate() {
        if f.is_extern || !f.attrs.realtime {
            continue;
        }
        let e = &wa.fns[fid];
        let cyc = e.cycles.map(|c| format!("{} cyc", c)).unwrap_or_else(|| "unbounded".into());
        let budget = f.attrs.wcet_max.map(|(b, _)| format!("{} cyc", b)).unwrap_or_else(|| "-".into());
        let (time, load) = match (wa.cpu_mhz, e.cycles) {
            (Some(mhz), Some(c)) => {
                let us = c as f64 / mhz;
                let load = match f.attrs.task_rate_hz {
                    Some(rate) if f.attrs.is_task => {
                        let u = us * rate / 1e6;
                        total += u;
                        ntasks += 1;
                        format!("{:.2}%", u * 100.0)
                    }
                    _ => "-".into(),
                };
                (format!("{:.2} us", us), load)
            }
            _ => ("-".into(), "-".into()),
        };
        let _ = writeln!(out, "{:<w$} {:>12} {:>10} {:>10} {:>9}", f.name, cyc, budget, time, load);
    }
    if wa.cpu_mhz.is_some() && ntasks > 0 {
        let bound = rms_bound(ntasks);
        let _ = writeln!(
            out,
            "task utilization {:.2}% (rate-monotonic Liu-Layland bound for {} task{}: {:.2}%{})",
            total * 100.0,
            ntasks,
            if ntasks == 1 { "" } else { "s" },
            bound * 100.0,
            if total <= bound {
                ": schedulable"
            } else if total <= 1.0 {
                ": above the bound, needs exact response-time analysis"
            } else {
                ": overloaded"
            }
        );
    }
    out
}

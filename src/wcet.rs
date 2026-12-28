//! Worst-case execution time (WCET) estimation, `@wcet_max` budgets (E4301)
//! and response times (E4302).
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
use crate::realtime::CallSite;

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
    /// An atomic increment.
    pub atomic: u64,
    /// Taking an interrupt and returning from it. It may also make the
    /// interrupted code repeat an atomic increment.
    pub interrupt: u64,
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
        atomic: 10,
        // 29 + 27 cycles with floating-point registers
        interrupt: 70,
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
        atomic: 25,
        interrupt: 200,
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
    /// The longest `critical` section in the function's own code.
    pub masked: Option<Masked>,
}

/// A `critical` section, which holds up everything else.
#[derive(Clone, Debug)]
pub struct Masked {
    pub span: Span,
    /// Worst case, including callees, or why there is none.
    pub cycles: Result<u64, (Span, String)>,
}

impl Masked {
    fn longer(a: Option<Masked>, b: Option<Masked>) -> Option<Masked> {
        let key = |m: &Option<Masked>| m.as_ref().map(|m| m.cycles.clone().unwrap_or(u64::MAX));
        if key(&b) > key(&a) {
            b
        } else {
            a
        }
    }
}

/// Worst-case response of a task or handler.
#[derive(Clone, Debug)]
pub struct Response {
    pub func: usize,
    /// Cycles between two starts, which is also the deadline.
    pub period: f64,
    /// Cycles from the start being due to the end. If this is above `period`
    /// the deadline is missed, and the true worst case may be longer.
    pub cycles: u64,
    /// The longest lower-priority critical section: cycles, and where.
    pub blocked: Option<(u64, usize)>,
    /// Higher or equal priority: function, times it runs, cycles in total.
    pub preempted: Vec<(usize, u64, u64)>,
}

pub struct WcetAnalysis {
    pub model: CostModel,
    pub fns: Vec<FnWcet>,
    pub cpu_mhz: Option<f64>,
    /// With a clock: one per task and rated handler, highest priority first.
    pub responses: Vec<Response>,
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
    masked: Option<Masked>,
    /// Inside a `critical` section.
    critical: bool,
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
            | ExprKind::Length(_)
            | ExprKind::Error => Some(0),
            // the whole object is zero-filled
            ExprKind::None | ExprKind::RingNew => Some(self.copy(&e.ty)),
            ExprKind::Static(_) => Some(m.load),
            ExprKind::Field(b, _) => add(self.base(b), Some(m.load)),
            ExprKind::Index(b, i) => {
                // an element of a constant array is read where the array is
                let base = if matches!(b.kind, ExprKind::Const(_)) { Some(m.load) } else { self.base(b) };
                add(add(base, self.expr(i)), Some(m.load + m.int_op))
            }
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
            ExprKind::Trace(_, x) => add(self.expr(x), Some(m.call + m.conv64 + m.atomic + m.load + 3 * m.store)),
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
                // the body can still contain critical sections
                Stmt::While { cond, body, span } => {
                    self.unbounded(*span, "`while` loop has no compile-time iteration bound");
                    self.expr(cond);
                    self.block(body);
                    None
                }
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
                        None => {
                            self.unbounded(*span, "`for` loop bounds are not compile-time constants");
                            self.block(body);
                            None
                        }
                    }
                }
                Stmt::Loop { max: Some(n), body, .. } => {
                    let saved = self.mult;
                    self.mult = self.mult.saturating_mul((*n).max(1));
                    let bc = self.block(body);
                    self.mult = saved;
                    add(mul(add(bc, Some(m.loop_overhead)), *n), Some(2 * m.int_op))
                }
                Stmt::Loop { max: None, body, span } => {
                    self.unbounded(*span, "unbounded `loop`");
                    self.block(body);
                    None
                }
                Stmt::Critical { body, .. } if self.critical => add(self.block(body), Some(m.critical)),
                Stmt::Critical { body, span } => {
                    let before = self.unbounded.take();
                    self.critical = true;
                    let cost = add(self.block(body), Some(m.critical));
                    self.critical = false;
                    let cause = self.unbounded.take();
                    let cycles = cost.ok_or_else(|| cause.clone().unwrap_or((*span, "recursion".into())));
                    self.masked = Masked::longer(self.masked.take(), Some(Masked { span: *span, cycles }));
                    self.unbounded = before.or(cause);
                    cost
                }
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
        let (cycles, own, calls, unbounded, masked) = match &f.body {
            Some(b) => {
                let mut w = Walk {
                    est: self,
                    callees: true,
                    target,
                    locals: &f.locals,
                    mult: 1,
                    calls: BTreeMap::new(),
                    unbounded: None,
                    masked: None,
                    critical: false,
                };
                let cycles = w.block(b);
                let (calls, unbounded, masked) = (std::mem::take(&mut w.calls), w.unbounded.take(), w.masked.take());
                let mut w2 = Walk {
                    est: self,
                    callees: false,
                    target,
                    locals: &f.locals,
                    mult: 1,
                    calls: BTreeMap::new(),
                    unbounded: None,
                    masked: None,
                    critical: false,
                };
                let own = w2.block(b);
                (cycles, own, calls, unbounded, masked)
            }
            None => (Some(0), Some(0), BTreeMap::new(), None, None),
        };
        let entry = add(cycles, Some(self.m.call));
        self.out[fid] = FnWcet { cycles: entry, own: add(own, Some(self.m.call)), calls, unbounded, masked };
        self.state[fid] = State::Done;
        entry
    }
}

pub fn analyze(
    prog: &Program,
    target: &Target,
    calls: &[Vec<CallSite>],
    cpu_mhz: Option<f64>,
    diags: &mut Diags,
) -> WcetAnalysis {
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
    let mut wa = WcetAnalysis { model: est.m.clone(), fns: est.out, cpu_mhz, responses: Vec::new() };

    // E4301: @wcet_max budgets
    for (fid, f) in prog.fns.iter().enumerate() {
        let Some((budget, attr_span)) = f.attrs.wcet_max else { continue };
        if f.is_extern {
            continue;
        }
        let from = diags.items.len();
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
        diags.in_instance(from, &f.name, f.instance_of);
    }

    if let Some(mhz) = cpu_mhz {
        wa.responses = schedule(prog, &wa, calls, mhz * 1e6, diags);
    }
    wa
}

/// Runs of something with this `period` that can start in `time` cycles. The
/// margin keeps rounding from losing one.
fn starts(time: u64, period: f64) -> u64 {
    (time as f64 / period * (1.0 + 1e-12)).ceil() as u64
}

/// E4302: every task and rated handler must end before it is due again.
///
/// This is the classic response-time analysis. A context waits for the longest
/// `critical` section of lower priority, which may just have begun, and for
/// everything of higher priority. Contexts of equal priority do not preempt
/// each other, but either may go first, so they count like higher ones. If the
/// result is within the period, then all this work is done before the next
/// start, so no earlier run is left to wait for.
fn schedule(prog: &Program, wa: &WcetAnalysis, calls: &[Vec<CallSite>], hz: f64, diags: &mut Diags) -> Vec<Response> {
    let contexts = prog.contexts();
    if contexts.iter().all(|c| c.rate_hz.is_none()) {
        return Vec::new();
    }
    let mut ok = true;
    let mut unbounded = |sp: Span, msg: String, why: &Option<(Span, String)>, help: &str| {
        ok = false;
        let mut d = Diagnostic::error("E4302", sp, msg);
        if let Some((sp, why)) = why {
            d = d.secondary(*sp, why.clone());
        }
        diags.push(d.help(help));
    };

    // cycles per run, with the interrupt that starts it
    let mut cost = vec![0u64; prog.fns.len()];
    for c in contexts.iter().filter(|c| c.rate_hz.is_some()) {
        let (f, w) = (&prog.fns[c.func], &wa.fns[c.func]);
        match w.cycles {
            Some(n) => cost[c.func] = n.saturating_add(wa.model.interrupt),
            None => {
                let what = if f.attrs.is_task { "task" } else { "interrupt handler" };
                let msg = format!("cannot bound the CPU load of {} `{}`", what, f.name);
                unbounded(f.name_span, msg, &w.unbounded, "declare `@wcet_max(N)` on the externs it calls");
            }
        }
    }

    // the longest critical section of each context, and where it is
    let reach = |roots: &[usize]| {
        let mut seen = vec![false; prog.fns.len()];
        let mut todo = roots.to_vec();
        while let Some(f) = todo.pop() {
            if !std::mem::replace(&mut seen[f], true) {
                todo.extend(calls[f].iter().map(|c| c.callee));
            }
        }
        seen
    };
    let longest = |seen: &[bool]| -> Option<(Masked, usize)> {
        let all = (0..seen.len()).filter(|&f| seen[f]).filter_map(|f| Some((wa.fns[f].masked.clone()?, f)));
        all.max_by_key(|(m, _)| m.cycles.clone().unwrap_or(u64::MAX))
    };
    let mut masked: Vec<((u8, f64), Masked, usize)> = Vec::new();
    for c in &contexts {
        masked.extend(longest(&reach(&[c.func])).map(|(m, f)| (c.priority, m, f)));
    }
    // what no context reaches can only be called from C, at worst in the background
    let covered = reach(&contexts.iter().map(|c| c.func).collect::<Vec<_>>());
    let rest: Vec<bool> = covered.iter().map(|c| !c).collect();
    masked.extend(longest(&rest).map(|(m, f)| ((0, 0.0), m, f)));
    let top = contexts.iter().filter(|c| c.rate_hz.is_some()).map(|c| c.priority).next_back().unwrap();
    let mut seen = Vec::new();
    for (p, m, f) in &masked {
        if let (Err(why), true) = (&m.cycles, *p < top && !seen.contains(&m.span)) {
            seen.push(m.span);
            let msg = format!("cannot bound how long `{}` masks interrupts", prog.fns[*f].name);
            let why = Some(why.clone()).filter(|w| w.0 != m.span);
            unbounded(
                m.span,
                msg,
                &why,
                "keep `critical` sections short: no unbounded loops, printing or unknown externs",
            );
        }
    }
    if !ok {
        return Vec::new();
    }

    for c in contexts.iter().filter(|c| c.priority.0 == 2 && c.rate_hz.is_none()) {
        let f = &prog.fns[c.func];
        diags.push(
            Diagnostic::warning(
                "E4303",
                f.name_span,
                format!("interrupt handler `{}` is left out of the timing proof", f.name),
            )
            .help("say how often the interrupt can come, e.g. `@isr(priority = 3, rate = 1[kHz])`"),
        );
    }

    let load: f64 = contexts.iter().filter_map(|c| Some(cost[c.func] as f64 * c.rate_hz? / hz)).sum();
    let mut out = Vec::new();
    for c in contexts.iter().rev() {
        let Some(rate) = c.rate_hz else { continue };
        let period = hz / rate;
        let lower = masked.iter().filter(|(p, ..)| *p < c.priority);
        let blocked = lower.filter_map(|(_, m, f)| Some((*m.cycles.as_ref().ok()?, *f))).max_by_key(|b| b.0);
        let fixed = cost[c.func].saturating_add(blocked.map_or(0, |b| b.0));
        let others: Vec<(usize, f64)> = contexts
            .iter()
            .filter(|o| o.func != c.func && o.priority >= c.priority)
            .filter_map(|o| Some((o.func, hz / o.rate_hz?)))
            .collect();
        let mut time = fixed;
        let preempted = loop {
            let runs: Vec<(usize, u64, u64)> = others
                .iter()
                .map(|&(f, p)| {
                    let n = starts(time, p).max(1);
                    (f, n, n.saturating_mul(cost[f]))
                })
                .collect();
            let next = runs.iter().fold(fixed, |t, r| t.saturating_add(r.2));
            if next == time || time as f64 > period {
                break runs;
            }
            time = next;
        };
        out.push(Response { func: c.func, period, cycles: time, blocked, preempted });
    }

    if load > 1.0 {
        let f = &prog.fns[out[0].func];
        let lines: Vec<String> = out
            .iter()
            .map(|r| {
                format!(
                    "  {:<40} {:>9} cycles every {:>10} = {:.2}%",
                    prog.describe_context(r.func),
                    cost[r.func],
                    duration(r.period / hz),
                    cost[r.func] as f64 / r.period * 100.0
                )
            })
            .collect();
        diags.push(
            Diagnostic::error(
                "E4302",
                f.name_span,
                format!("not schedulable: tasks and handlers need {:.1}% of the CPU at {} MHz", load * 100.0, hz / 1e6),
            )
            .note(format!("load (cost model `{}`):\n{}", wa.model.name, lines.join("\n")))
            .help("lower the rates, shorten the worst-case paths, or use a faster clock"),
        );
        return out;
    }
    for r in out.iter().filter(|r| r.cycles as f64 > r.period) {
        let f = &prog.fns[r.func];
        let mut note = String::from("in the worst case, by then it has waited for:\n");
        let mut line = |what: String, cycles: u64| {
            let _ = writeln!(note, "  {:<52} {:>10}", what, duration(cycles as f64 / hz));
        };
        if let Some((n, g)) = r.blocked {
            line(format!("a `critical` section in `{}`", prog.fns[g].name), n);
        }
        for (g, n, total) in &r.preempted {
            line(format!("{} run{} of {}", n, if *n == 1 { "" } else { "s" }, prog.describe_context(*g)), *total);
        }
        line("its own code".into(), cost[r.func]);
        diags.push(
            Diagnostic::error(
                "E4302",
                f.name_span,
                format!(
                    "`{}` can miss its deadline: it is due again after {}, but may take {} or more at {} MHz",
                    f.name,
                    duration(r.period / hz),
                    duration(r.cycles as f64 / hz),
                    hz / 1e6
                ),
            )
            .note(note.trim_end().to_string())
            .help("shorten what it waits for, lower a rate, or use a faster clock"),
        );
    }
    out
}

fn duration(seconds: f64) -> String {
    if seconds < 1e-3 {
        format!("{:.2} us", seconds * 1e6)
    } else {
        format!("{:.2} ms", seconds * 1e3)
    }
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
                let load = match f.attrs.task_rate_hz.or(f.attrs.isr_rate_hz) {
                    Some(rate) => {
                        let u = (c + wa.model.interrupt) as f64 / mhz * rate / 1e6;
                        total += u;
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
    if let (Some(mhz), false) = (wa.cpu_mhz, wa.responses.is_empty()) {
        let _ = writeln!(out, "worst-case response, from being due to being done");
        let _ = writeln!(out, "  {:<44} {:>12} {:>12}  longest wait for `critical`", "", "due every", "done within");
        let us = |cycles: f64| duration(cycles / mhz / 1e6);
        for r in &wa.responses {
            let blocked = r.blocked.map(|(n, f)| format!("{} in `{}`", us(n as f64), prog.fns[f].name));
            let _ = writeln!(
                out,
                "  {:<44} {:>12} {:>12}  {}",
                prog.describe_context(r.func),
                us(r.period),
                us(r.cycles as f64),
                blocked.unwrap_or_else(|| "-".into())
            );
        }
        let _ = writeln!(out, "total load {:.2}%", total * 100.0);
    }
    out
}

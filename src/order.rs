//! Evaluation-order analysis shared by the C back end and the frame model.
//!
//! Tachyon evaluates operands strictly left to right; C leaves the order of
//! most operands unspecified. An operand must therefore be evaluated into a
//! temporary when moving it relative to a *later* operand could be observed:
//! one of the two has side effects and the other is not order-independent.

use crate::ast::BinOp;
use crate::hir::*;

#[derive(Clone, Copy)]
pub struct Operand<'e> {
    pub expr: &'e Expr,
    /// Passed by address (`mut` argument, mutated receiver): it names a place
    /// rather than reading a value, and must never be copied.
    pub by_addr: bool,
}

impl<'e> Operand<'e> {
    pub fn value(expr: &'e Expr) -> Operand<'e> {
        Operand { expr, by_addr: false }
    }
}

/// The operands of `e` that C would evaluate in an unspecified order.
/// `&&` / `||` are sequenced by C itself and have none.
pub fn operands(e: &Expr) -> Vec<Operand<'_>> {
    match &e.kind {
        ExprKind::Binary(BinOp::And | BinOp::Or, ..) => Vec::new(),
        ExprKind::Binary(_, l, r) | ExprKind::Index(l, r) => vec![Operand::value(l), Operand::value(r)],
        ExprKind::Call(_, args) => args.iter().map(|a| Operand { expr: &a.expr, by_addr: a.mutable }).collect(),
        ExprKind::Builtin(_, xs) | ExprKind::StructLit(_, xs) | ExprKind::ArrayLit(xs) => {
            xs.iter().map(Operand::value).collect()
        }
        ExprKind::Print { args, .. } => args.iter().map(Operand::value).collect(),
        ExprKind::Method(m, r, args) => {
            let mut v = vec![Operand { expr: r, by_addr: m.mutates() }];
            v.extend(args.iter().map(Operand::value));
            v
        }
        _ => Vec::new(),
    }
}

/// Whether evaluating `e` can change state or leave the expression early.
pub fn has_effects(e: &Expr) -> bool {
    let own = match &e.kind {
        ExprKind::Call(..)
        | ExprKind::Print { .. }
        | ExprKind::Trace(..)
        | ExprKind::Assign(..)
        | ExprKind::Transition(..)
        | ExprKind::Return(..)
        | ExprKind::Break
        | ExprKind::Continue
        | ExprKind::Try(..) => true,
        ExprKind::Method(m, ..) => m.mutates(),
        _ => false,
    };
    if own {
        return true;
    }
    let mut any = false;
    visit_children(e, &mut |c| any |= has_effects(c));
    any
}

/// Whether `e` yields the same value whenever it is evaluated: it has no side
/// effects and reads no mutable variable, by-reference parameter or static.
pub fn order_independent(e: &Expr, locals: &[Local]) -> bool {
    let own = match &e.kind {
        ExprKind::Local(id) => !locals[*id].mutable && !locals[*id].by_ref,
        ExprKind::Static(_) => false,
        _ => true,
    };
    if !own || has_effects(e) {
        return false;
    }
    let mut ok = true;
    visit_children(e, &mut |c| ok &= order_independent(c, locals));
    ok
}

/// For each operand, whether it must be evaluated into a temporary.
pub fn hoisted(ops: &[Operand], locals: &[Local]) -> Vec<bool> {
    let effects: Vec<bool> = ops.iter().map(|o| has_effects(o.expr)).collect();
    if !effects.iter().any(|e| *e) {
        return vec![false; ops.len()];
    }
    // a variable, field or element can be read later if nothing changes it
    let kept = |i: usize, j: usize| {
        let place = !effects[i] && place_of(ops[i].expr).is_some();
        place && !writes_what_is_read(ops[j].expr, ops[i].expr, locals)
    };
    let free: Vec<bool> = ops.iter().map(|o| o.by_addr || order_independent(o.expr, locals)).collect();
    (0..ops.len())
        .map(|i| {
            !ops[i].by_addr
                && (i + 1..ops.len()).any(|j| (effects[i] && !free[j]) || (effects[j] && !free[i] && !kept(i, j)))
        })
        .collect()
}

/// The index expressions in the place `e`, outermost array first.
pub fn indices(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Field(b, _) => indices(b),
        ExprKind::Index(b, i) => {
            let mut v = indices(b);
            v.push(i);
            v
        }
        _ => Vec::new(),
    }
}

/// What an expression reads or writes: variables of this function, and whether
/// it is anything shared (a static or behind a reference).
#[derive(Default)]
struct Touched {
    locals: Vec<usize>,
    shared: bool,
}

impl Touched {
    fn meets(&self, other: &Touched) -> bool {
        (self.shared && other.shared) || self.locals.iter().any(|l| other.locals.contains(l))
    }

    fn add(&mut self, root: Root, locals: &[Local]) {
        match root {
            Root::Local(id) if !locals[id].by_ref => self.locals.push(id),
            _ => self.shared = true,
        }
    }

    fn reads(&mut self, e: &Expr, locals: &[Local]) {
        match e.kind {
            ExprKind::Local(id) if locals[id].mutable || locals[id].by_ref => self.add(Root::Local(id), locals),
            ExprKind::Static(id) => self.add(Root::Static(id), locals),
            _ => {}
        }
        visit_children(e, &mut |c| self.reads(c, locals));
    }

    fn writes(&mut self, e: &Expr, locals: &[Local]) {
        let mut target = |x: &Expr| {
            if let Some(p) = place_of(x) {
                self.add(p.root, locals);
            }
        };
        match &e.kind {
            ExprKind::Assign(p, _) | ExprKind::Transition(p, ..) => target(p),
            ExprKind::Method(m, r, _) if m.mutates() => target(r),
            ExprKind::Call(_, args) => {
                args.iter().filter(|a| a.mutable).for_each(|a| target(&a.expr));
                self.shared = true;
            }
            _ => {}
        }
        visit_children(e, &mut |c| self.writes(c, locals));
    }
}

/// Whether evaluating `writer` can change the value of `reader`.
fn writes_what_is_read(writer: &Expr, reader: &Expr, locals: &[Local]) -> bool {
    let (mut reads, mut writes) = (Touched::default(), Touched::default());
    reads.reads(reader, locals);
    writes.writes(writer, locals);
    reads.meets(&writes)
}

/// Whether it matters if the indices in `place` are evaluated before or after
/// `other`. C does not say when it evaluates them.
pub fn indices_depend_on(place: &Expr, other: &Expr, locals: &[Local]) -> bool {
    let (mut reads, mut writes) = (Touched::default(), Touched::default());
    indices(place).into_iter().for_each(|i| reads.reads(i, locals));
    writes.writes(other, locals);
    reads.meets(&writes)
}

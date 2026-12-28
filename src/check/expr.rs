//! Expression and statement checking.

use std::collections::HashMap;

use super::generics::GArg;
use super::{has_bits, ide, join_kind, no_value, num_unit, suggest, Checker, Compat, LoopCtx, Site, TypeName};
use crate::ast::{self, BinOp, UnOp};
use crate::diag::{Diagnostic, Span};
use crate::hir::*;
use crate::order;
use crate::symbols;
use crate::units::Unit;

pub(crate) fn mk(kind: ExprKind, ty: Type, span: Span) -> Expr {
    Expr { kind, ty, span }
}

/// `e` after the statements `pins`.
fn with_pins(pins: Vec<Stmt>, e: Expr) -> Expr {
    if pins.is_empty() {
        return e;
    }
    let (ty, span) = (e.ty.clone(), e.span);
    let b = Block { stmts: pins, tail: Some(Box::new(e)), ty: ty.clone(), span };
    mk(ExprKind::Block(Box::new(b)), ty, span)
}

pub(crate) fn error_expr(span: Span) -> Expr {
    mk(ExprKind::Error, Type::Error, span)
}

impl<'a> Checker<'a> {
    // ================================================================ blocks & statements
    pub(crate) fn block(&mut self, b: &ast::Block, expected: Option<&Type>) -> Block {
        self.fx.scopes.push(HashMap::new());
        let mut stmts = Vec::new();
        let mut diverges = false;
        for s in &b.stmts {
            let (st, dv) = self.stmt(s);
            diverges |= dv;
            stmts.push(st);
        }
        let tail = b.tail.as_ref().map(|t| {
            let mut e = self.expr(t, expected);
            if expected == Some(&Type::Void) {
                self.finish(&mut e);
            }
            if diverges {
                // never reached, so no one else will settle its literals
                if let Some(t) = expected.filter(|t| matches!(self.compat(&e.ty, t), Compat::Ok)) {
                    self.retype(&mut e, t);
                }
                self.finish(&mut e);
            }
            Box::new(e)
        });
        self.fx.scopes.pop();
        let ty = if diverges {
            Type::Never
        } else {
            match &tail {
                Some(t) => {
                    if expected == Some(&Type::Void) && t.ty != Type::Never {
                        Type::Void
                    } else {
                        t.ty.clone()
                    }
                }
                None => Type::Void,
            }
        };
        Block { stmts, tail, ty, span: b.span }
    }

    fn stmt(&mut self, s: &ast::Stmt) -> (Stmt, bool) {
        match s {
            ast::Stmt::Let { mutable, name, ty, init, span } => {
                let ann = ty.as_ref().map(|t| self.resolve_type(t));
                let mut e = self.expr(init, ann.as_ref());
                let lty = match ann {
                    Some(t) => {
                        self.coerce(&mut e, &t, Site::Let);
                        t
                    }
                    None => {
                        self.finish(&mut e);
                        match e.ty {
                            Type::Never => Type::Error,
                            ref t => t.clone(),
                        }
                    }
                };
                if lty == Type::Void && !e.ty.is_error() {
                    self.err(
                        Diagnostic::error("E2011", *span, format!("binding `{}` would have type `()`", name.name))
                            .help("call the function as a statement instead"),
                    );
                }
                let diverges = e.ty == Type::Never;
                // the type of `P { .. }` is plain to see
                let plain = matches!(init.kind, ast::ExprKind::StructLit(..));
                self.note_variable(name, &lty, *mutable, LocalKind::Let, ty.is_none() && !plain);
                let id = self.declare(&name.name, lty, *mutable, LocalKind::Let, name.span);
                (Stmt::Let(id, e), diverges)
            }
            ast::Stmt::Expr(e) => {
                let mut x = self.expr(e, Some(&Type::Void));
                self.finish(&mut x);
                let dv = x.ty == Type::Never;
                (Stmt::Expr(x), dv)
            }
            ast::Stmt::While { cond, body, span } => {
                let mut c = self.expr(cond, Some(&Type::Bool));
                self.coerce(&mut c, &Type::Bool, Site::Cond);
                self.fx.loops.push(LoopCtx::default());
                let b = self.block(body, Some(&Type::Void));
                self.fx.loops.pop();
                (Stmt::While { cond: c, body: b, span: *span }, false)
            }
            ast::Stmt::For { var, start, end, body, span } => {
                let mut a = self.expr(start, None);
                let mut b = self.expr(end, None);
                let mut vty = Type::Error;
                match (&a.ty, &b.ty) {
                    (Type::Num(ka, ua), Type::Num(kb, ub)) if ka.is_int() && kb.is_int() => {
                        let (ka, kb, ua, ub) = (*ka, *kb, *ua, *ub);
                        match join_kind(ka, kb) {
                            Some(k) => {
                                let k = k.defaulted();
                                self.retype(&mut a, &Type::Num(k, ua));
                                self.retype(&mut b, &Type::Num(k, ub));
                                if ua != ub {
                                    let msg = format!(
                                        "unit mismatch in range bounds: `{}` vs `{}`",
                                        self.ts(&a.ty),
                                        self.ts(&b.ty)
                                    );
                                    let d = self.unit_mismatch_diag("E2002", end.span, &b.ty, &a.ty, msg);
                                    self.err(d);
                                }
                                vty = Type::Num(k, ua);
                            }
                            None => {
                                let msg = format!(
                                    "mismatched range bound types `{}` and `{}`",
                                    self.ts(&a.ty),
                                    self.ts(&b.ty)
                                );
                                self.err(Diagnostic::error("E2001", start.span.to(end.span), msg));
                            }
                        }
                    }
                    (Type::Error, _) | (_, Type::Error) => {}
                    _ => {
                        let msg = format!(
                            "`for` range bounds must be integers, found `{}` and `{}`",
                            self.ts(&a.ty),
                            self.ts(&b.ty)
                        );
                        self.err(Diagnostic::error("E2001", start.span.to(end.span), msg));
                    }
                }
                let const_bounds = match (self.const_int(&a), self.const_int(&b)) {
                    (Some(x), Some(y)) => Some((x, y)),
                    _ => None,
                };
                self.fx.scopes.push(HashMap::new());
                self.note_variable(var, &vty, false, LocalKind::ForVar, false);
                let v = self.declare(&var.name, vty, false, LocalKind::ForVar, var.span);
                self.fx.loops.push(LoopCtx::default());
                let bd = self.block(body, Some(&Type::Void));
                self.fx.loops.pop();
                self.fx.scopes.pop();
                (Stmt::For { var: v, start: a, end: b, body: bd, const_bounds, span: *span }, false)
            }
            ast::Stmt::Critical { body, span } => {
                self.fx.critical.push(self.fx.loops.len());
                let b = self.block(body, Some(&Type::Void));
                self.fx.critical.pop();
                let diverges = b.ty == Type::Never;
                (Stmt::Critical { body: b, span: *span }, diverges)
            }
            ast::Stmt::Loop { max, body, span } => {
                let max = match max {
                    Some(m) => {
                        let mut e = self.expr(m, None);
                        self.finish(&mut e);
                        match self.const_int(&e) {
                            Some(v) if v >= 0 && e.ty.int_kind().is_some() => Some(v as u64),
                            None if matches!(e.kind, ExprKind::Length(_)) => Some(0),
                            _ => {
                                if !e.ty.is_error() {
                                    self.err(Diagnostic::error(
                                        "E2014",
                                        m.span,
                                        "`loop(max = N)` requires a non-negative integer constant",
                                    ));
                                }
                                Some(0)
                            }
                        }
                    }
                    None => None,
                };
                self.fx.loops.push(LoopCtx::default());
                let b = self.block(body, Some(&Type::Void));
                let ctx = self.fx.loops.pop().unwrap();
                let diverges = max.is_none() && !ctx.has_break;
                (Stmt::Loop { max, body: b, span: *span }, diverges)
            }
        }
    }

    // ================================================================ expressions
    pub(crate) fn expr(&mut self, e: &ast::Expr, expected: Option<&Type>) -> Expr {
        let sp = e.span;
        match &e.kind {
            ast::ExprKind::Int(v, unit) => {
                let u = match unit {
                    Some(u) => match self.eval_unit(u) {
                        Some(u) => u,
                        None => return error_expr(sp),
                    },
                    None => Unit::DIMENSIONLESS,
                };
                mk(ExprKind::Int(*v as i128), Type::Num(NumKind::IntLit, u), sp)
            }
            ast::ExprKind::Float(v, unit) => {
                let u = match unit {
                    Some(u) => match self.eval_unit(u) {
                        Some(u) => u,
                        None => return error_expr(sp),
                    },
                    None => Unit::DIMENSIONLESS,
                };
                mk(ExprKind::Float(*v), Type::Num(NumKind::FloatLit, u), sp)
            }
            ast::ExprKind::Bool(b) => mk(ExprKind::Bool(*b), Type::Bool, sp),
            ast::ExprKind::Unit => {
                let b = Block { stmts: Vec::new(), tail: None, ty: Type::Void, span: sp };
                mk(ExprKind::Block(Box::new(b)), Type::Void, sp)
            }
            ast::ExprKind::Str(s) => mk(ExprKind::Str(s.clone()), Type::Str, sp),
            ast::ExprKind::Path(p) => self.path(p, sp, expected, false),
            ast::ExprKind::Unary(op, x) => self.unary(*op, x, sp, expected),
            ast::ExprKind::Binary(op, l, r) => {
                let allow = matches!(op, BinOp::Eq | BinOp::Ne);
                let lx = self.operand(l, allow);
                let rx = self.operand(r, allow);
                self.binary_typed(*op, lx, rx, sp)
            }
            ast::ExprKind::Assign(op, l, r) => self.assign(*op, l, r, sp),
            ast::ExprKind::Transition(t, state) => self.transition(t, state, sp),
            ast::ExprKind::Call(callee, args) => self.call(callee, args, sp, expected),
            ast::ExprKind::Method { recv, name, targs, unit, args } => {
                self.method(recv, name, targs.as_ref(), unit.as_ref(), args, sp, expected)
            }
            ast::ExprKind::Field(base, name) => self.field(base, name, sp),
            ast::ExprKind::Index(base, idx) => self.index(base, idx, sp),
            ast::ExprKind::GenericPath(p, targs) => {
                let errors = self.d.items.len();
                self.path(p, sp, expected, false);
                if self.d.items.len() == errors {
                    let shown = p.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join("::");
                    self.no_generic_args(&shown, targs.first());
                }
                error_expr(sp)
            }
            ast::ExprKind::StructLit(name, targs, fields) => self.struct_lit(name, targs, fields, sp, expected),
            ast::ExprKind::ArrayLit(xs) => self.array_lit(xs, sp, expected),
            ast::ExprKind::ArrayRepeat(v, n) => self.array_repeat(v, n, sp, expected),
            ast::ExprKind::If(c, t, els) => self.if_expr(c, t, els.as_deref(), sp, expected),
            ast::ExprKind::Match(s, arms) => self.match_expr(s, arms, sp, expected),
            ast::ExprKind::Block(b) => {
                let blk = self.block(b, expected);
                let ty = blk.ty.clone();
                mk(ExprKind::Block(Box::new(blk)), ty, sp)
            }
            ast::ExprKind::Try(x) => self.try_expr(x, sp),
            ast::ExprKind::Cast(x, t) => self.cast(x, t, sp),
            ast::ExprKind::Return(v) => self.ret(v.as_deref(), sp),
            ast::ExprKind::Break | ast::ExprKind::Continue => {
                let is_break = matches!(e.kind, ast::ExprKind::Break);
                self.check_critical_exit(if is_break { "break" } else { "continue" }, sp, true);
                match self.fx.loops.last_mut() {
                    Some(l) => {
                        if is_break {
                            l.has_break = true;
                        }
                    }
                    None => {
                        let w = if is_break { "break" } else { "continue" };
                        self.err(Diagnostic::error("E0101", sp, format!("`{}` outside of a loop", w)));
                    }
                }
                mk(if is_break { ExprKind::Break } else { ExprKind::Continue }, Type::Never, sp)
            }
        }
    }

    /// Operand of a binary operator; fsm state paths are allowed for `==`/`!=`.
    pub(crate) fn operand(&mut self, e: &ast::Expr, allow_state: bool) -> Expr {
        if let ast::ExprKind::Path(p) = &e.kind {
            return self.path(p, e.span, None, allow_state);
        }
        self.expr(e, None)
    }

    fn path(&mut self, path: &[ast::Ident], sp: Span, expected: Option<&Type>, allow_state: bool) -> Expr {
        if path.len() == 1 {
            let name = &path[0].name;
            if ide::is_cursor(&path[0]) {
                self.complete_value(sp);
            }
            if let Some(id) = self.lookup(name) {
                self.note_local(&path[0], id);
                let ty = self.fx.locals[id].ty.clone();
                if ty == Type::Void {
                    self.err(Diagnostic::error(
                        "E2011",
                        sp,
                        format!("`{}` has type `()` and cannot be used as a value", name),
                    ));
                    return error_expr(sp);
                }
                return mk(ExprKind::Local(id), ty, sp);
            }
            if let Some(p) = self.param(name).cloned() {
                self.note_param(name, path[0].span);
                return match p {
                    GArg::Len(n) => {
                        let e = match symbols::length_param(n) {
                            Some(_) => ExprKind::Length(n),
                            None => ExprKind::Int(n as i128),
                        };
                        mk(e, Type::num(NumKind::IntLit), sp)
                    }
                    _ => {
                        let msg = format!("`{}` is a generic parameter, not a value", name);
                        self.err(Diagnostic::error("E1001", sp, msg));
                        error_expr(sp)
                    }
                };
            }
            if let Some(id) = self.const_in(self.cur, &path[0]) {
                self.const_value(id);
                let ty = self.p.consts[id].ty.clone();
                return mk(ExprKind::Const(id), ty, sp);
            }
            if let Some(id) = self.static_in(self.cur, &path[0]) {
                return self.static_ref(id, sp);
            }
            if name == "None" {
                return match expected {
                    Some(t @ Type::Option(_)) => mk(ExprKind::None, t.clone(), sp),
                    _ => {
                        self.err(
                            Diagnostic::error("E2008", sp, "cannot infer the type of `None`")
                                .help("add a type annotation, e.g. `let x: Option<f32> = None;`"),
                        );
                        error_expr(sp)
                    }
                };
            }
            if self.fn_names.contains_key(&(self.cur, name.clone())) {
                self.fn_in(self.cur, &path[0]);
                self.err(
                    Diagnostic::error("E2011", sp, format!("`{}` is a function, not a value", name))
                        .help("functions are not first-class values; call it with `(...)`"),
                );
                return error_expr(sp);
            }
            let mut d = Diagnostic::error("E1001", sp, format!("cannot find value `{}` in this scope", name));
            let mut cands: Vec<String> = self.fx.scopes.iter().flat_map(|s| s.keys().cloned()).collect();
            cands.extend(self.local_names(&self.const_names));
            if let Some(s) = suggest(name, cands.iter().map(String::as_str)) {
                d = d.help(format!("did you mean `{}`?", s));
            }
            self.err(d);
            return error_expr(sp);
        }
        let (last, prefix) = path.split_last().unwrap();
        if ide::is_cursor(last) {
            self.complete_path(prefix, false);
        }
        // `module::CONST`
        if path.len() == 2 {
            if let Some(m) = self.module_alias(&path[0].name) {
                self.note_alias(&path[0]);
                let (a, b) = (&path[0], &path[1]);
                if let Some(id) = self.const_in(m, b) {
                    self.const_value(id);
                    let ty = self.p.consts[id].ty.clone();
                    return mk(ExprKind::Const(id), ty, sp);
                }
                if let Some(id) = self.static_in(m, b) {
                    return self.static_ref(id, sp);
                }
                let key = (m, b.name.clone());
                let mut d = if self.fn_names.contains_key(&key) {
                    Diagnostic::error("E2011", sp, format!("`{}::{}` is a function, not a value", a.name, b.name))
                        .help("functions are not first-class values; call it with `(...)`")
                } else if self.type_names.contains_key(&key) {
                    Diagnostic::error("E1001", sp, format!("`{}::{}` is a type, not a value", a.name, b.name))
                } else {
                    Diagnostic::error(
                        "E1001",
                        b.span,
                        format!("module `{}` has no value `{}`", self.modules[m].name, b.name),
                    )
                };
                let cands: Vec<String> =
                    self.const_names.keys().filter(|(mm, _)| *mm == m).map(|(_, n)| n.clone()).collect();
                if let Some(sg) = suggest(&b.name, cands.iter().map(String::as_str)) {
                    d = d.help(format!("did you mean `{}::{}`?", a.name, sg));
                }
                self.err(d);
                return error_expr(sp);
            }
        }
        // `Type::Variant` / `module::Type::Variant`
        let Some((tn, used)) = self.type_prefix(path) else {
            let shown = path.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::");
            self.err(Diagnostic::error(
                "E1001",
                sp,
                format!("cannot find `{}`: `{}` is not an enum, fsm or imported module", shown, path[0].name),
            ));
            return error_expr(sp);
        };
        if path.len() != used + 1 {
            self.err(Diagnostic::error("E1001", sp, "expected a path of the form `Type::Variant`"));
            return error_expr(sp);
        }
        let tname = path[..used].iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::");
        let b = &path[used];
        self.note_member(b, self.span_of(tn), None);
        match tn {
            TypeName::Enum(i) => match self.p.enums[i].variants.iter().position(|v| *v == b.name) {
                Some(v) => mk(ExprKind::EnumVariant(i, v), Type::Enum(i), sp),
                None => {
                    let mut d =
                        Diagnostic::error("E1001", b.span, format!("enum `{}` has no variant `{}`", tname, b.name));
                    if let Some(s) = suggest(&b.name, self.p.enums[i].variants.iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}::{}`?", tname, s));
                    }
                    self.err(d);
                    error_expr(sp)
                }
            },
            TypeName::Fsm(i) => {
                let Some(s) = self.p.fsms[i].state_index(&b.name) else {
                    let mut d =
                        Diagnostic::error("E1001", b.span, format!("fsm `{}` has no state `{}`", tname, b.name));
                    if let Some(s) = suggest(&b.name, self.p.fsms[i].states.iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}::{}`?", tname, s));
                    }
                    self.err(d);
                    return error_expr(sp);
                };
                if !allow_state {
                    self.err(
                        Diagnostic::error(
                            "E4105",
                            sp,
                            format!("cannot construct fsm state `{}::{}` directly", tname, b.name),
                        )
                        .label("forged state value")
                        .note("fsm states may only appear in patterns and as operands of `==` / `!=`")
                        .help(format!(
                            "start in the initial state with `{}::new()` and change state with `place -> {}`",
                            tname, b.name
                        )),
                    );
                }
                mk(ExprKind::FsmState(i, s), Type::Fsm(i), sp)
            }
            TypeName::Struct(_) | TypeName::Generic(_) | TypeName::Trait(_) => {
                let what = if matches!(tn, TypeName::Trait(_)) { "trait" } else { "struct" };
                self.err(Diagnostic::error(
                    "E1001",
                    sp,
                    format!("cannot find `{}::{}`: `{}` is a {}, not an enum or fsm", tname, b.name, tname, what),
                ));
                error_expr(sp)
            }
        }
    }

    fn unary(&mut self, op: UnOp, x: &ast::Expr, sp: Span, expected: Option<&Type>) -> Expr {
        let hint = match expected {
            Some(t @ Type::Num(..)) => Some(t),
            _ => None,
        };
        let e = self.expr(x, hint);
        let ty = e.ty.clone();
        // fold negated literals so `-128` is checked as a single literal
        if op == UnOp::Neg {
            match e.kind {
                ExprKind::Int(v) => return mk(ExprKind::Int(-v), ty, sp),
                ExprKind::Float(v) => return mk(ExprKind::Float(-v), ty, sp),
                _ => {}
            }
        }
        match (op, &ty) {
            (_, Type::Error) => error_expr(sp),
            (_, Type::Never) => {
                self.err(no_value(e.span));
                error_expr(sp)
            }
            (UnOp::Neg, Type::Num(k, _)) => {
                if !k.is_signed() && !k.is_float() {
                    let mut d =
                        Diagnostic::error("E2011", sp, format!("cannot negate unsigned type `{}`", self.ts(&ty)));
                    if let NumKind::Param(id, _) = k {
                        let n = symbols::name(*id);
                        d.message = format!("cannot negate `{}`, which may be an unsigned type", self.ts(&ty));
                        d = d.help(format!("allow only signed types with `{}: Signed` or `{}: Float`", n, n));
                    }
                    self.err(d);
                }
                mk(ExprKind::Unary(op, Box::new(e)), ty, sp)
            }
            (UnOp::Not, Type::Bool) => mk(ExprKind::Unary(op, Box::new(e)), ty, sp),
            (UnOp::Not, Type::Num(k, u)) if k.is_int() && u.is_dimensionless() => {
                mk(ExprKind::Unary(op, Box::new(e)), ty, sp)
            }
            _ => {
                let s = if op == UnOp::Neg { "-" } else { "!" };
                self.err(Diagnostic::error(
                    "E2011",
                    sp,
                    format!("unary `{}` cannot be applied to type `{}`", s, self.ts(&ty)),
                ));
                error_expr(sp)
            }
        }
    }

    pub(crate) fn binary_typed(&mut self, op: BinOp, mut l: Expr, mut r: Expr, sp: Span) -> Expr {
        if l.ty.is_error() || r.ty.is_error() {
            return error_expr(sp);
        }
        if let Some(x) = [&l, &r].into_iter().find(|x| x.ty == Type::Never) {
            self.err(no_value(x.span));
            return error_expr(sp);
        }
        match op {
            BinOp::And | BinOp::Or => {
                self.coerce(&mut l, &Type::Bool, Site::Cond);
                self.coerce(&mut r, &Type::Bool, Site::Cond);
                return mk(ExprKind::Binary(op, Box::new(l), Box::new(r)), Type::Bool, sp);
            }
            BinOp::Eq | BinOp::Ne => {
                let same_nonnum = match (&l.ty, &r.ty) {
                    (Type::Bool, Type::Bool) => true,
                    (Type::Enum(a), Type::Enum(b)) | (Type::Fsm(a), Type::Fsm(b)) => a == b,
                    (Type::Num(..), Type::Num(..)) => false,
                    _ => {
                        let msg = format!(
                            "cannot compare `{}` with `{}` using `{}`",
                            self.ts(&l.ty),
                            self.ts(&r.ty),
                            op.symbol()
                        );
                        self.err(Diagnostic::error(
                            if std::mem::discriminant(&l.ty) == std::mem::discriminant(&r.ty) {
                                "E2011"
                            } else {
                                "E2001"
                            },
                            sp,
                            msg,
                        ));
                        return mk(ExprKind::Error, Type::Bool, sp);
                    }
                };
                if same_nonnum {
                    return mk(ExprKind::Binary(op, Box::new(l), Box::new(r)), Type::Bool, sp);
                }
            }
            _ => {}
        }
        // numeric operators
        let (Type::Num(kl, ul), Type::Num(kr, ur)) = (l.ty.clone(), r.ty.clone()) else {
            let msg = format!(
                "operator `{}` cannot be applied to `{}` and `{}`",
                op.symbol(),
                self.ts(&l.ty),
                self.ts(&r.ty)
            );
            self.err(Diagnostic::error("E2011", sp, msg));
            return error_expr(sp);
        };
        let is_shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let k = if is_shift {
            if !kl.is_int() || !kr.is_int() {
                self.err(Diagnostic::error("E2011", sp, "shift operands must be integers"));
                return error_expr(sp);
            }
            if kr.is_soft() {
                self.retype(&mut r, &Type::num(NumKind::U32));
            }
            kl
        } else {
            match join_kind(kl, kr) {
                Some(k) => {
                    if kl != k {
                        self.retype(&mut l, &Type::Num(k, ul));
                    }
                    if kr != k {
                        self.retype(&mut r, &Type::Num(k, ur));
                    }
                    k
                }
                None => {
                    let msg = format!(
                        "mismatched numeric types in `{}`: `{}` and `{}`",
                        op.symbol(),
                        self.ts(&l.ty),
                        self.ts(&r.ty)
                    );
                    self.err(
                        Diagnostic::error("E2001", sp, msg)
                            .secondary(l.span, format!("`{}`", self.ts(&l.ty)))
                            .secondary(r.span, format!("`{}`", self.ts(&r.ty)))
                            .help("Tachyon has no implicit numeric conversions; use `as`"),
                    );
                    return error_expr(sp);
                }
            }
        };
        let unit_check = |c: &mut Self, l: &Expr, r: &Expr| {
            if ul != ur {
                let msg = format!("unit mismatch in `{}`: `{}` vs `{}`", op.symbol(), c.ts(&l.ty), c.ts(&r.ty));
                let d = c
                    .unit_mismatch_diag("E2002", sp, &r.ty, &l.ty, msg)
                    .secondary(l.span, format!("this has unit `{}`", ul))
                    .secondary(r.span, format!("this has unit `{}`", ur));
                c.err(d);
            }
        };
        let ty = match op {
            BinOp::Add | BinOp::Sub | BinOp::Rem => {
                unit_check(self, &l, &r);
                Type::Num(k, ul)
            }
            BinOp::Mul | BinOp::Div => {
                let u = if op == BinOp::Mul { ul.try_mul(&ur) } else { ul.try_div(&ur) };
                let Some(u) = u else {
                    let msg = format!("the unit of `{}` {} `{}` is out of range", ul, op.symbol(), ur);
                    self.err(
                        Diagnostic::error("E2007", sp, msg)
                            .help("convert to base units with `.to[..]()` or drop the unit with `.value()` first"),
                    );
                    return error_expr(sp);
                };
                Type::Num(k, u)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                unit_check(self, &l, &r);
                // comparisons don't propagate types outward: default literals now
                self.finish(&mut l);
                self.finish(&mut r);
                Type::Bool
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                if !k.is_int() || !ul.is_dimensionless() || (!is_shift && !ur.is_dimensionless()) {
                    let msg = format!(
                        "bitwise `{}` requires dimensionless integers, found `{}` and `{}`",
                        op.symbol(),
                        self.ts(&l.ty),
                        self.ts(&r.ty)
                    );
                    self.err(Diagnostic::error("E2011", sp, msg));
                }
                Type::Num(k, ul)
            }
            BinOp::And | BinOp::Or => unreachable!(),
        };
        mk(ExprKind::Binary(op, Box::new(l), Box::new(r)), ty, sp)
    }

    fn require_mut_place(&mut self, e: &Expr, what: &str) -> bool {
        let Some(p) = place_of(e) else {
            self.err(Diagnostic::error(
                "E3006",
                e.span,
                format!("{} must be a place (a variable, field or array element)", what),
            ));
            return false;
        };
        let Root::Local(root) = p.root else { return true }; // statics are `static mut`
        let l = &self.fx.locals[root];
        if !l.mutable {
            let name = l.name.clone();
            let mut d = Diagnostic::error("E3002", e.span, format!("cannot mutate immutable `{}`", name))
                .label(format!("{} requires a mutable place", what))
                .secondary(l.span, format!("`{}` declared here without `mut`", name));
            d = match l.kind {
                LocalKind::Param => d.help(format!("declare the parameter as `mut {}` and pass it with `mut`", name)),
                LocalKind::Let => d.help(format!("declare it with `let mut {}`", name)),
                _ => d.note("pattern bindings and `for` variables are immutable"),
            };
            self.err(d);
            return false;
        }
        true
    }

    fn assign(&mut self, op: Option<BinOp>, l: &ast::Expr, r: &ast::Expr, sp: Span) -> Expr {
        let mut lhs = self.expr(l, None);
        let mut pins = Vec::new();
        let mut value = match op {
            Some(op) => {
                let rx = self.expr(r, None);
                self.pin_indices(&mut lhs, Some(&rx), &mut pins);
                self.binary_typed(op, lhs.clone(), rx, sp)
            }
            None => {
                let v = self.expr(r, Some(&lhs.ty));
                self.pin_indices(&mut lhs, Some(&v), &mut pins);
                v
            }
        };
        if lhs.ty.is_error() {
            return mk(ExprKind::Error, Type::Void, sp);
        }
        self.coerce(&mut value, &lhs.ty, Site::Assign);
        if self.require_mut_place(&lhs, "the left-hand side of an assignment") && self.p.contains_fsm(&lhs.ty) {
            let fsm_desc = self.ts(&lhs.ty);
            self.err(
                Diagnostic::error(
                    "E4105",
                    sp,
                    format!("cannot assign a value of type `{}`: it contains a verified fsm", fsm_desc),
                )
                .note("fsm values change state only through `place -> State` transitions")
                .help("perform a transition instead, e.g. `mode -> Idle`"),
            );
        }
        with_pins(pins, mk(ExprKind::Assign(Box::new(lhs), Box::new(value)), Type::Void, sp))
    }

    /// Evaluates the indices in `place` into variables of their own if it
    /// matters when, or how often, they are evaluated.
    fn pin_indices(&mut self, place: &mut Expr, value: Option<&Expr>, pins: &mut Vec<Stmt>) {
        let effects = order::indices(place).into_iter().any(order::has_effects);
        if effects || value.is_some_and(|v| order::indices_depend_on(place, v, &self.fx.locals)) {
            self.pin(place, pins);
        }
    }

    fn pin(&mut self, place: &mut Expr, pins: &mut Vec<Stmt>) {
        match &mut place.kind {
            ExprKind::Field(b, _) => self.pin(b, pins),
            ExprKind::Index(b, i) => {
                self.pin(b, pins);
                if !matches!(i.kind, ExprKind::Int(_) | ExprKind::Const(_)) {
                    let id = self.fx.locals.len();
                    self.fx.locals.push(Local {
                        name: "index".into(),
                        ty: i.ty.clone(),
                        mutable: false,
                        by_ref: false,
                        kind: LocalKind::Let,
                        span: i.span,
                    });
                    let pinned = mk(ExprKind::Local(id), i.ty.clone(), i.span);
                    pins.push(Stmt::Let(id, std::mem::replace(&mut **i, pinned)));
                }
            }
            _ => {}
        }
    }

    fn transition(&mut self, t: &ast::Expr, state: &[ast::Ident], sp: Span) -> Expr {
        let mut target = self.expr(t, None);
        let fid = match &target.ty {
            Type::Fsm(i) => *i,
            Type::Error => return mk(ExprKind::Error, Type::Void, sp),
            other => {
                let msg = format!("transition target must be an fsm value, found `{}`", self.ts(other));
                self.err(Diagnostic::error("E2001", target.span, msg));
                return mk(ExprKind::Error, Type::Void, sp);
            }
        };
        let Some(si) = self.state_named(fid, state, sp) else {
            return mk(ExprKind::Error, Type::Void, sp);
        };
        self.require_mut_place(&target, "the target of a transition");
        let mut pins = Vec::new();
        self.pin_indices(&mut target, None, &mut pins);
        with_pins(pins, mk(ExprKind::Transition(Box::new(target), fid, si), Type::Void, sp))
    }

    /// The state of fsm `fid` that a path (`S`, `F::S`, `m::F::S`) names.
    pub(crate) fn state_named(&mut self, fid: usize, state: &[ast::Ident], sp: Span) -> Option<usize> {
        let fsm_name = self.p.fsms[fid].name.clone();
        let Some(sname) = state.last() else {
            self.err(Diagnostic::error("E1001", sp, "invalid state path"));
            return None;
        };
        if state.len() > 1 {
            let prefix = &state[..state.len() - 1];
            let ok =
                matches!(self.type_prefix(prefix), Some((TypeName::Fsm(i), used)) if i == fid && used == prefix.len());
            if !ok {
                let shown = state.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join("::");
                self.err(Diagnostic::error(
                    "E2001",
                    prefix[0].span.to(prefix[prefix.len() - 1].span),
                    format!("expected a state of fsm `{}`, found `{}`", fsm_name, shown),
                ));
                return None;
            }
        }
        self.note_member(sname, self.p.fsms[fid].span, None);
        if ide::is_cursor(sname) {
            self.complete_state(fid);
        }
        let Some(si) = self.p.fsms[fid].state_index(&sname.name) else {
            let mut d =
                Diagnostic::error("E1001", sname.span, format!("fsm `{}` has no state `{}`", fsm_name, sname.name));
            if let Some(s) = suggest(&sname.name, self.p.fsms[fid].states.iter().map(String::as_str)) {
                d = d.help(format!("did you mean `{}`?", s));
            }
            self.err(d);
            return None;
        };
        Some(si)
    }

    fn field(&mut self, base: &ast::Expr, name: &ast::Ident, sp: Span) -> Expr {
        let b = self.expr(base, None);
        if ide::is_cursor(name) {
            self.complete_member(&b.ty);
        }
        match &b.ty {
            Type::Struct(i) => {
                let i = *i;
                match self.p.structs[i].fields.iter().position(|(n, _)| *n == name.name) {
                    Some(fi) => {
                        let ty = self.p.structs[i].fields[fi].1.clone();
                        self.note_member(name, self.p.structs[i].span, Some(&ty));
                        mk(ExprKind::Field(Box::new(b), fi), ty, sp)
                    }
                    None => {
                        let s = &self.p.structs[i];
                        let mut d = Diagnostic::error(
                            "E1004",
                            name.span,
                            format!("struct `{}` has no field `{}`", s.name, name.name),
                        );
                        d = match suggest(&name.name, s.fields.iter().map(|(n, _)| n.as_str())) {
                            Some(sg) => d.help(format!("did you mean `{}`?", sg)),
                            None => d.note(format!(
                                "available fields: {}",
                                s.fields.iter().map(|(n, _)| format!("`{}`", n)).collect::<Vec<_>>().join(", ")
                            )),
                        };
                        self.err(d);
                        error_expr(sp)
                    }
                }
            }
            Type::Error => error_expr(sp),
            other => {
                let msg = format!("type `{}` has no fields", self.ts(other));
                self.err(Diagnostic::error("E2011", sp, msg));
                error_expr(sp)
            }
        }
    }

    fn index(&mut self, base: &ast::Expr, idx: &ast::Expr, sp: Span) -> Expr {
        let b = self.expr(base, None);
        let mut i = self.expr(idx, None);
        self.finish(&mut i);
        let (elem, n) = match &b.ty {
            Type::Array(t, n) => ((**t).clone(), *n),
            Type::Error => return error_expr(sp),
            Type::RingBuf(..) => {
                let msg = format!("`{}` cannot be indexed with `[]`", self.ts(&b.ty));
                self.err(Diagnostic::error("E2011", sp, msg).help("use `.get(i)`, which returns `Option<T>`"));
                return error_expr(sp);
            }
            other => {
                let msg = format!("type `{}` cannot be indexed", self.ts(other));
                self.err(Diagnostic::error("E2011", sp, msg));
                return error_expr(sp);
            }
        };
        match &i.ty {
            Type::Num(k, u) if k.is_int() && u.is_dimensionless() => {}
            Type::Error => return error_expr(sp),
            other => {
                let msg = format!("array index must be a dimensionless integer, found `{}`", self.ts(other));
                self.err(Diagnostic::error("E2001", i.span, msg));
                return error_expr(sp);
            }
        }
        // everything else is up to `bounds.rs`
        if let Some(v) = self.const_int(&i).filter(|v| *v < 0 || *v >= n as i128) {
            self.err(crate::bounds::constant_out_of_range(i.span, v, n));
        }
        mk(ExprKind::Index(Box::new(b), Box::new(i)), elem, sp)
    }

    fn unknown_field(&mut self, name: &str, fname: &ast::Ident, decl: &[(String, Type)]) {
        let mut d = Diagnostic::error("E1004", fname.span, format!("struct `{}` has no field `{}`", name, fname.name));
        if let Some(s) = suggest(&fname.name, decl.iter().map(|(n, _)| n.as_str())) {
            d = d.help(format!("did you mean `{}`?", s));
        }
        self.err(d);
    }

    fn missing_fields(&mut self, name: &str, missing: &[String], sp: Span) {
        if missing.is_empty() {
            return;
        }
        let s = if missing.len() > 1 { "s" } else { "" };
        let msg = format!("missing field{} {} in initializer of `{}`", s, missing.join(", "), name);
        self.err(Diagnostic::error("E1004", sp, msg));
    }

    fn struct_lit(
        &mut self,
        path: &[ast::Ident],
        targs: &[ast::PathArgs],
        fields: &[(ast::Ident, ast::Expr)],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let shown = path.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join("::");
        // the values of a generic struct are checked first, to find its arguments
        let mut early: Vec<Option<Expr>> = vec![None; fields.len()];
        let found = match self.type_prefix(path) {
            Some(_) if self.param(&path[0].name).is_some() => {
                // `Self { .. }`
                self.no_generic_args(&shown, targs.first());
                match self.param(&path[0].name) {
                    Some(GArg::Type(Type::Struct(i))) if path.len() == 1 => Some(*i),
                    _ => None,
                }
            }
            Some((TypeName::Struct(i), used)) if used == path.len() => {
                self.no_generic_args(&shown, targs.first());
                Some(i)
            }
            Some((TypeName::Generic(g), used)) if used == path.len() => {
                let given = targs.iter().find(|a| a.seg == used - 1);
                self.no_generic_args(&path[0].name, targs.iter().find(|a| a.seg != used - 1));
                let (i, values) = self.infer_struct(g, &shown, given, fields, expected, sp);
                early = values;
                if i.is_none() {
                    let decl = self.generic_fields(g);
                    let owner = self.span_of(TypeName::Generic(g));
                    if fields.iter().any(|f| ide::is_cursor(&f.0)) {
                        self.complete_field(owner, &decl, fields);
                    }
                    for ((n, f), v) in fields.iter().zip(&early) {
                        self.note_member(n, owner, None);
                        if v.is_none() {
                            self.expr(f, None);
                        }
                        if !decl.is_empty() && !decl.iter().any(|(m, _)| *m == n.name) {
                            self.unknown_field(&shown, n, &decl);
                        }
                    }
                    let missing: Vec<String> = decl
                        .iter()
                        .filter(|(n, _)| !fields.iter().any(|(f, _)| f.name == *n))
                        .map(|(n, _)| format!("`{}`", n))
                        .collect();
                    self.missing_fields(&shown, &missing, sp);
                    return error_expr(sp);
                }
                i
            }
            _ => None,
        };
        let name = &ast::Ident { name: shown.clone(), span: path[0].span.to(path[path.len() - 1].span) };
        let si = match found {
            Some(i) => i,
            _ => {
                self.err(Diagnostic::error("E1003", name.span, format!("cannot find struct `{}`", name.name)));
                for (_, f) in fields {
                    self.expr(f, None);
                }
                return error_expr(sp);
            }
        };
        let decl = self.p.structs[si].fields.clone();
        let owner = self.p.structs[si].span;
        if fields.iter().any(|f| ide::is_cursor(&f.0)) {
            self.complete_field(owner, &decl, fields);
        }
        let mut vals: Vec<Option<Expr>> = vec![None; decl.len()];
        let mut written = Vec::new();
        for ((fname, fexpr), early) in fields.iter().zip(early) {
            match decl.iter().position(|(n, _)| *n == fname.name) {
                Some(fi) => {
                    let fty = decl[fi].1.clone();
                    self.note_member(fname, owner, Some(&fty));
                    let mut v = early.unwrap_or_else(|| self.expr(fexpr, Some(&fty)));
                    self.coerce(&mut v, &fty, Site::Field);
                    if vals[fi].is_some() {
                        self.err(Diagnostic::error(
                            "E1004",
                            fname.span,
                            format!("field `{}` is initialized more than once", fname.name),
                        ));
                    }
                    vals[fi] = Some(v);
                    written.push(fi);
                }
                None => {
                    self.expr(fexpr, None);
                    self.unknown_field(&name.name, fname, &decl);
                }
            }
        }
        let missing: Vec<String> =
            decl.iter().zip(&vals).filter(|(_, v)| v.is_none()).map(|((n, _), _)| format!("`{}`", n)).collect();
        self.missing_fields(&name.name, &missing, sp);
        let mut vals: Vec<Expr> = vals.into_iter().map(|v| v.unwrap_or_else(|| error_expr(sp))).collect();
        let ty = Type::Struct(si);
        if written.is_sorted() || !vals.iter().any(crate::order::has_effects) {
            return mk(ExprKind::StructLit(si, vals), ty, sp);
        }
        // the literal is stored in declaration order, but its fields are
        // evaluated in the order they are written
        let mut stmts = Vec::new();
        self.fx.scopes.push(Default::default());
        for fi in written {
            if crate::order::order_independent(&vals[fi], &self.fx.locals) {
                continue;
            }
            let (fty, vsp) = (decl[fi].1.clone(), vals[fi].span);
            let id = self.declare(&decl[fi].0, fty.clone(), false, LocalKind::Let, vsp);
            let v = std::mem::replace(&mut vals[fi], mk(ExprKind::Local(id), fty, vsp));
            stmts.push(Stmt::Let(id, v));
        }
        self.fx.scopes.pop();
        let lit = mk(ExprKind::StructLit(si, vals), ty.clone(), sp);
        let b = Block { stmts, tail: Some(Box::new(lit)), ty: ty.clone(), span: sp };
        mk(ExprKind::Block(Box::new(b)), ty, sp)
    }

    fn array_lit(&mut self, xs: &[ast::Expr], sp: Span, expected: Option<&Type>) -> Expr {
        if let Some(Type::Array(t, n)) = expected {
            let (t, n) = ((**t).clone(), *n);
            let mut out = Vec::new();
            for x in xs {
                let mut e = self.expr(x, Some(&t));
                self.coerce(&mut e, &t, Site::Elem);
                out.push(e);
            }
            if out.len() as u64 != n {
                self.err(Diagnostic::error(
                    "E2001",
                    sp,
                    format!("expected an array of {} elements, found {}", n, out.len()),
                ));
                return error_expr(sp);
            }
            return mk(ExprKind::ArrayLit(out), Type::Array(Box::new(t), n), sp);
        }
        if xs.is_empty() {
            self.err(Diagnostic::error("E2008", sp, "cannot infer the type of an empty array literal"));
            return error_expr(sp);
        }
        let mut out: Vec<Expr> = xs.iter().map(|x| self.expr(x, None)).collect();
        let mut joined = out[0].ty.clone();
        for e in &out[1..] {
            match self.join_ty(&joined, &e.ty) {
                Some(t) => joined = t,
                None => {
                    let msg = format!(
                        "array elements have incompatible types `{}` and `{}`",
                        self.ts(&joined),
                        self.ts(&e.ty)
                    );
                    self.err(Diagnostic::error("E2001", e.span, msg));
                    return error_expr(sp);
                }
            }
        }
        for e in out.iter_mut() {
            self.retype(e, &joined);
        }
        let n = out.len() as u64;
        mk(ExprKind::ArrayLit(out), Type::Array(Box::new(joined), n), sp)
    }

    fn array_repeat(&mut self, v: &ast::Expr, n: &ast::Expr, sp: Span, expected: Option<&Type>) -> Expr {
        let mut ne = self.expr(n, None);
        self.finish(&mut ne);
        let count = match (&ne.kind, self.const_int(&ne)) {
            (ExprKind::Length(n), _) => *n,
            (_, Some(c)) if c >= 1 && ne.ty.int_kind().is_some() => c as u64,
            _ => {
                if !ne.ty.is_error() {
                    self.err(Diagnostic::error(
                        "E2014",
                        n.span,
                        "array repeat count must be a positive integer constant",
                    ));
                }
                return error_expr(sp);
            }
        };
        let elem_hint = match expected {
            Some(Type::Array(t, _)) => Some((**t).clone()),
            _ => None,
        };
        let mut ve = self.expr(v, elem_hint.as_ref());
        if let Some(t) = &elem_hint {
            self.coerce(&mut ve, t, Site::Elem);
        }
        let ty = Type::Array(Box::new(ve.ty.clone()), count);
        mk(ExprKind::ArrayRepeat(Box::new(ve), count), ty, sp)
    }

    /// Least common type of two branch types (literals adopt concrete types).
    pub(crate) fn join_ty(&self, a: &Type, b: &Type) -> Option<Type> {
        match (a, b) {
            (Type::Never, t) | (t, Type::Never) => Some(t.clone()),
            (Type::Error, _) | (_, Type::Error) => Some(Type::Error),
            (Type::Num(ka, ua), Type::Num(kb, ub)) => {
                if ua != ub {
                    return None;
                }
                Some(Type::Num(join_kind(*ka, *kb)?, *ua))
            }
            (Type::Array(x, n), Type::Array(y, m)) if n == m => Some(Type::Array(Box::new(self.join_ty(x, y)?), *n)),
            (Type::Option(x), Type::Option(y)) => Some(Type::Option(Box::new(self.join_ty(x, y)?))),
            (Type::Result(x1, y1), Type::Result(x2, y2)) => {
                Some(Type::Result(Box::new(self.join_ty(x1, x2)?), Box::new(self.join_ty(y1, y2)?)))
            }
            (x, y) if x == y => Some(x.clone()),
            _ => None,
        }
    }

    fn branch_mismatch(&mut self, a: &Type, b: &Type, sp: Span, what: &str) {
        let same_unitless = match (a, b) {
            (Type::Num(ka, _), Type::Num(kb, _)) => join_kind(*ka, *kb).is_some(),
            _ => false,
        };
        let msg = format!("{} have incompatible types: `{}` and `{}`", what, self.ts(a), self.ts(b));
        if same_unitless {
            let d = self.unit_mismatch_diag("E2003", sp, b, a, msg);
            self.err(d);
        } else {
            self.err(Diagnostic::error("E2001", sp, msg));
        }
    }

    fn if_expr(
        &mut self,
        c: &ast::Expr,
        then: &ast::Block,
        els: Option<&ast::Expr>,
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let mut cond = self.expr(c, Some(&Type::Bool));
        self.coerce(&mut cond, &Type::Bool, Site::Cond);
        let discard = expected == Some(&Type::Void);
        let mut t = self.block(then, expected);
        let Some(els) = els else {
            if !discard && !matches!(t.ty, Type::Void | Type::Never | Type::Error) {
                let msg = format!("`if` without `else` has type `()`, but its block has type `{}`", self.ts(&t.ty));
                self.err(Diagnostic::error("E2001", sp, msg).help("add an `else` branch"));
            }
            if let Some(tl) = &mut t.tail {
                self.finish(tl);
            }
            return mk(ExprKind::If(Box::new(cond), Box::new(t), None), Type::Void, sp);
        };
        let mut e = self.expr(els, expected);
        let ty = if discard {
            if let Some(tl) = &mut t.tail {
                self.finish(tl);
            }
            self.finish(&mut e);
            if t.ty == Type::Never && e.ty == Type::Never {
                Type::Never
            } else {
                Type::Void
            }
        } else if let Some(want) = expected.filter(|w| !matches!(w, Type::Error)) {
            let want = want.clone();
            if matches!(self.compat(&t.ty, &want), super::Compat::Ok)
                && matches!(self.compat(&e.ty, &want), super::Compat::Ok)
            {
                self.coerce_block(&mut t, &want, Site::Branch);
                self.coerce(&mut e, &want, Site::Branch);
                if t.ty == Type::Never && e.ty == Type::Never {
                    Type::Never
                } else {
                    want
                }
            } else {
                self.join_branches_if(&mut t, &mut e, sp)
            }
        } else {
            self.join_branches_if(&mut t, &mut e, sp)
        };
        mk(ExprKind::If(Box::new(cond), Box::new(t), Some(Box::new(e))), ty, sp)
    }

    fn join_branches_if(&mut self, t: &mut Block, e: &mut Expr, sp: Span) -> Type {
        match self.join_ty(&t.ty, &e.ty) {
            Some(j) => {
                if j != Type::Never {
                    self.retype_block_pub(t, &j);
                    self.retype(e, &j);
                }
                j
            }
            None => {
                let (a, b) = (t.ty.clone(), e.ty.clone());
                self.branch_mismatch(&a, &b, sp, "`if` and `else` branches");
                Type::Error
            }
        }
    }

    pub(crate) fn retype_block_pub(&mut self, b: &mut Block, want: &Type) {
        if let Some(t) = &mut b.tail {
            self.retype(t, want);
        }
        if b.ty.is_soft() {
            b.ty = want.clone();
        }
    }

    fn match_expr(&mut self, s: &ast::Expr, arms: &[ast::Arm], sp: Span, expected: Option<&Type>) -> Expr {
        let mut scrut = self.expr(s, None);
        self.finish(&mut scrut);
        let sty = scrut.ty.clone();
        if !matches!(
            sty,
            Type::Bool
                | Type::Enum(_)
                | Type::Fsm(_)
                | Type::Option(_)
                | Type::Result(..)
                | Type::Error
                | Type::Num(..)
        ) {
            let msg = format!("cannot `match` on a value of type `{}`", self.ts(&sty));
            self.err(Diagnostic::error("E2011", scrut.span, msg));
        }
        if let Type::Num(k, _) = sty {
            if !k.is_int() {
                self.err(Diagnostic::error("E2011", scrut.span, "cannot `match` on floating-point values"));
            }
        }
        let discard = expected == Some(&Type::Void);
        let mut out = Vec::new();
        for a in arms {
            self.fx.scopes.push(HashMap::new());
            let pat = self.pat(&a.pat, &sty);
            let mut body = self.expr(&a.body, expected);
            if discard {
                self.finish(&mut body);
            }
            self.fx.scopes.pop();
            out.push(Arm { pat, body, span: a.span });
        }
        self.check_exhaustive(&out, &sty, sp, scrut.span);
        let ty = if out.is_empty() {
            Type::Never
        } else if discard {
            if out.iter().all(|a| a.body.ty == Type::Never) {
                Type::Never
            } else {
                Type::Void
            }
        } else {
            let want = expected.filter(|w| !matches!(w, Type::Error)).cloned();
            let all_ok = want
                .as_ref()
                .map(|w| out.iter().all(|a| matches!(self.compat(&a.body.ty, w), super::Compat::Ok)))
                .unwrap_or(false);
            if let (true, Some(w)) = (all_ok, want) {
                for a in out.iter_mut() {
                    self.coerce(&mut a.body, &w, Site::Branch);
                }
                if out.iter().all(|a| a.body.ty == Type::Never) {
                    Type::Never
                } else {
                    w
                }
            } else {
                let mut j = Type::Never;
                let mut ok = true;
                for a in &out {
                    match self.join_ty(&j, &a.body.ty) {
                        Some(t) => j = t,
                        None => {
                            let (x, y) = (j.clone(), a.body.ty.clone());
                            self.branch_mismatch(&x, &y, a.body.span, "`match` arms");
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    if j != Type::Never {
                        for a in out.iter_mut() {
                            self.retype(&mut a.body, &j);
                        }
                    }
                    j
                } else {
                    Type::Error
                }
            }
        };
        mk(ExprKind::Match(Box::new(scrut), out), ty, sp)
    }

    fn try_expr(&mut self, x: &ast::Expr, sp: Span) -> Expr {
        let mut inner = self.expr(x, None);
        self.finish(&mut inner);
        self.check_critical_exit("?", sp, false);
        if self.fx.in_const {
            self.err(Diagnostic::error("E2010", sp, "`?` cannot be used in a constant"));
            return error_expr(sp);
        }
        let ret = self.fx.ret.clone();
        let ty = match (&inner.ty, &ret) {
            (Type::Error, _) => return error_expr(sp),
            (Type::Option(t), Type::Option(_)) => (**t).clone(),
            (Type::Result(t, e1), Type::Result(_, e2)) => {
                if !matches!(self.compat(e1, e2), super::Compat::Ok) {
                    let msg = format!(
                        "`?` would propagate error type `{}`, but the function returns `{}`",
                        self.ts(e1),
                        self.ts(&ret)
                    );
                    self.err(Diagnostic::error("E2010", sp, msg));
                }
                (**t).clone()
            }
            (Type::Option(_), _) | (Type::Result(..), _) => {
                let msg = format!(
                    "`?` on `{}` requires the enclosing function to return a compatible {}, but it returns `{}`",
                    self.ts(&inner.ty),
                    if matches!(inner.ty, Type::Option(_)) { "`Option`" } else { "`Result`" },
                    self.ts(&ret)
                );
                self.err(Diagnostic::error("E2010", sp, msg));
                return error_expr(sp);
            }
            (other, _) => {
                let msg = format!("`?` cannot be applied to type `{}`", self.ts(other));
                self.err(Diagnostic::error("E2010", sp, msg));
                return error_expr(sp);
            }
        };
        mk(ExprKind::Try(Box::new(inner)), ty, sp)
    }

    fn cast(&mut self, x: &ast::Expr, t: &ast::TypeExpr, sp: Span) -> Expr {
        let mut inner = self.expr(x, None);
        let target = self.resolve_type(t);
        let explicit_unit = matches!(&t.kind, ast::TypeExprKind::Named { unit: Some(_), .. });
        match (&inner.ty, &target) {
            (Type::Error, _) | (_, Type::Error) => error_expr(sp),
            (Type::Num(ik, iu), Type::Num(tk, tu)) => {
                let (ik, iu, tk) = (*ik, *iu, *tk);
                if explicit_unit && iu != *tu {
                    let msg = format!("a cast cannot change units: `{}` as `{}`", self.ts(&inner.ty), self.ts(&target));
                    let d = Diagnostic::error("E2012", sp, msg).help("use `.to[unit]()` to convert between units");
                    self.err(d);
                }
                if !tk.allows_units() && !iu.is_dimensionless() {
                    let msg = format!(
                        "cannot cast `{}` to `{}`: the target type cannot carry units",
                        self.ts(&inner.ty),
                        tk.name()
                    );
                    self.err(
                        Diagnostic::error("E2012", sp, msg).help("strip the unit explicitly with `.value()` first"),
                    );
                }
                if ik.is_soft() {
                    if join_kind(ik, tk).is_some() && (tk.is_int() || !has_bits(&inner)) {
                        self.retype(&mut inner, &Type::Num(tk, iu));
                    } else {
                        self.finish(&mut inner);
                    }
                }
                mk(ExprKind::Cast(Box::new(inner)), Type::Num(tk, iu), sp)
            }
            (a, b) => {
                let msg = format!("cannot cast `{}` as `{}`", self.ts(a), self.ts(b));
                self.err(Diagnostic::error("E2012", sp, msg).note("`as` only converts between numeric types"));
                error_expr(sp)
            }
        }
    }

    fn ret(&mut self, v: Option<&ast::Expr>, sp: Span) -> Expr {
        if self.fx.in_const {
            self.err(Diagnostic::error("E2014", sp, "`return` is not allowed in a constant"));
            return error_expr(sp);
        }
        self.check_critical_exit("return", sp, false);
        let ret = self.fx.ret.clone();
        let val = match v {
            Some(v) => {
                let mut e = self.expr(v, Some(&ret));
                if ret == Type::Void {
                    if !matches!(e.ty, Type::Void | Type::Never | Type::Error) {
                        self.err(Diagnostic::error(
                            "E2001",
                            e.span,
                            "this function returns `()`, but a value is returned here",
                        ));
                    }
                } else {
                    self.coerce(&mut e, &ret, Site::Return);
                }
                Some(Box::new(e))
            }
            None => {
                if ret != Type::Void && !ret.is_error() {
                    let msg = format!("`return` without a value in a function returning `{}`", self.ts(&ret));
                    self.err(Diagnostic::error("E2001", sp, msg));
                }
                None
            }
        };
        mk(ExprKind::Return(val), Type::Never, sp)
    }

    fn static_ref(&mut self, id: usize, sp: Span) -> Expr {
        if self.fx.in_const {
            let name = self.p.statics[id].name.clone();
            self.err(Diagnostic::error(
                "E2014",
                sp,
                format!("static `{}` is mutable state and cannot be used in a constant expression", name),
            ));
            return error_expr(sp);
        }
        let ty = self.p.statics[id].ty.clone();
        mk(ExprKind::Static(id), ty, sp)
    }

    /// E4202: control flow may not leave a `critical` block (interrupts would
    /// stay disabled). `loop_exit` is true for `break`/`continue`.
    pub(crate) fn check_critical_exit(&mut self, what: &str, sp: Span, loop_exit: bool) {
        let Some(&depth) = self.fx.critical.last() else { return };
        if loop_exit && self.fx.loops.len() > depth {
            return; // the loop is inside the critical block
        }
        self.err(
            Diagnostic::error(
                "E4202",
                sp,
                format!("`{}` would leave a `critical` block with interrupts disabled", what),
            )
            .help("compute a value inside `critical { .. }` and act on it after the block"),
        );
    }

    pub(crate) fn num_unit_of(&self, e: &Expr) -> Unit {
        num_unit(&e.ty).unwrap_or_default()
    }
}

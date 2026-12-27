//! Calls, builtins, built-in methods, formatting, and the Law of Exclusivity.

use super::expr::{error_expr, mk};
use super::generics::{GArg, Given};
use super::traits::{Found, ImplFn};
use super::{ide, join_kind, suggest, Checker, Site, TypeName};
use crate::ast::{self, BinOp, UnOp};
use crate::diag::{Diagnostic, Span};
use crate::hir::*;
use crate::order;
use crate::symbols;
use crate::testing;
use crate::units::Unit;

impl<'a> Checker<'a> {
    fn reject_mut_markers(&mut self, args: &[ast::CallArg], what: &str) {
        for a in args {
            if a.mutable {
                self.err(
                    Diagnostic::error("E3003", a.span, format!("`mut` cannot be passed to {}", what))
                        .note("`mut` at a call site is only valid for parameters declared `mut`"),
                );
            }
        }
    }

    fn arity(&mut self, name: &str, args: &[ast::CallArg], n: usize, sp: Span) -> bool {
        if args.len() != n {
            self.err(Diagnostic::error(
                "E1007",
                sp,
                format!(
                    "`{}` takes {} argument{} but {} {} supplied",
                    name,
                    n,
                    if n == 1 { "" } else { "s" },
                    args.len(),
                    if args.len() == 1 { "was" } else { "were" }
                ),
            ));
            for a in args {
                self.expr(&a.expr, None);
            }
            return false;
        }
        true
    }

    /// Human readable rendering of a place expression (`pid.integral`, `buf[2]`).
    pub(crate) fn place_str(&self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Local(id) => self.fx.locals[*id].name.clone(),
            ExprKind::Static(id) => self.p.statics[*id].name.clone(),
            ExprKind::Field(b, i) => {
                let fname = match &b.ty {
                    Type::Struct(s) => self.p.structs[*s].fields[*i].0.clone(),
                    _ => "?".into(),
                };
                format!("{}.{}", self.place_str(b), fname)
            }
            ExprKind::Index(b, i) => match i.kind {
                ExprKind::Int(v) => format!("{}[{}]", self.place_str(b), v),
                _ => format!("{}[..]", self.place_str(b)),
            },
            _ => "<expr>".into(),
        }
    }

    /// Law of Exclusivity: a place passed `mut` must not overlap any place
    /// accessed by another argument of the same call.
    pub(crate) fn check_exclusive(&mut self, args: &[(bool, &Expr)]) {
        for (i, (m, e)) in args.iter().enumerate() {
            if !*m {
                continue;
            }
            let Some(pi) = place_of(e) else { continue };
            let locals = &self.fx.locals;
            let clash = args.iter().enumerate().find(|(j, a)| i != *j && order::indices_depend_on(e, a.1, locals));
            if clash.is_some() || order::indices(e).into_iter().any(order::has_effects) {
                let mut d = Diagnostic::error("E3007", e.span, "the index of a place passed `mut` is not settled")
                    .label("this must be the same place for the whole call")
                    .help("put the index into a variable first: `let i = ..;`");
                if let Some((_, a)) = clash {
                    d = d.secondary(a.1.span, "this may change the index");
                }
                self.err(d);
            }
            'others: for (j, (mj, ej)) in args.iter().enumerate() {
                if i == j || (*mj && j < i) {
                    continue;
                }
                let mut acc = Vec::new();
                places_accessed(ej, &mut acc);
                for (pj, spj) in acc {
                    if pi.overlaps(&pj) {
                        let name = self.place_str(e);
                        let d = Diagnostic::error(
                            "E3001",
                            e.span,
                            format!("overlapping access to `{}` violates the Law of Exclusivity", name),
                        )
                        .label(format!("`{}` is passed as `mut` here", name))
                        .secondary(
                            spj,
                            if *mj { "and also passed as `mut` here" } else { "while it is also accessed here" },
                        )
                        .note("a `mut` argument must be the only access to its memory for the duration of the call")
                        .help("copy the value into a separate `let` binding first, or pass disjoint fields");
                        self.err(d);
                        break 'others;
                    }
                }
            }
        }
    }

    pub(crate) fn call(
        &mut self,
        callee: &ast::Expr,
        args: &[ast::CallArg],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let (path, targs) = match &callee.kind {
            ast::ExprKind::Path(p) => (p, &[][..]),
            ast::ExprKind::GenericPath(p, a) => (p, &a[..]),
            _ => {
                self.err(Diagnostic::error("E2011", callee.span, "only named functions can be called"));
                return error_expr(sp);
            }
        };
        let given = |seg: usize| targs.iter().find(|a| a.seg == seg);
        let last_seg = path.len() - 1;
        if path.len() == 2 && path[0].name == "RingBuf" && path[1].name == "new" {
            self.no_generic_args("RingBuf::new", targs.first());
            self.reject_mut_markers(args, "`RingBuf::new`");
            if !self.arity("RingBuf::new", args, 0, sp) {
                return error_expr(sp);
            }
            return match expected {
                Some(t @ Type::RingBuf(..)) => mk(ExprKind::RingNew, t.clone(), sp),
                _ => {
                    self.err(
                        Diagnostic::error(
                            "E2008",
                            sp,
                            "cannot infer the element type and capacity of `RingBuf::new()`",
                        )
                        .help("annotate the binding, e.g. `let mut buf: RingBuf<f32[m], 16> = RingBuf::new();`"),
                    );
                    error_expr(sp)
                }
            };
        }
        let shown = path.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join("::");
        // `T::f()`: a function that a type parameter has from its bounds
        let on = match self.param(&path[0].name) {
            Some(GArg::Type(t)) if path.len() == 2 => Some(t.clone()),
            _ => None,
        };
        let (last, prefix) = path.split_last().unwrap();
        if ide::is_cursor(last) {
            match prefix {
                [] => self.complete_value(last.span),
                _ => self.complete_path(prefix, false),
            }
        }
        if let Some(t) = &on {
            self.no_generic_args(&path[0].name, given(0));
            self.note_param(&path[0].name, path[0].span);
            let last = &path[1];
            match self.param_method(t, last) {
                Found::Fn(gf) => {
                    let given = Given { on, own: given(1), ..Given::default() };
                    return self.call_generic(gf, &shown, given, None, args, sp, expected);
                }
                Found::Nothing if self.type_name_of(t).is_some() || t.is_error() => {} // `Self`
                found => {
                    if let Found::Nothing = found {
                        let msg = format!("type `{}` has no function `{}`", path[0].name, last.name);
                        let d = self.trait_hint(t, &last.name, Diagnostic::error("E1001", last.span, msg));
                        self.err(d);
                    }
                    args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
                    return error_expr(sp);
                }
            }
        }
        // `Type::f()` / `module::Type::f()`: fsm constructor, associated
        // function, or a method called with an explicit receiver argument
        if path.len() == 2 && self.module_alias(&path[0].name).is_none() || path.len() == 3 {
            let prefix = &path[..path.len() - 1];
            let last = &path[path.len() - 1];
            if let Some((tn, used)) = self.type_prefix(prefix) {
                if used == prefix.len() {
                    if let Some(gf) = self.generic_method_in(tn, last) {
                        self.no_generic_args(&path[0].name, targs.iter().find(|a| a.seg + 1 < used));
                        let of_type = if on.is_some() { None } else { given(used - 1) };
                        let given = Given { on, of_type, own: given(last_seg) };
                        return self.call_generic(gf, &shown, given, None, args, sp, expected);
                    }
                    if let (TypeName::Fsm(i), "new") = (tn, last.name.as_str()) {
                        self.no_generic_args(&shown, targs.first());
                        self.reject_mut_markers(args, "an fsm constructor");
                        if !self.arity(&shown, args, 0, sp) {
                            return error_expr(sp);
                        }
                        return mk(ExprKind::FsmNew(i), Type::Fsm(i), sp);
                    }
                    if let Some(fid) = self.method_in(tn, last) {
                        self.no_generic_args(&shown, targs.first());
                        return self.call_checked(fid, &shown, None, args, None, sp);
                    }
                    let given = Given { on, of_type: given(used - 1), own: given(last_seg) };
                    match self.trait_method(&self.own_type(tn), last) {
                        Found::Fn(gf) => {
                            return self.call_trait_fn(gf, tn, &shown, given, args, sp, expected);
                        }
                        Found::Wrong => {
                            args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
                            return error_expr(sp);
                        }
                        Found::Nothing => {}
                    }
                    self.no_generic_args(&shown, targs.first());
                    let kind = if matches!(tn, TypeName::Trait(_)) { "trait" } else { "type" };
                    let tname = prefix.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join("::");
                    let mut d = Diagnostic::error(
                        "E1001",
                        last.span,
                        format!("{} `{}` has no associated function `{}`", kind, tname, last.name),
                    );
                    d = self.trait_hint(&self.own_type(tn), &last.name, d);
                    if let Some(sg) = suggest(&last.name, self.method_names(tn).iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}::{}`?", tname, sg));
                    }
                    self.err(d);
                    for a in args {
                        self.expr(&a.expr, None);
                    }
                    return error_expr(sp);
                }
            }
            if path.len() == 3 || self.type_names.contains_key(&(self.cur, path[0].name.clone())) {
                self.err(Diagnostic::error("E1001", callee.span, format!("cannot find function `{}`", shown)));
                return error_expr(sp);
            }
        }
        // `module::function()`
        let (fn_mod, fn_ident) = match path.as_slice() {
            [f] => (self.cur, f),
            [m, f] => match self.resolve_alias(m) {
                Some(mi) => (mi, f),
                None => return error_expr(sp),
            },
            _ => {
                self.err(Diagnostic::error("E1001", callee.span, format!("cannot find function `{}`", shown)));
                return error_expr(sp);
            }
        };
        let name = shown.as_str();
        if let Some(gf) = self.g.fn_names.get(&(fn_mod, fn_ident.name.clone())).copied() {
            self.fn_in(fn_mod, fn_ident); // for its visibility
            self.no_generic_args(&path[0].name, targs.iter().find(|a| a.seg < last_seg));
            if gf != usize::MAX {
                let given = Given { own: given(last_seg), ..Given::default() };
                return self.call_generic(gf, name, given, None, args, sp, expected);
            }
            return error_expr(sp);
        }
        let declared = self.fn_names.contains_key(&(fn_mod, fn_ident.name.clone()));
        if declared || path.len() == 1 && super::RESERVED_VALUES.contains(&name) {
            self.no_generic_args(name, targs.first());
        }
        match if path.len() == 1 { name } else { "" } {
            "Some" | "Ok" | "Err" => return self.ctor(name, args, sp, expected),
            "print" | "println" => return self.print(name == "println", args, sp),
            "trace" => return self.trace(args, sp),
            "assert" => return self.assert(args, sp),
            _ => {}
        }
        if let (Some(b), 1) = (Builtin::from_name(name), path.len()) {
            return self.builtin(b, name, args, sp);
        }
        let Some(fid) = self.fn_in(fn_mod, fn_ident) else {
            let mut d = Diagnostic::error("E1001", callee.span, format!("cannot find function `{}`", name));
            let cands: Vec<String> = self
                .fn_names
                .keys()
                .filter(|(m, _)| *m == fn_mod)
                .map(|(_, n)| n.clone())
                .chain(super::RESERVED_VALUES.iter().map(|s| s.to_string()))
                .collect();
            if let Some(s) = suggest(&fn_ident.name, cands.iter().map(String::as_str)) {
                d = d.help(format!("did you mean `{}`?", s));
            }
            self.err(d);
            for a in args {
                self.expr(&a.expr, None);
            }
            return error_expr(sp);
        };
        if fid == usize::MAX {
            return error_expr(sp);
        }
        self.call_checked(fid, name, None, args, None, sp)
    }

    /// Call function `gf` of a trait as `Type::f(..)`.
    #[allow(clippy::too_many_arguments)]
    fn call_trait_fn(
        &mut self,
        gf: usize,
        tn: TypeName,
        name: &str,
        mut given: Given,
        args: &[ast::CallArg],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        if let (TypeName::Generic(g), None) = (tn, &given.on) {
            // the arguments of the type are written, or follow from the values
            if let Some(ImplFn::Generic(own)) = self.impl_fn(gf, tn) {
                return self.call_generic(own, name, given, None, args, sp, expected);
            }
            given.on = match given.of_type.take() {
                Some(a) => Some(self.generic_type(g, &a.args, a.span)),
                None => {
                    let msg = format!("cannot infer the arguments of the type in `{}`", name);
                    self.err(Diagnostic::error("E2008", sp, msg).help("write them: `Type::<..>::f(..)`"));
                    Some(Type::Error)
                }
            };
        } else {
            self.no_generic_args(name, given.of_type.take());
            given.on.get_or_insert(tn.to_type());
        }
        if given.on == Some(Type::Error) {
            args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
            return error_expr(sp);
        }
        self.call_generic(gf, name, given, None, args, sp, expected)
    }

    /// Report a wrong number of arguments.
    pub(crate) fn arg_count(&mut self, method: bool, name: &str, have: usize, want: usize, at: Span, sp: Span) -> bool {
        if have != want {
            let msg = format!(
                "{} `{}` takes {} argument{} but {} {} supplied",
                if method { "method" } else { "function" },
                name,
                want,
                if want == 1 { "" } else { "s" },
                have,
                if have == 1 { "was" } else { "were" }
            );
            self.err(Diagnostic::error("E1007", sp, msg).secondary(at, "defined here"));
        }
        have == want
    }

    /// Check a call of user function `fid`. For method-call syntax the
    /// already-checked receiver is passed as `recv` (it fills `self`). `early`
    /// holds the arguments if they are checked already.
    pub(crate) fn call_checked(
        &mut self,
        fid: usize,
        name: &str,
        recv: Option<Arg>,
        args: &[ast::CallArg],
        early: Option<Vec<Expr>>,
        sp: Span,
    ) -> Expr {
        if self.p.fns[fid].attrs.test && !self.fx.test {
            let at = self.p.fns[fid].name_span;
            self.err(
                Diagnostic::error("E4401", sp, format!("`{}` can only be called from a `@test` function", name))
                    .secondary(at, "declared `@test` here"),
            );
        }
        let all_params = self.p.fns[fid].params.clone();
        let skip = usize::from(recv.is_some());
        let params = &all_params[skip..];
        let ret = self.p.fns[fid].ret.clone();
        let fname_span = self.p.fns[fid].name_span;
        if !self.arg_count(recv.is_some(), name, args.len(), params.len(), fname_span, sp) {
            for a in args {
                self.expr(&a.expr, None);
            }
            return mk(ExprKind::Error, ret, sp);
        }
        let mut hargs: Vec<Arg> = recv.into_iter().collect();
        let mut early = early.into_iter().flatten();
        for (a, p) in args.iter().zip(params.iter()) {
            let mut e = early.next().unwrap_or_else(|| self.expr(&a.expr, Some(&p.ty)));
            if p.mutable {
                if !a.mutable {
                    self.err(
                        Diagnostic::error(
                            "E3003",
                            a.span,
                            format!(
                                "parameter `{}` of `{}` is declared `mut`; the call site must say `mut`",
                                p.name, name
                            ),
                        )
                        .secondary(p.span, "declared `mut` here")
                        .help("mutation must be visible at both ends: write `mut <place>`"),
                    );
                } else if place_of(&e).is_none() {
                    self.err(Diagnostic::error(
                        "E3003",
                        a.span,
                        "a `mut` argument must be a place (a variable, field or array element)",
                    ));
                } else {
                    self.require_mut_place_pub(&e);
                }
            } else if a.mutable {
                self.err(
                    Diagnostic::error(
                        "E3003",
                        a.span,
                        format!("parameter `{}` of `{}` is not declared `mut`", p.name, name),
                    )
                    .secondary(p.span, "parameter declared here")
                    .help("remove `mut` at the call site, or declare the parameter `mut`"),
                );
            }
            self.coerce(&mut e, &p.ty, Site::Arg);
            hargs.push(Arg { mutable: p.mutable && a.mutable, expr: e });
        }
        let refs: Vec<(bool, &Expr)> = hargs.iter().map(|a| (a.mutable, &a.expr)).collect();
        self.check_exclusive(&refs);
        mk(ExprKind::Call(fid, hargs), ret, sp)
    }

    pub(crate) fn require_mut_place_pub(&mut self, e: &Expr) -> bool {
        let Some(p) = place_of(e) else { return false };
        let Root::Local(root) = p.root else { return true }; // statics are `static mut`
        let l = &self.fx.locals[root];
        if l.mutable {
            return true;
        }
        let name = l.name.clone();
        let mut d = Diagnostic::error("E3002", e.span, format!("cannot pass immutable `{}` as `mut`", name))
            .secondary(l.span, format!("`{}` declared here without `mut`", name));
        d = match l.kind {
            LocalKind::Let => d.help(format!("declare it with `let mut {}`", name)),
            LocalKind::Param => d.help(format!("declare the parameter as `mut {}`", name)),
            _ => d,
        };
        self.err(d);
        false
    }

    fn ctor(&mut self, name: &str, args: &[ast::CallArg], sp: Span, expected: Option<&Type>) -> Expr {
        self.reject_mut_markers(args, &format!("`{}`", name));
        if !self.arity(name, args, 1, sp) {
            return error_expr(sp);
        }
        let arg = &args[0].expr;
        match name {
            "Some" => {
                let inner = match expected {
                    Some(Type::Option(t)) => Some((**t).clone()),
                    _ => None,
                };
                let mut e = self.expr(arg, inner.as_ref());
                if let Some(t) = &inner {
                    self.coerce(&mut e, t, Site::Arg);
                }
                let ty = Type::Option(Box::new(match &inner {
                    Some(t) => t.clone(),
                    None => e.ty.clone(),
                }));
                mk(ExprKind::Some(Box::new(e)), ty, sp)
            }
            _ => {
                let Some(Type::Result(t, er)) = expected else {
                    self.expr(arg, None);
                    self.err(
                        Diagnostic::error(
                            "E2008",
                            sp,
                            format!("cannot infer the full `Result` type of `{}(..)`", name),
                        )
                        .help("use it where the type is known, e.g. as a return value or with an annotated `let`"),
                    );
                    return error_expr(sp);
                };
                let (t, er) = ((**t).clone(), (**er).clone());
                let inner = if name == "Ok" { t.clone() } else { er.clone() };
                let mut e = self.expr(arg, Some(&inner));
                self.coerce(&mut e, &inner, Site::Arg);
                let ty = Type::Result(Box::new(t), Box::new(er));
                let kind = if name == "Ok" { ExprKind::Ok(Box::new(e)) } else { ExprKind::Err(Box::new(e)) };
                mk(kind, ty, sp)
            }
        }
    }

    fn print(&mut self, newline: bool, args: &[ast::CallArg], sp: Span) -> Expr {
        let fname = if newline { "println" } else { "print" };
        match self.format(fname, newline, args, sp) {
            Some((pieces, args)) => mk(ExprKind::Print { newline, failure: false, pieces, args }, Type::Void, sp),
            None => error_expr(sp),
        }
    }

    /// `assert(cond)` or `assert(cond, "format", ..)`, in a test. If it fails,
    /// it is reported, and the test goes on: nothing that follows can crash.
    fn assert(&mut self, args: &[ast::CallArg], sp: Span) -> Expr {
        if !self.fx.test {
            self.err(
                Diagnostic::error("E4401", sp, "`assert` can only be used in a `@test` function")
                    .note("in a program, an error is a value: return `Option` or `Result`"),
            );
            args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
            return error_expr(sp);
        }
        let Some((cond, message)) = args.split_first() else {
            self.arity("assert", args, 1, sp);
            return error_expr(sp);
        };
        self.reject_mut_markers(std::slice::from_ref(cond), "`assert`");
        // both sides of a comparison are shown, so each is computed once
        let mut stmts = Vec::new();
        let mut shown = Vec::new();
        self.fx.scopes.push(Default::default());
        let mut c = match &cond.expr.kind {
            ast::ExprKind::Binary(op, l, r) if op.is_comparison() => {
                let states = matches!(op, BinOp::Eq | BinOp::Ne);
                let (l, r) = (self.operand(l, states), self.operand(r, states));
                let mut c = self.binary_typed(*op, l, r, cond.expr.span);
                if let ExprKind::Binary(_, l, r) = &mut c.kind {
                    let effects = crate::order::has_effects(l) || crate::order::has_effects(r);
                    for (x, name) in [(l, "left"), (r, "right")] {
                        self.finish(x);
                        let plain = match x.kind {
                            ExprKind::EnumVariant(..) | ExprKind::FsmState(..) => true,
                            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) => true,
                            _ => matches!(x.ty, Type::Fsm(_)) && !effects,
                        };
                        if !plain {
                            let (ty, at) = (x.ty.clone(), x.span);
                            let id = self.declare(name, ty.clone(), false, LocalKind::Let, at);
                            stmts.push(Stmt::Let(id, std::mem::replace(x, mk(ExprKind::Local(id), ty, at))));
                        }
                        shown.push((**x).clone());
                    }
                }
                c
            }
            _ => self.expr(&cond.expr, Some(&Type::Bool)),
        };
        self.fx.scopes.pop();
        self.coerce(&mut c, &Type::Bool, Site::Cond);
        let mut pieces = vec![format!("{}{} {}\n", testing::FAILED, sp.lo, sp.hi)];
        if shown.iter().all(|x| self.printable(&x.ty)) && !shown.is_empty() {
            pieces[0] += &format!("{}left:  ", testing::DETAIL);
            pieces.push(format!("\n{}right: ", testing::DETAIL));
            pieces.push("\n".into());
        } else {
            shown.clear();
        }
        if !message.is_empty() {
            let Some((text, values)) = self.format("assert", true, message, sp) else { return error_expr(sp) };
            let mut text = text.into_iter().map(|t| t.replace('\n', &format!("\n{}", testing::DETAIL)));
            let last = pieces.last_mut().unwrap();
            *last += &format!("{}{}", testing::DETAIL, text.next().unwrap());
            pieces.extend(text);
            *pieces.last_mut().unwrap() += "\n";
            shown.extend(values);
        }
        if c.ty.is_error() {
            return error_expr(sp);
        }
        let report = mk(ExprKind::Print { newline: false, failure: true, pieces, args: shown }, Type::Void, sp);
        let body = Block { stmts: vec![Stmt::Expr(report)], tail: None, ty: Type::Void, span: sp };
        let not = mk(ExprKind::Unary(UnOp::Not, Box::new(c)), Type::Bool, sp);
        stmts.push(Stmt::Expr(mk(ExprKind::If(Box::new(not), Box::new(body), None), Type::Void, sp)));
        mk(ExprKind::Block(Box::new(Block { stmts, tail: None, ty: Type::Void, span: sp })), Type::Void, sp)
    }

    fn printable(&self, t: &Type) -> bool {
        matches!(t, Type::Num(..) | Type::Bool | Type::Str | Type::Enum(_) | Type::Fsm(_) | Type::Error)
    }

    /// The text and the values of a format string with its arguments.
    fn format(
        &mut self,
        fname: &str,
        newline: bool,
        args: &[ast::CallArg],
        sp: Span,
    ) -> Option<(Vec<String>, Vec<Expr>)> {
        self.reject_mut_markers(args, &format!("`{}`", fname));
        let Some(first) = args.first() else {
            self.err(Diagnostic::error("E2015", sp, format!("`{}` requires a format string", fname)));
            return None;
        };
        let fmt = match &first.expr.kind {
            ast::ExprKind::Str(s) => s.clone(),
            _ => {
                self.err(Diagnostic::error(
                    "E2015",
                    first.span,
                    format!("the first argument of `{}` must be a string literal", fname),
                ));
                return None;
            }
        };
        let mut pieces = vec![String::new()];
        let chars: Vec<char> = fmt.chars().collect();
        let mut i = 0;
        let mut bad = false;
        while i < chars.len() {
            let c = chars[i];
            let next = chars.get(i + 1).copied();
            match (c, next) {
                ('{', Some('{')) => {
                    pieces.last_mut().unwrap().push('{');
                    i += 2;
                }
                ('}', Some('}')) => {
                    pieces.last_mut().unwrap().push('}');
                    i += 2;
                }
                ('{', Some('}')) => {
                    pieces.push(String::new());
                    i += 2;
                }
                ('{', _) | ('}', _) => {
                    bad = true;
                    i += 1;
                }
                _ => {
                    pieces.last_mut().unwrap().push(c);
                    i += 1;
                }
            }
        }
        if bad {
            self.err(
                Diagnostic::error("E2015", first.span, "invalid format string: unmatched brace")
                    .help("use `{}` for a value, `{{` and `}}` for literal braces"),
            );
        }
        let n = pieces.len() - 1;
        if n != args.len() - 1 {
            self.err(Diagnostic::error(
                "E2015",
                sp,
                format!(
                    "format string has {} placeholder{} but {} argument{} supplied",
                    n,
                    if n == 1 { "" } else { "s" },
                    args.len() - 1,
                    if args.len() == 2 { " was" } else { "s were" }
                ),
            ));
        }
        let mut hargs = Vec::new();
        for a in &args[1..] {
            let mut e = self.expr(&a.expr, None);
            self.finish(&mut e);
            if !self.printable(&e.ty) {
                let msg = format!("values of type `{}` cannot be formatted", self.ts(&e.ty));
                self.err(
                    Diagnostic::error("E2011", e.span, msg)
                        .note("printable: numbers (with units), bool, str, enums, fsm states"),
                );
            }
            hargs.push(e);
        }
        // the C format string: `%` is doubled, and values take up to 4 bytes
        let mut len = usize::from(newline) + fmt.len() + fmt.matches('%').count();
        for e in &hargs {
            len += 2;
            match &e.ty {
                Type::Num(_, u) if !u.is_dimensionless() => len += 1 + u.to_string().len(),
                _ => {}
            }
            if let ExprKind::Str(s) = &e.kind {
                self.text_fits(s.len(), e.span);
            }
        }
        self.text_fits(len, first.span);
        Some((pieces, hargs))
    }

    /// C compilers need not accept longer string literals.
    fn text_fits(&mut self, len: usize, span: Span) {
        if len > 4095 {
            let msg = format!("this text is too long: {} bytes in C, where 4095 are allowed", len);
            self.err(Diagnostic::error("E2015", span, msg).help("split it into shorter ones"));
        }
    }

    fn trace(&mut self, args: &[ast::CallArg], sp: Span) -> Expr {
        self.reject_mut_markers(args, "`trace`");
        if !self.arity("trace", args, 2, sp) {
            return error_expr(sp);
        }
        let tag = match &args[0].expr.kind {
            ast::ExprKind::Str(s) => s.clone(),
            _ => {
                self.err(Diagnostic::error("E2015", args[0].span, "the tag of `trace` must be a string literal"));
                return error_expr(sp);
            }
        };
        self.text_fits(tag.len(), args[0].span);
        let mut v = self.expr(&args[1].expr, None);
        self.finish(&mut v);
        if !matches!(v.ty, Type::Num(..) | Type::Bool | Type::Enum(_) | Type::Fsm(_) | Type::Error) {
            let msg = format!("`trace` records scalars; found `{}`", self.ts(&v.ty));
            self.err(Diagnostic::error("E2011", v.span, msg));
        }
        mk(ExprKind::Trace(tag, Box::new(v)), Type::Void, sp)
    }

    fn builtin(&mut self, b: Builtin, name: &str, args: &[ast::CallArg], sp: Span) -> Expr {
        self.reject_mut_markers(args, &format!("builtin `{}`", name));
        let n = match b {
            Builtin::Abs | Builtin::Sqrt | Builtin::Sin | Builtin::Cos | Builtin::Tan => 1,
            Builtin::Min | Builtin::Max | Builtin::Atan2 => 2,
            Builtin::Clamp => 3,
        };
        if !self.arity(name, args, n, sp) {
            return error_expr(sp);
        }
        let mut xs: Vec<Expr> = args.iter().map(|a| self.expr(&a.expr, None)).collect();
        if xs.iter().any(|x| x.ty.is_error()) {
            return error_expr(sp);
        }
        for x in &xs {
            if !matches!(x.ty, Type::Num(..)) {
                let msg = format!("`{}` expects numeric arguments, found `{}`", name, self.ts(&x.ty));
                self.err(Diagnostic::error("E2011", x.span, msg));
                return error_expr(sp);
            }
        }
        // join numeric kinds across all arguments
        let mut k = NumKind::IntLit;
        let mut first = true;
        for x in &xs {
            let Type::Num(kx, _) = x.ty else { unreachable!() };
            if first {
                k = kx;
                first = false;
                continue;
            }
            match join_kind(k, kx) {
                Some(j) => k = j,
                None => {
                    let msg = format!("mismatched numeric types in arguments of `{}`", name);
                    let mut d = Diagnostic::error("E2001", sp, msg).help("use `as` to convert explicitly");
                    for y in &xs {
                        d = d.secondary(y.span, format!("`{}`", self.ts(&y.ty)));
                    }
                    self.err(d);
                    return error_expr(sp);
                }
            }
        }
        let float_only = matches!(b, Builtin::Sqrt | Builtin::Sin | Builtin::Cos | Builtin::Tan | Builtin::Atan2);
        if float_only {
            if k == NumKind::IntLit {
                k = NumKind::FloatLit;
            }
            if !k.is_float() {
                self.err(Diagnostic::error(
                    "E2011",
                    sp,
                    format!("`{}` requires a floating-point argument, found `{}`", name, k.name()),
                ));
                return error_expr(sp);
            }
        }
        for x in xs.iter_mut() {
            let u = self.num_unit_of(x);
            self.retype(x, &Type::Num(k, u));
        }
        let u0 = self.num_unit_of(&xs[0]);
        let ty = match b {
            Builtin::Abs => Type::Num(k, u0),
            Builtin::Min | Builtin::Max | Builtin::Clamp | Builtin::Atan2 => {
                for x in &xs[1..] {
                    let ux = self.num_unit_of(x);
                    if ux != u0 {
                        let msg = format!(
                            "unit mismatch in arguments of `{}`: `{}` vs `{}`",
                            name,
                            self.ts(&xs[0].ty),
                            self.ts(&x.ty)
                        );
                        let d = self
                            .unit_mismatch_diag("E2002", x.span, &x.ty, &xs[0].ty, msg)
                            .secondary(xs[0].span, format!("first argument has unit `{}`", u0));
                        self.err(d);
                    }
                }
                if b == Builtin::Atan2 {
                    Type::Num(k, Unit::named("rad").unwrap())
                } else {
                    Type::Num(k, u0)
                }
            }
            Builtin::Sqrt => match u0.sqrt() {
                Some(u) => Type::Num(k, u),
                None => {
                    let msg = format!("cannot take the square root of `{}`", self.ts(&xs[0].ty));
                    let d = Diagnostic::error("E2004", xs[0].span, msg).note(format!(
                        "`{}` has dimension {}; every exponent must be even",
                        u0,
                        u0.dimension_formula()
                    ));
                    self.err(d);
                    Type::Num(k, Unit::DIMENSIONLESS)
                }
            },
            Builtin::Sin | Builtin::Cos | Builtin::Tan => {
                if !u0.is_angle_rad() {
                    let rad = Unit::named("rad").unwrap();
                    let mut d = Diagnostic::error(
                        "E2003",
                        xs[0].span,
                        format!("`{}` expects an angle in `rad`, found `{}`", name, self.ts(&xs[0].ty)),
                    );
                    d = if u0.same_dims(&rad) {
                        d.help("convert explicitly with `.to[rad]()`")
                    } else if u0.is_dimensionless() {
                        d.help("attach the unit, e.g. `0.5[rad]`")
                    } else {
                        d.note(format!("`{}` is {}, not an angle", u0, u0.dimension_formula()))
                    };
                    self.err(d);
                }
                Type::Num(k, Unit::DIMENSIONLESS)
            }
        };
        mk(ExprKind::Builtin(b, xs), ty, sp)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn method(
        &mut self,
        recv: &ast::Expr,
        name: &ast::Ident,
        targs: Option<&ast::PathArgs>,
        unit: Option<&ast::UnitExpr>,
        args: &[ast::CallArg],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let mut r = self.expr(recv, None);
        if ide::is_cursor(name) {
            self.complete_member(&r.ty);
        }
        let mut found = self.param_method(&r.ty, name);
        if let (Found::Nothing, Some(tn)) = (&found, self.type_name_of(&r.ty)) {
            // user-defined methods (`impl` blocks) on structs, enums and fsms;
            // those of the type itself come before those of its traits
            if let Some(gf) = self.generic_method_in(tn, name) {
                found = Found::Fn(gf);
            } else if let Some(fid) = self.method_in(tn, name) {
                self.no_generic_args(&name.name, targs);
                self.no_unit(name, unit);
                let display = self.p.fns[fid].name.clone();
                if !self.method_info[&fid].has_self {
                    return self.not_a_method(&display, name, args, sp);
                }
                let self_mut = self.p.fns[fid].params[0].mutable;
                if self_mut {
                    self.mut_receiver(&r, &format!(".{}()", name.name));
                }
                let self_ty = self.p.fns[fid].params[0].ty.clone();
                self.coerce(&mut r, &self_ty, Site::Arg);
                return self.call_checked(fid, &display, Some(Arg { mutable: self_mut, expr: r }), args, None, sp);
            } else {
                found = self.trait_method(&r.ty, name);
            }
        }
        match found {
            Found::Fn(gf) => {
                self.no_unit(name, unit);
                let display = format!("{}::{}", self.ts(&r.ty), name.name);
                if !self.g.fns[gf].has_self {
                    return self.not_a_method(&display, name, args, sp);
                }
                let mutable = self.g.fns[gf].sig.params[0].mutable;
                if mutable {
                    self.mut_receiver(&r, &format!(".{}()", name.name));
                }
                let given = Given { on: Some(r.ty.clone()), own: targs, ..Given::default() };
                return self.call_generic(gf, &display, given, Some(Arg { mutable, expr: r }), args, sp, expected);
            }
            Found::Wrong => {
                args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
                return error_expr(sp);
            }
            Found::Nothing => {}
        }
        self.no_generic_args(&name.name, targs);
        self.reject_mut_markers(args, &format!("method `.{}()`", name.name));
        if name.name == "to" {
            let Some(ue) = unit else {
                self.err(Diagnostic::error("E1006", name.span, "`.to` requires a target unit: `.to[unit]()`"));
                return error_expr(sp);
            };
            if !self.arity(".to", args, 0, sp) {
                return error_expr(sp);
            }
            let Some(target) = self.eval_unit(ue) else { return error_expr(sp) };
            let (k, from) = match &r.ty {
                Type::Num(k, u) => (*k, *u),
                Type::Error => return error_expr(sp),
                other => {
                    let msg = format!("`.to[{}]()` requires a numeric value, found `{}`", target, self.ts(other));
                    self.err(Diagnostic::error("E2011", sp, msg));
                    return error_expr(sp);
                }
            };
            let Some(factor) = from.factor_to(&target) else {
                if from.same_dims(&target) {
                    let msg = format!("the conversion factor from `[{}]` to `[{}]` is out of range", from, target);
                    self.err(Diagnostic::error("E2007", sp, msg));
                    return error_expr(sp);
                }
                let msg = format!("cannot convert `{}` to `[{}]`", self.ts(&r.ty), target);
                let d = Diagnostic::error("E2005", sp, msg).note(format!(
                    "dimensions differ: `{}` is {} but `{}` is {}",
                    from,
                    from.dimension_formula(),
                    target,
                    target.dimension_formula()
                ));
                self.err(d);
                return error_expr(sp);
            };
            let mut k = k;
            if !k.is_float() && factor.as_integer().is_none() {
                if k == NumKind::IntLit {
                    k = NumKind::FloatLit;
                    self.retype(&mut r, &Type::Num(k, from));
                } else {
                    let msg = format!(
                        "integer conversion from `{}` to `[{}]` is not exact (factor {})",
                        self.ts(&r.ty),
                        target,
                        factor.to_f64()
                    );
                    self.err(
                        Diagnostic::error("E2005", sp, msg)
                            .help("cast to a float type first, e.g. `(x as f32).to[..]()`"),
                    );
                    return error_expr(sp);
                }
            }
            if !k.is_float() && !k.is_soft() && !self.int_factor_fits(factor, k, sp) {
                return error_expr(sp);
            }
            return mk(ExprKind::Convert(Box::new(r), factor), Type::Num(k, target), sp);
        }
        self.no_unit(name, unit);
        let rty = r.ty.clone();
        let m = name.name.as_str();
        let unknown = |c: &mut Self| {
            let msg = format!("no method named `{}` on type `{}`", m, c.ts(&rty));
            let d = c.trait_hint(&rty, m, Diagnostic::error("E1006", name.span, msg));
            c.err(d);
            for a in args {
                c.expr(&a.expr, None);
            }
            error_expr(sp)
        };
        let int_arg = |c: &mut Self, a: &ast::CallArg| -> Expr {
            let mut e = c.expr(&a.expr, None);
            c.finish(&mut e);
            match &e.ty {
                Type::Num(k, u) if k.is_int() && u.is_dimensionless() => {}
                Type::Error => {}
                other => {
                    let msg = format!("index must be a dimensionless integer, found `{}`", c.ts(other));
                    c.err(Diagnostic::error("E2001", e.span, msg));
                }
            }
            e
        };
        match (&rty, m) {
            (Type::Error, _) => {
                for a in args {
                    self.expr(&a.expr, None);
                }
                error_expr(sp)
            }
            (Type::Num(k, _), "value") => {
                if !self.arity(".value", args, 0, sp) {
                    return error_expr(sp);
                }
                mk(ExprKind::Method(Method::Value, Box::new(r), vec![]), Type::Num(*k, Unit::DIMENSIONLESS), sp)
            }
            (Type::Array(_, n), "len") | (Type::RingBuf(_, n), "capacity") => {
                if !self.arity(m, args, 0, sp) {
                    return error_expr(sp);
                }
                let kind = match symbols::length_param(*n) {
                    Some(_) => ExprKind::Length(*n),
                    None => ExprKind::Int(*n as i128),
                };
                let len = mk(kind, Type::num(NumKind::I32), sp);
                self.finish(&mut r);
                if !crate::order::has_effects(&r) {
                    return len;
                }
                // the length is a constant, but the receiver still has to run
                let ty = len.ty.clone();
                let b = Block { stmts: vec![Stmt::Expr(r)], tail: Some(Box::new(len)), ty: ty.clone(), span: sp };
                mk(ExprKind::Block(Box::new(b)), ty, sp)
            }
            (Type::Array(t, _), "get") | (Type::RingBuf(t, _), "get") => {
                if !self.arity(".get", args, 1, sp) {
                    return error_expr(sp);
                }
                let i = int_arg(self, &args[0]);
                let mth = if matches!(rty, Type::Array(..)) { Method::ArrGet } else { Method::RbGet };
                mk(ExprKind::Method(mth, Box::new(r), vec![i]), Type::Option(t.clone()), sp)
            }
            (Type::Array(t, _), "set") => {
                if !self.arity(".set", args, 2, sp) {
                    return error_expr(sp);
                }
                let i = int_arg(self, &args[0]);
                let t = (**t).clone();
                let mut v = self.expr(&args[1].expr, Some(&t));
                self.coerce(&mut v, &t, Site::Arg);
                self.mut_receiver(&r, ".set()");
                self.check_exclusive(&[(true, &r), (false, &i), (false, &v)]);
                mk(ExprKind::Method(Method::ArrSet, Box::new(r), vec![i, v]), Type::Bool, sp)
            }
            (Type::RingBuf(t, _), "push") => {
                if !self.arity(".push", args, 1, sp) {
                    return error_expr(sp);
                }
                let t = (**t).clone();
                let mut v = self.expr(&args[0].expr, Some(&t));
                self.coerce(&mut v, &t, Site::Arg);
                self.mut_receiver(&r, ".push()");
                self.check_exclusive(&[(true, &r), (false, &v)]);
                mk(ExprKind::Method(Method::RbPush, Box::new(r), vec![v]), Type::Void, sp)
            }
            (Type::RingBuf(..), "clear") => {
                if !self.arity(".clear", args, 0, sp) {
                    return error_expr(sp);
                }
                self.mut_receiver(&r, ".clear()");
                self.check_exclusive(&[(true, &r)]);
                mk(ExprKind::Method(Method::RbClear, Box::new(r), vec![]), Type::Void, sp)
            }
            (Type::RingBuf(..), "len" | "is_empty" | "is_full") => {
                if !self.arity(m, args, 0, sp) {
                    return error_expr(sp);
                }
                let (mth, ty) = match m {
                    "len" => (Method::RbLen, Type::num(NumKind::I32)),
                    "is_empty" => (Method::RbIsEmpty, Type::Bool),
                    _ => (Method::RbIsFull, Type::Bool),
                };
                mk(ExprKind::Method(mth, Box::new(r), vec![]), ty, sp)
            }
            (Type::RingBuf(t, _), "latest" | "average") => {
                if !self.arity(m, args, 0, sp) {
                    return error_expr(sp);
                }
                if m == "average" && !matches!(**t, Type::Num(k, _) if k.is_float()) {
                    let msg = format!("`.average()` requires a floating-point element type, found `{}`", self.ts(t));
                    self.err(Diagnostic::error("E2011", sp, msg));
                }
                let mth = if m == "latest" { Method::RbLatest } else { Method::RbAverage };
                mk(ExprKind::Method(mth, Box::new(r), vec![]), Type::Option(t.clone()), sp)
            }
            (Type::Option(_), "is_some" | "is_none") | (Type::Result(..), "is_ok" | "is_err") => {
                if !self.arity(m, args, 0, sp) {
                    return error_expr(sp);
                }
                let mth = match m {
                    "is_some" => Method::OptIsSome,
                    "is_none" => Method::OptIsNone,
                    "is_ok" => Method::ResIsOk,
                    _ => Method::ResIsErr,
                };
                self.finish(&mut r);
                mk(ExprKind::Method(mth, Box::new(r), vec![]), Type::Bool, sp)
            }
            (Type::Option(t), "unwrap_or") | (Type::Result(t, _), "unwrap_or") => {
                if !self.arity(".unwrap_or", args, 1, sp) {
                    return error_expr(sp);
                }
                let mut t = (**t).clone();
                let mut d = self.expr(&args[0].expr, Some(&t));
                if t.is_soft() {
                    // an untyped receiver takes the type of the default
                    t = match self.join_ty(&t, &d.ty) {
                        Some(j) if !j.is_error() => j,
                        _ => t.defaulted(),
                    };
                }
                self.coerce(&mut d, &t, Site::Arg);
                let settled = match &rty {
                    Type::Result(_, e) => Type::Result(Box::new(t.clone()), Box::new(e.defaulted())),
                    _ => Type::Option(Box::new(t.clone())),
                };
                self.retype(&mut r, &settled);
                let mth = if matches!(rty, Type::Option(_)) { Method::OptUnwrapOr } else { Method::ResUnwrapOr };
                mk(ExprKind::Method(mth, Box::new(r), vec![d]), t, sp)
            }
            (_, "unwrap") => {
                let msg = format!("no method named `unwrap` on type `{}`", self.ts(&rty));
                self.err(
                    Diagnostic::error("E1006", name.span, msg)
                        .note("Tachyon has no panicking operations")
                        .help("use `match`, `?` or `.unwrap_or(default)`"),
                );
                error_expr(sp)
            }
            _ => unknown(self),
        }
    }

    fn not_a_method(&mut self, shown: &str, name: &ast::Ident, args: &[ast::CallArg], sp: Span) -> Expr {
        let msg = format!("`{}` is an associated function, not a method", shown);
        self.err(
            Diagnostic::error("E1006", name.span, msg)
                .help(format!("it has no `self`: call it as `Type::{}(..)`", name.name)),
        );
        args.iter().for_each(|a| drop(self.expr(&a.expr, None)));
        error_expr(sp)
    }

    fn no_unit(&mut self, name: &ast::Ident, unit: Option<&ast::UnitExpr>) {
        if unit.is_some() {
            self.err(Diagnostic::error("E1006", name.span, format!("method `.{}` does not take a unit", name.name)));
        }
    }

    fn mut_receiver(&mut self, r: &Expr, what: &str) {
        if place_of(r).is_none() {
            self.err(Diagnostic::error(
                "E3006",
                r.span,
                format!("the receiver of `{}` must be a place (a variable, field or array element)", what),
            ));
            return;
        }
        let p = place_of(r).unwrap();
        let Root::Local(root) = p.root else { return }; // statics are `static mut`
        let l = &self.fx.locals[root];
        if !l.mutable {
            let name = l.name.clone();
            let mut d =
                Diagnostic::error("E3002", r.span, format!("cannot call mutating `{}` on immutable `{}`", what, name))
                    .secondary(l.span, format!("`{}` declared here without `mut`", name));
            d = match l.kind {
                LocalKind::Let => d.help(format!("declare it with `let mut {}`", name)),
                LocalKind::Param => d.help(format!("declare the parameter as `mut {}`", name)),
                _ => d,
            };
            self.err(d);
        }
    }
}

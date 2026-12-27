//! Records what names stand for, and what an unfinished name can become. None
//! of this changes what is accepted.

use super::generics::GArg;
use super::traits::ImplFn;
use super::{Checker, TypeName, RESERVED_TYPES, RESERVED_VALUES};
use crate::ast;
use crate::diag::Span;
use crate::hir::*;
use crate::index::{Candidate, Completion, Def, Index, Kind, Place, CURSOR};
use crate::units::Unit;

/// Whether this name is the unfinished one.
pub(crate) fn is_cursor(name: &ast::Ident) -> bool {
    name.name == CURSOR
}

fn candidate(name: impl Into<String>, kind: Kind, detail: impl Into<String>, def: Option<Span>) -> Candidate {
    Candidate { name: name.into(), kind, detail: detail.into(), args: None, def }
}

/// The arguments that a call has to write.
fn arguments(f: &FnDef) -> Option<Vec<String>> {
    let written = f.params.iter().filter(|p| p.name != "self");
    Some(written.map(|p| if p.mutable { format!("mut {}", p.name) } else { p.name.clone() }).collect())
}

impl<'a> Checker<'a> {
    /// The index, unless it is not wanted or this is an instance of a generic
    /// item: its definition has the same names.
    fn names(&mut self) -> Option<&mut Index> {
        if self.g.current.is_some() {
            return None;
        }
        self.ix.as_mut()
    }

    // ================================================================ names
    pub(crate) fn note(&mut self, at: Span, def: Span, ty: Option<&Type>) {
        if self.names().is_none() {
            return;
        }
        let ty = ty.filter(|t| !t.is_error()).map(|t| self.ts(t));
        if let Some(ix) = self.names() {
            ix.uses.insert(at, crate::index::Use { def, ty });
        }
    }

    pub(crate) fn note_type(&mut self, name: &ast::Ident, tn: TypeName) {
        let def = self.span_of(tn);
        self.note(name.span, def, None);
    }

    pub(crate) fn span_of(&self, tn: TypeName) -> Span {
        match tn {
            TypeName::Struct(i) => self.p.structs[i].span,
            TypeName::Enum(i) => self.p.enums[i].span,
            TypeName::Fsm(i) => self.p.fsms[i].span,
            TypeName::Generic(g) => self.g.structs[g].name_span(),
            TypeName::Trait(i) => self.g.traits[i].decl.name.span,
        }
    }

    pub(crate) fn note_alias(&mut self, alias: &ast::Ident) {
        let cur = self.cur;
        if let Some(def) = self.names().and_then(|ix| ix.alias(cur, &alias.name)) {
            self.note(alias.span, def, None);
        }
    }

    /// A field, variant or state of the type declared at `owner`.
    pub(crate) fn note_member(&mut self, name: &ast::Ident, owner: Span, ty: Option<&Type>) {
        if let Some(def) = self.names().and_then(|ix| ix.member_of(owner, &name.name)) {
            self.note(name.span, def, ty);
        }
    }

    /// A generic parameter, or `Self`.
    pub(crate) fn note_param(&mut self, name: &str, at: Span) {
        let own = match self.param(name) {
            Some(GArg::Type(t)) if name == "Self" => match self.type_name_of(t) {
                Some(tn) => Some(self.span_of(tn)),
                // any type that has the trait
                None => {
                    let around = |s: Span| s.lo <= at.lo && at.hi <= s.hi;
                    self.g.traits.iter().find(|t| around(t.decl.span)).map(|t| t.decl.name.span)
                }
            },
            _ => None,
        };
        if let Some(def) = own.or_else(|| self.names()?.param(name, at)) {
            self.note(at, def, None);
        }
    }

    pub(crate) fn note_unit(&mut self, name: &str, at: Span) {
        if let Some(ix) = self.names() {
            ix.units.insert(at, name.to_string());
        }
    }

    pub(crate) fn note_local(&mut self, name: &ast::Ident, id: usize) {
        if self.ix.is_some() {
            let l = &self.fx.locals[id];
            let (def, ty) = (l.span, l.ty.clone());
            self.note(name.span, def, Some(&ty));
        }
    }

    /// A parameter or variable; `inferred` if its type is not written.
    pub(crate) fn note_variable(
        &mut self,
        name: &ast::Ident,
        ty: &Type,
        mutable: bool,
        kind: LocalKind,
        inferred: bool,
    ) {
        if self.names().is_none() || is_cursor(name) {
            return;
        }
        let shown = (!ty.is_error()).then(|| self.ts(ty));
        let kind = if kind == LocalKind::Param { Kind::Param } else { Kind::Local };
        let Some(ix) = self.names() else { return };
        if let (true, Some(t)) = (inferred, &shown) {
            ix.inferred.push((name.span, t.clone()));
        }
        let (head, full, owner) = (name.span, name.span, None);
        ix.define(name.span, Def { kind, name: name.name.clone(), head, full, mutable, test: false, ty: shown, owner });
    }

    /// The function of the trait that `gf` is, as `t` has it.
    pub(crate) fn note_trait_fn(&mut self, name: &ast::Ident, gf: usize, t: &Type) {
        if self.names().is_none() {
            return;
        }
        let own = match self.type_name_of(t).and_then(|tn| self.impl_fn(gf, tn)) {
            Some(ImplFn::Plain(fid)) => self.p.fns[fid].name_span,
            Some(ImplFn::Generic(g)) => self.g.fns[g].sig.name_span,
            _ => self.g.fns[gf].sig.name_span,
        };
        self.note(name.span, own, None);
    }

    pub(crate) fn note_implements(&mut self, own: Span, of: Span) {
        if let Some(ix) = self.names() {
            ix.implements.insert(own, of);
        }
    }

    /// The parameters of the generic struct `g` hold in an `impl` block of it.
    pub(crate) fn note_impl_params(&mut self, g: usize, imp: &ast::ImplDecl) {
        let names: Vec<(String, Span)> =
            self.g.structs[g].params.iter().map(|p| (p.name.name.clone(), p.name.span)).collect();
        let Some(ix) = self.names() else { return };
        ix.extend_params(imp.span, names.into_iter());
        for a in &imp.args {
            let (name, at) = match a {
                ast::GenericArg::Type(ast::TypeExpr { kind: ast::TypeExprKind::Named { name, .. }, .. }) => {
                    (name.name.clone(), name.span)
                }
                ast::GenericArg::Unit(ast::UnitExpr { kind: ast::UnitExprKind::Name(n), span }) => (n.clone(), *span),
                _ => continue,
            };
            if let Some(def) = self.names().and_then(|ix| ix.param(&name, at)) {
                self.note(at, def, None);
            }
        }
    }

    /// The types of all expressions in a function that has been checked.
    pub(crate) fn note_types(&mut self, body: &Block) {
        if self.names().is_none() {
            return;
        }
        fn all<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
            out.push(e);
            visit_children(e, &mut |c| all(c, out));
        }
        let mut found = Vec::new();
        visit_block(body, &mut |e| all(e, &mut found));
        let mut names: std::collections::HashMap<&Type, String> = Default::default();
        let mut out = Vec::new();
        for e in found.into_iter().filter(|e| !matches!(e.ty, Type::Error | Type::Never | Type::Void)) {
            let shown = names.entry(&e.ty).or_insert_with(|| self.ts(&e.ty));
            out.push((e.span, shown.clone()));
        }
        if let Some(ix) = self.names() {
            ix.types.extend(out);
        }
    }

    // ================================================================ unfinished names
    fn complete(&mut self, place: Place, items: Vec<Candidate>) {
        if let Some(ix) = self.names() {
            // an expression may be checked again with a better idea of its type
            ix.completion.get_or_insert(Completion { place, items });
        }
    }

    fn signature(&self, f: &FnDef) -> String {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| {
                let m = if p.mutable { "mut " } else { "" };
                match p.name.as_str() {
                    "self" => format!("{}self", m),
                    n => format!("{}{}: {}", m, n, self.ts(&p.ty)),
                }
            })
            .collect();
        let ret = if f.ret == Type::Void { String::new() } else { format!(" -> {}", self.ts(&f.ret)) };
        format!("fn({}){}", params.join(", "), ret)
    }

    /// Whether something in module `m` can be named here.
    fn seen(&self, m: usize, public: bool) -> bool {
        m == self.cur || public
    }

    fn values_of(&self, m: usize, out: &mut Vec<Candidate>) {
        let here = |k: &(usize, String)| k.0 == m && self.seen(m, self.pub_values.contains(k));
        for (k, &i) in self.const_names.iter().filter(|(k, _)| here(k)) {
            let c = &self.p.consts[i];
            out.push(candidate(&k.1, Kind::Const, self.ts(&c.ty), Some(c.span)));
        }
        for (k, &i) in self.static_names.iter().filter(|(k, _)| here(k)) {
            let s = &self.p.statics[i];
            out.push(candidate(&k.1, Kind::Static, self.ts(&s.ty), Some(s.span)));
        }
        for (k, &i) in self.fn_names.iter().filter(|(k, _)| here(k)) {
            let f = match (self.p.fns.get(i), self.g.fn_names.get(k)) {
                (Some(f), _) => f,
                (_, Some(&g)) if g != usize::MAX => &self.g.fns[g].sig,
                _ => continue,
            };
            if m == 0 && k.1 == "main" || f.attrs.isr_priority.is_some() {
                continue; // these are never called
            }
            let kind = if f.is_extern { Kind::Extern } else { Kind::Function };
            let args = arguments(f);
            out.push(Candidate { args, ..candidate(&k.1, kind, self.signature(f), Some(f.name_span)) });
        }
    }

    fn types_of(&self, m: usize, traits: bool, out: &mut Vec<Candidate>) {
        for (k, &tn) in self.type_names.iter() {
            if k.0 != m || !self.seen(m, self.pub_types.contains(k)) || matches!(tn, TypeName::Trait(_)) != traits {
                continue;
            }
            let (kind, what) = match tn {
                TypeName::Struct(_) | TypeName::Generic(_) => (Kind::Struct, "struct"),
                TypeName::Enum(_) => (Kind::Enum, "enum"),
                TypeName::Fsm(_) => (Kind::Fsm, "fsm"),
                TypeName::Trait(_) => (Kind::Trait, "trait"),
            };
            out.push(candidate(&k.1, kind, what, Some(self.span_of(tn))));
        }
    }

    fn modules_here(&mut self, out: &mut Vec<Candidate>) {
        let cur = self.cur;
        let names: Vec<(String, usize)> = self.modules[cur].aliases.iter().map(|(n, m)| (n.clone(), *m)).collect();
        for (n, m) in names {
            let def = self.names().and_then(|ix| ix.alias(cur, &n));
            out.push(candidate(n, Kind::Module, self.modules[m].name.clone(), def));
        }
    }

    /// Generic parameters of one sort.
    fn params_here(&mut self, kind: Kind, at: Span, out: &mut Vec<Candidate>) {
        let names: Vec<String> = self
            .g
            .env
            .iter()
            .filter(|(_, a)| match a {
                GArg::Type(_) => kind == Kind::TypeParam,
                GArg::Unit(_) => kind == Kind::UnitParam,
                GArg::Len(_) => kind == Kind::SizeParam,
            })
            .map(|(n, _)| n.clone())
            .collect();
        for n in names {
            let def = self.names().and_then(|ix| ix.param(&n, at));
            let what = if n == "Self" { "the type of this block" } else { "generic parameter" };
            out.push(candidate(n, kind, what, def));
        }
    }

    pub(crate) fn complete_value(&mut self, at: Span) {
        if self.names().is_none() {
            return;
        }
        let mut out: Vec<Candidate> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for (name, &id) in self.fx.scopes.iter().rev().flatten() {
            if seen.insert(name.clone()) {
                let l = &self.fx.locals[id];
                let kind = if l.kind == LocalKind::Param { Kind::Param } else { Kind::Local };
                out.push(candidate(name, kind, self.ts(&l.ty), Some(l.span)));
            }
        }
        let cur = self.cur;
        self.values_of(cur, &mut out);
        self.types_of(cur, false, &mut out);
        self.types_of(cur, true, &mut out);
        self.modules_here(&mut out);
        self.params_here(Kind::SizeParam, at, &mut out);
        self.params_here(Kind::TypeParam, at, &mut out);
        out.extend(RESERVED_VALUES.iter().map(|n| candidate(*n, Kind::Function, "", None)));
        self.complete(Place::Value, out);
    }

    pub(crate) fn complete_type(&mut self, module: Option<usize>, at: Span) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        self.types_of(module.unwrap_or(self.cur), false, &mut out);
        if module.is_none() {
            self.modules_here(&mut out);
            self.params_here(Kind::TypeParam, at, &mut out);
            let builtin = RESERVED_TYPES.iter().filter(|n| **n != "Self");
            out.extend(builtin.map(|n| candidate(*n, Kind::BuiltinType, "", None)));
        }
        self.complete(Place::Type, out);
    }

    pub(crate) fn complete_bound(&mut self, module: Option<usize>, bound: bool) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        self.types_of(module.unwrap_or(self.cur), true, &mut out);
        if module.is_none() {
            self.modules_here(&mut out);
            if bound {
                out.extend(NumClass::ALL.iter().map(|n| candidate(*n, Kind::BuiltinType, "", None)));
            } else {
                // `impl` of a type
                self.types_of(self.cur, false, &mut out);
            }
        }
        self.complete(Place::Bound, out);
    }

    /// The number of values in an array.
    pub(crate) fn complete_size(&mut self, at: Span) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        self.values_of(self.cur, &mut out);
        out.retain(|c| c.kind == Kind::Const);
        self.params_here(Kind::SizeParam, at, &mut out);
        self.modules_here(&mut out);
        self.complete(Place::Type, out);
    }

    /// What a `where` clause can speak of.
    pub(crate) fn complete_parameter(&mut self, f: &FnDef) {
        if self.names().is_some() {
            let shown = f.locals.iter().map(|l| candidate(&l.name, Kind::Param, self.ts(&l.ty), Some(l.span)));
            let out = shown.collect();
            self.complete(Place::Member, out);
        }
    }

    pub(crate) fn complete_unit(&mut self, at: Span) {
        if self.names().is_none() {
            return;
        }
        let mut out: Vec<Candidate> = Unit::known_symbols()
            .map(|s| candidate(s, Kind::Unit, Unit::named(s).unwrap().dimension_formula(), None))
            .collect();
        self.params_here(Kind::UnitParam, at, &mut out);
        self.complete(Place::Unit, out);
    }

    /// Functions of a type, its own and those of its traits; with or without
    /// `self`, or all.
    fn functions_of(&self, t: &Type, tn: Option<TypeName>, method: bool, out: &mut Vec<Candidate>) {
        let mut names = std::collections::HashSet::new();
        let mut add = |n: &str, f: &FnDef, has_self: bool| {
            if (has_self || !method) && names.insert(n.to_string()) {
                let args = arguments(f).map(|mut a| {
                    // `Type::f(x)` passes what is before the dot in `x.f()`
                    if has_self && !method {
                        a.insert(0, if f.params[0].mutable { "mut self" } else { "self" }.to_string());
                    }
                    a
                });
                let own = candidate(n, Kind::Method, self.signature(f), Some(f.name_span));
                out.push(Candidate { args, ..own });
            }
        };
        if let Some(tn) = tn {
            for ((_, n), fid) in self.methods.iter().filter(|((t, _), _)| *t == tn) {
                let info = &self.method_info[fid];
                if self.seen(info.module, info.public) {
                    add(n, &self.p.fns[*fid], info.has_self);
                }
            }
            for ((_, n), gf) in self.g.methods.iter().filter(|((t, _), _)| *t == tn) {
                let f = &self.g.fns[*gf];
                let public = match tn {
                    TypeName::Trait(tr) => self.g.traits[tr].public,
                    _ => f.public,
                };
                if self.seen(f.module, public) {
                    add(n, &f.sig, f.has_self);
                }
            }
        }
        for tr in self.traits_of(t) {
            if !self.seen(self.g.traits[tr].module, self.g.traits[tr].public) {
                continue;
            }
            for ((_, n), gf) in self.g.methods.iter().filter(|((t, _), _)| *t == TypeName::Trait(tr)) {
                add(n, &self.g.fns[*gf].sig, self.g.fns[*gf].has_self);
            }
        }
    }

    /// After `x.`: fields and methods of the type of `x`.
    pub(crate) fn complete_member(&mut self, t: &Type) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        if let Type::Struct(i) = t {
            let s = &self.p.structs[*i];
            let (owner, fields) = (s.span, s.fields.clone());
            for (n, ft) in fields {
                let def = self.names().and_then(|ix| ix.member_of(owner, &n));
                out.push(candidate(n, Kind::Field, self.ts(&ft), def));
            }
        }
        self.functions_of(t, self.type_name_of(t), true, &mut out);
        let e = |t: &Type| self.ts(t);
        let some = |t: &Type| format!("Option<{}>", self.ts(t));
        let builtin: Vec<(&str, String)> = match t {
            Type::Num(k, _) => vec![("value", format!("fn() -> {}", k.name())), ("to", "to[unit]()".to_string())],
            Type::Array(t, _) => vec![
                ("len", "fn() -> i32".into()),
                ("get", format!("fn(i: i32) -> {}", some(t))),
                ("set", format!("fn(i: i32, v: {}) -> bool", e(t))),
            ],
            Type::RingBuf(t, _) => vec![
                ("push", format!("fn(v: {})", e(t))),
                ("len", "fn() -> i32".into()),
                ("capacity", "fn() -> i32".into()),
                ("is_empty", "fn() -> bool".into()),
                ("is_full", "fn() -> bool".into()),
                ("get", format!("fn(i: i32) -> {}", some(t))),
                ("latest", format!("fn() -> {}", some(t))),
                ("average", format!("fn() -> {}", some(t))),
                ("clear", "fn()".into()),
            ],
            Type::Option(t) => vec![
                ("is_some", "fn() -> bool".into()),
                ("is_none", "fn() -> bool".into()),
                ("unwrap_or", format!("fn(default: {0}) -> {0}", e(t))),
            ],
            Type::Result(t, _) => vec![
                ("is_ok", "fn() -> bool".into()),
                ("is_err", "fn() -> bool".into()),
                ("unwrap_or", format!("fn(default: {0}) -> {0}", e(t))),
            ],
            _ => vec![],
        };
        out.extend(builtin.into_iter().map(|(n, d)| candidate(n, Kind::Method, d, None)));
        self.complete(Place::Member, out);
    }

    /// The variants of an enum or states of an fsm.
    fn cases(&mut self, t: &Type, prefix: &str) -> Vec<Candidate> {
        let (owner, names, kind) = match t {
            Type::Enum(i) => (self.p.enums[*i].span, self.p.enums[*i].variants.clone(), Kind::Variant),
            Type::Fsm(i) => (self.p.fsms[*i].span, self.p.fsms[*i].states.clone(), Kind::State),
            _ => return Vec::new(),
        };
        let detail = self.ts(t);
        let mut out = Vec::new();
        for n in names {
            let def = self.names().and_then(|ix| ix.member_of(owner, &n));
            out.push(candidate(format!("{}{}", prefix, n), kind, detail.clone(), def));
        }
        out
    }

    /// After `prefix::`, in an expression or a pattern.
    pub(crate) fn complete_path(&mut self, prefix: &[ast::Ident], pattern: bool) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        if let ([m], None) = (prefix, self.param(&prefix[0].name)) {
            if let Some(m) = self.module_alias(&m.name) {
                self.values_of(m, &mut out);
                self.types_of(m, false, &mut out);
                self.types_of(m, true, &mut out);
                return self.complete(Place::Member, out);
            }
            if m.name == "RingBuf" {
                out.push(candidate("new", Kind::Method, "fn() -> RingBuf<T, N>", None));
                return self.complete(Place::Member, out);
            }
        }
        let on = match self.param(&prefix[0].name) {
            Some(GArg::Type(t)) if prefix.len() == 1 => Some(t.clone()),
            _ => None,
        };
        let tn = self.type_prefix(prefix).filter(|p| p.1 == prefix.len()).map(|p| p.0);
        let t = on.or(tn.map(|tn| self.own_type(tn))).unwrap_or(Type::Error);
        out = self.cases(&t, "");
        if !pattern {
            if let Type::Fsm(_) = t {
                out.push(candidate("new", Kind::Method, format!("fn() -> {}", self.ts(&t)), None));
            }
            self.functions_of(&t, tn, false, &mut out);
        }
        self.complete(Place::Member, out);
    }

    /// A pattern for a value of type `t`.
    pub(crate) fn complete_pattern(&mut self, t: &Type) {
        if self.names().is_none() {
            return;
        }
        let name = self.name_here(t);
        let mut out = name.map(|n| self.cases(t, &format!("{}::", n))).unwrap_or_default();
        let words: &[&str] = match t {
            Type::Option(_) => &["Some", "None"],
            Type::Result(..) => &["Ok", "Err"],
            Type::Bool => &["true", "false"],
            _ => &[],
        };
        out.extend(words.iter().map(|w| candidate(*w, Kind::Variant, self.ts(t), None)));
        self.complete(Place::Member, out);
    }

    /// The states that an fsm can change to.
    pub(crate) fn complete_state(&mut self, fsm: usize) {
        if self.names().is_some() {
            let out = self.cases(&Type::Fsm(fsm), "");
            self.complete(Place::Member, out);
        }
    }

    /// The fields that a struct literal does not have yet.
    pub(crate) fn complete_field(&mut self, owner: Span, decl: &[(String, Type)], given: &[(ast::Ident, ast::Expr)]) {
        if self.names().is_none() {
            return;
        }
        let mut out = Vec::new();
        for (n, t) in decl.iter().filter(|(n, _)| !given.iter().any(|(g, _)| g.name == *n)) {
            let def = self.names().and_then(|ix| ix.member_of(owner, n));
            out.push(candidate(n, Kind::Field, self.ts(t), def));
        }
        self.complete(Place::Member, out);
    }

    /// How an enum or fsm is written in the current module.
    fn name_here(&self, t: &Type) -> Option<String> {
        let tn = self.type_name_of(t)?;
        let ((m, name), _) = self.type_names.iter().find(|(_, x)| **x == tn)?;
        if *m == self.cur {
            return Some(name.clone());
        }
        let alias = self.modules[self.cur].aliases.iter().find(|(_, x)| *x == m)?.0;
        Some(format!("{}::{}", alias, name))
    }
}

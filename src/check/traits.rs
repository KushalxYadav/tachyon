//! Traits: named sets of functions that a type can promise to have.
//!
//! Every function of a trait is a generic function with one more parameter,
//! `Self`. A call through a type parameter is checked against it, where the
//! generic item is defined. In an instance `Self` is a real type, and the call
//! goes straight to the function of its `impl` block (or to an instance of the
//! default body), so later passes see ordinary calls of known functions.
//!
//! A type implements a trait at most once. What a type parameter with the
//! bound `Sensor<[U]>` is used for therefore settles `U`.

use super::generics::{has_error, known_of, GArg, GKind, GParam, Generics, Known, Owner};
use super::{ide, suggest, Checker, TypeName};
use crate::ast;
use crate::diag::{Diagnostic, Span};
use crate::hir::*;
use crate::symbols;
use std::collections::HashMap;
use std::rc::Rc;

pub(crate) struct Trait {
    pub module: usize,
    pub public: bool,
    pub decl: Rc<ast::TraitDecl>,
    /// Those of the trait, then `Self`.
    pub params: Vec<GParam>,
    pub broken: bool,
}

/// `impl Trait<..> for Type { .. }`
pub(crate) struct Impl {
    module: usize,
    tr: usize,
    target: TypeName,
    decl: Rc<ast::ImplDecl>,
    /// The arguments of the trait, in terms of the parameters of the type;
    /// absent after an error.
    args: Option<Vec<GArg>>,
    fns: HashMap<String, ImplFn>,
    /// Ordinary functions, and which of `decl.fns` they are.
    plain: Vec<(usize, usize)>,
}

#[derive(Clone, Copy)]
pub(crate) enum ImplFn {
    Plain(usize),
    Generic(usize),
    /// Not what the trait asks for.
    Wrong,
}

/// Whether a type implements a trait, and with which arguments.
pub(crate) enum Has {
    No,
    /// There are errors elsewhere.
    Unknown,
    Yes(Vec<GArg>),
}

/// The function that a name stands for.
pub(crate) enum Found {
    Nothing,
    /// Reported.
    Wrong,
    Fn(usize),
}

/// Arguments to check once every `impl` block is known.
pub(crate) struct Later {
    params: Vec<GParam>,
    args: Vec<GArg>,
    what: String,
    span: Span,
    current: Option<(String, Span)>,
}

impl Later {
    pub fn new(params: &[GParam], args: &[GArg], what: &str, span: Span, g: &Generics) -> Later {
        Later { params: params.to_vec(), args: args.to_vec(), what: what.to_string(), span, current: g.current.clone() }
    }
}

fn is_number(b: &ast::Bound) -> bool {
    b.module.is_none() && NumClass::from_name(&b.name.name).is_some()
}

impl<'a> Checker<'a> {
    // ================================================================ declarations
    pub(crate) fn declare_trait(&mut self, t: &ast::TraitDecl) {
        if NumClass::from_name(&t.name.name).is_some() {
            let msg = format!("`{}` is a built-in bound and cannot be redefined", t.name.name);
            self.err(Diagnostic::error("E1002", t.name.span, msg));
            return;
        }
        let i = self.g.traits.len();
        self.type_names.insert((self.cur, t.name.name.clone()), TypeName::Trait(i));
        self.g.traits.push(Trait {
            module: self.cur,
            public: t.public,
            decl: Rc::new(t.clone()),
            params: Vec::new(),
            broken: false,
        });
    }

    /// The parameters of generic structs and traits, then their bounds, then
    /// which type implements what. These depend on one another, so bounds are
    /// checked at the end.
    pub(crate) fn declare_bounds(&mut self, mods: &[super::Module]) {
        self.g.later = Some(Vec::new());
        self.struct_params();
        // before the bounds, which may use instances of these
        self.define_generic_structs();
        for i in 0..self.g.traits.len() {
            let t = &self.g.traits[i];
            let decl = t.decl.clone();
            self.cur = t.module;
            let errors = self.d.items.len();
            let mut params = self.generic_params(&decl.generics, &[]);
            self.param_names_free(&params, None);
            let name = ast::Ident { name: "Self".into(), span: decl.name.span };
            let me = GParam { name, id: symbols::declare_type("Self", None), kind: GKind::Type(None) };
            self.g.bounds.insert(me.id, vec![(i, params.iter().map(GParam::itself).collect())]);
            params.push(me);
            self.g.traits[i].params = params;
            self.g.traits[i].broken = self.d.items.len() > errors;
        }
        self.struct_bounds();
        for i in 0..self.g.traits.len() {
            let t = &self.g.traits[i];
            let (decl, params) = (t.decl.clone(), t.params.clone());
            self.cur = t.module;
            let errors = self.d.items.len();
            self.trait_bounds(&decl.generics, &params, 0);
            self.g.traits[i].broken |= self.d.items.len() > errors;
        }
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                if let ast::Item::Impl(imp) = item {
                    if let Some(of) = &imp.of {
                        self.declare_impl(imp, of);
                    }
                }
            }
        }
        for l in self.g.later.take().into_iter().flatten() {
            self.g.current = l.current;
            self.args_allowed(&l.params, &l.args, &l.what, l.span);
        }
        self.g.current = None;
    }

    /// Record the traits that the parameters `params[outer..]`, declared by
    /// `decls`, have to implement.
    pub(crate) fn trait_bounds(&mut self, decls: &[ast::GenericParam], params: &[GParam], outer: usize) {
        let own = params.iter().map(|p| (p.name.name.clone(), p.itself())).collect();
        let saved = std::mem::replace(&mut self.g.env, own);
        for (d, p) in decls.iter().zip(&params[outer..]) {
            let ast::GenericParamKind::Type { bounds } = &d.kind else { continue };
            let mut list: Vec<(usize, Vec<GArg>)> = Vec::new();
            for b in bounds {
                if is_number(b) {
                    if bounds.len() > 1 {
                        let msg = format!("`{}` cannot be combined with another bound", b.name.name);
                        self.err(
                            Diagnostic::error("E1003", b.span, msg)
                                .note("a type parameter is a kind of number, or a type that implements traits"),
                        );
                    }
                    continue;
                }
                let Some(tr) = self.trait_named(b, true) else { continue };
                if list.iter().any(|l| l.0 == tr) {
                    let msg = format!("the bound `{}` is given more than once", b.name.name);
                    self.err(Diagnostic::error("E1002", b.span, msg));
                    continue;
                }
                if let Some(args) = self.trait_args(tr, b) {
                    list.push((tr, args));
                }
            }
            if !list.is_empty() {
                self.g.bounds.insert(p.id, list);
            }
        }
        self.g.env = saved;
    }

    fn trait_args(&mut self, tr: usize, b: &ast::Bound) -> Option<Vec<GArg>> {
        let params = self.g.traits[tr].params.clone();
        self.written_args(&params[..params.len() - 1], &b.args, &format!("`{}`", b.name.name), b.span)
    }

    /// The trait `b` names, as a bound or after `impl`.
    fn trait_named(&mut self, b: &ast::Bound, bound: bool) -> Option<usize> {
        let name = &b.name;
        let m = match &b.module {
            Some(m) => self.resolve_alias(m)?,
            None => self.cur,
        };
        if ide::is_cursor(name) {
            self.complete_bound(b.module.is_some().then_some(m), bound);
        }
        let tr = match self.type_in(m, name) {
            Some(TypeName::Trait(tr)) => tr,
            found => {
                let mut d = if !bound && is_number(b) {
                    let msg = format!("`{}` is a built-in bound, which only numbers satisfy", name.name);
                    Diagnostic::error("E1003", name.span, msg)
                } else if found.is_some() {
                    Diagnostic::error("E1003", name.span, format!("`{}` is a type, not a trait", name.name))
                } else if bound {
                    Diagnostic::error("E1003", name.span, format!("unknown bound `{}`", name.name)).note(
                        "a type parameter is any type, or `Num`, `Signed`, `Int` or `Float`, or implements a trait",
                    )
                } else {
                    Diagnostic::error("E1003", name.span, format!("cannot find trait `{}`", name.name))
                };
                let mut known: Vec<String> =
                    self.g.traits.iter().filter(|t| t.module == m).map(|t| t.decl.name.name.clone()).collect();
                if bound && b.module.is_none() {
                    known.extend(NumClass::ALL.map(String::from));
                }
                if let Some(s) = suggest(&name.name, known.iter().map(String::as_str)) {
                    d = d.help(format!("did you mean `{}`?", s));
                }
                self.err(d);
                return None;
            }
        };
        if let Some(u) = &b.unit {
            let msg = format!("units cannot be attached to the trait `{}`", name.name);
            self.err(Diagnostic::error("E2006", u.span, msg));
        }
        Some(tr)
    }

    /// Record that a type implements a trait.
    fn declare_impl(&mut self, imp: &ast::ImplDecl, of: &ast::Bound) {
        let tr = self.trait_named(of, false);
        let Some(target) = self.impl_target(imp) else { return };
        let Some(tr) = tr else { return };
        if let Some(&k) = self.g.impl_index.get(&(tr, target)) {
            let first = self.g.impls[k].decl.span;
            let msg = format!("`{}` implements `{}` more than once", imp.target.name, of.name.name);
            self.err(
                Diagnostic::error("E1002", of.span, msg)
                    .secondary(Span { lo: first.lo, hi: first.lo + 4 }, "first implemented here"),
            );
            return;
        }
        let env = self.self_env(target);
        let saved = std::mem::replace(&mut self.g.env, env);
        let args = self.trait_args(tr, of);
        self.g.env = saved;
        let k = self.g.impls.len();
        self.g.impl_index.insert((tr, target), k);
        self.g.impls_of.entry(target).or_default().push(k);
        self.g.impls.push(Impl {
            module: self.cur,
            tr,
            target,
            decl: Rc::new(imp.clone()),
            args,
            fns: HashMap::new(),
            plain: Vec::new(),
        });
    }

    /// The type an `impl` block is for, if it can have one.
    pub(crate) fn impl_target(&mut self, imp: &ast::ImplDecl) -> Option<TypeName> {
        let name = &imp.target;
        let mut m = self.cur;
        if let Some(alias) = &imp.module {
            m = self.resolve_alias(alias)?;
            if imp.of.is_none() {
                self.err(
                    Diagnostic::error("E1003", name.span, format!("`{}` belongs to another module", name.name))
                        .note("an `impl` block must be in the same module as the type it extends")
                        .help("only an `impl` of a trait can be anywhere"),
                );
                return None;
            }
        }
        if ide::is_cursor(name) {
            match imp.of {
                Some(_) => self.complete_type(imp.module.is_some().then_some(m), name.span),
                None => self.complete_bound(None, false),
            }
        }
        let built_in = imp.module.is_none() && super::RESERVED_TYPES.contains(&name.name.as_str());
        let tn = if built_in { None } else { self.type_in(m, name) };
        if imp.of.is_some() && (built_in || imp.unit.is_some()) || matches!(tn, Some(TypeName::Trait(_))) {
            let msg = match imp.of {
                Some(_) => format!("`{}` cannot implement a trait", name.name),
                None => format!("`{}` is a trait and has no functions of its own", name.name),
            };
            self.err(
                Diagnostic::error("E1003", name.span, msg)
                    .note("`impl` blocks are for structs, enums and state machines"),
            );
            return None;
        }
        let Some(tn) = tn else {
            let msg = format!("cannot find type `{}` in this module", name.name);
            let mut d = Diagnostic::error("E1003", name.span, msg);
            if imp.of.is_none() {
                d = d.note("an `impl` block must be in the same module as the type it extends");
            }
            let names: Vec<String> = self.type_names.keys().filter(|k| k.0 == m).map(|k| k.1.clone()).collect();
            if let Some(sg) = suggest(&name.name, names.iter().map(String::as_str)) {
                d = d.help(format!("did you mean `{}`?", sg));
            }
            self.err(d);
            return None;
        };
        match tn {
            TypeName::Generic(g) => {
                if !self.impl_params_match(g, imp) {
                    return None;
                }
                self.note_impl_params(g, imp);
                if m != self.cur {
                    let params = self.g.structs[g].params.clone();
                    self.param_names_free(&params, Some(name.span));
                }
            }
            _ if !imp.args.is_empty() => {
                let sp = imp.args[0].span().to(imp.args[imp.args.len() - 1].span());
                let msg = format!("type `{}` takes no generic arguments", name.name);
                self.err(Diagnostic::error("E1003", sp, msg));
                return None;
            }
            _ => {}
        }
        Some(tn)
    }

    /// What names stand for in an `impl` block of `tn`: the parameters of the
    /// type, and `Self`.
    pub(crate) fn self_env(&self, tn: TypeName) -> HashMap<String, GArg> {
        let mut env = HashMap::new();
        if let TypeName::Generic(g) = tn {
            env.extend(self.g.structs[g].params.iter().map(|p| (p.name.name.clone(), p.itself())));
        }
        env.insert("Self".to_string(), GArg::Type(self.own_type(tn)));
        env
    }

    /// The type `tn`; a generic struct with its own parameters as arguments.
    pub(crate) fn own_type(&self, tn: TypeName) -> Type {
        match tn {
            TypeName::Generic(g) if self.g.structs[g].own != usize::MAX => Type::Struct(self.g.structs[g].own),
            tn => tn.to_type(),
        }
    }

    /// Declare the functions of all traits.
    pub(crate) fn declare_trait_fns(&mut self) {
        for i in 0..self.g.traits.len() {
            let t = &self.g.traits[i];
            let decl = t.decl.clone();
            self.cur = t.module;
            for f in &decl.fns {
                self.ident_ok(&f.name.name, f.name.span);
                let key = (TypeName::Trait(i), f.name.name.clone());
                if self.g.methods.contains_key(&key) {
                    let msg = format!("`{}::{}` is defined more than once", decl.name.name, f.name.name);
                    self.err(Diagnostic::error("E1002", f.name.span, msg));
                    continue;
                }
                let n = self.g.traits[i].params.len();
                let owner = Owner { name: decl.name.name.clone(), n, tn: TypeName::Trait(i), of: None };
                let gf = self.declare_generic_fn(f, Some(owner));
                self.g.methods.insert(key, gf);
            }
        }
    }

    // ================================================================ implementations
    /// Declare the functions in `impl` blocks of traits, and compare them with
    /// what the traits ask for.
    pub(crate) fn declare_impl_fns(&mut self) {
        for k in 0..self.g.impls.len() {
            let imp = &self.g.impls[k];
            let (tr, target, decl) = (imp.tr, imp.target, imp.decl.clone());
            self.cur = imp.module;
            let of = decl.of.as_ref().unwrap();
            let trait_name = self.g.traits[tr].decl.name.clone();
            for (at, f) in decl.fns.iter().enumerate() {
                let name = &f.name.name;
                self.ident_ok(name, f.name.span);
                let Some(gf) = self.trait_fn(tr, name) else {
                    let msg = format!("`{}` is not a function of trait `{}`", name, trait_name.name);
                    let mut d =
                        Diagnostic::error("E2021", f.name.span, msg).secondary(trait_name.span, "declared here");
                    let all = self.method_names(TypeName::Trait(tr));
                    d = match suggest(name, all.iter().map(String::as_str)) {
                        Some(s) => d.help(format!("did you mean `{}`?", s)),
                        None => d.help(format!("put it in `impl {} {{ .. }}`", decl.target.name)),
                    };
                    self.err(d);
                    continue;
                };
                self.note_implements(f.name.span, self.g.fns[gf].sig.name_span);
                if self.g.impls[k].fns.contains_key(name) {
                    let msg = format!("`{}::{}` is defined more than once", decl.target.name, name);
                    self.err(Diagnostic::error("E1002", f.name.span, msg));
                    continue;
                }
                let errors = self.d.items.len();
                let mut own = Vec::new();
                let (mut func, sig) = if !f.generics.is_empty() || matches!(target, TypeName::Generic(_)) {
                    let n = if let TypeName::Generic(g) = target { self.g.structs[g].params.len() } else { 0 };
                    let owner = Owner { name: decl.target.name.clone(), n, tn: target, of: Some(tr) };
                    let g2 = self.declare_generic_fn(f, Some(owner));
                    own = self.g.fns[g2].params[n..].to_vec();
                    (ImplFn::Generic(g2), self.g.fns[g2].sig.clone())
                } else {
                    let env = self.self_env(target);
                    let saved = std::mem::replace(&mut self.g.env, env);
                    let mut def = self.fn_sig(&f.name, &f.params, f.ret.as_ref(), &f.attrs, false, f.span);
                    def.contracts = self.contracts(&f.states, &def);
                    self.g.env = saved;
                    def.name = self.trait_fn_name(tr, &target.to_type(), name);
                    let fid = self.p.fns.len();
                    self.p.fns.push(def.clone());
                    self.g.impls[k].plain.push((fid, at));
                    (ImplFn::Plain(fid), def)
                };
                if self.d.items.len() == errors && !self.g.fns[gf].broken {
                    self.compare_with_trait(k, gf, f, &sig, &own);
                }
                if self.d.items.len() > errors {
                    func = ImplFn::Wrong;
                }
                self.g.impls[k].fns.insert(name.clone(), func);
            }
            let t = self.g.traits[tr].decl.clone();
            let defined = |f: &ast::FnDecl| decl.fns.iter().any(|g| g.name.name == f.name.name);
            let missing: Vec<&ast::FnDecl> = t.fns.iter().filter(|f| f.body.is_none() && !defined(f)).collect();
            if !missing.is_empty() {
                let list = missing.iter().map(|f| format!("`{}`", f.name.name)).collect::<Vec<_>>().join(", ");
                let msg = format!("`{}` does not define {} of trait `{}`", decl.target.name, list, trait_name.name);
                let mut d = Diagnostic::error("E2021", of.span, msg);
                for f in missing {
                    d = d.secondary(f.name.span, "declared here, without a default");
                }
                self.err(d);
            }
        }
    }

    /// Whether `f`, with the signature `sig`, can stand in for function `gf` of
    /// a trait.
    fn compare_with_trait(&mut self, k: usize, gf: usize, f: &ast::FnDecl, sig: &FnDef, own: &[GParam]) {
        let imp = &self.g.impls[k];
        let Some(args) = &imp.args else { return };
        let me = self.own_type(imp.target);
        if me.is_error() {
            return;
        }
        let n = args.len() + 1;
        let trait_name = self.g.traits[imp.tr].decl.name.name.clone();
        let g = &self.g.fns[gf];
        let (params, want, has_self) = (g.params.clone(), g.sig.clone(), g.has_self);
        let name = &f.name.name;
        let mut wrong: Vec<(Span, String, Option<String>)> = Vec::new();
        let count = |n: usize, what: &str| match n {
            0 => format!("no {}s", what),
            1 => format!("1 {}", what),
            n => format!("{} {}s", n, what),
        };
        let number = |n: usize| if n == 0 { "none".to_string() } else { n.to_string() };
        if params.len() - n != own.len() {
            let (a, b) = (count(own.len(), "generic parameter"), number(params.len() - n));
            let msg = format!("`{}` has {}, but {} in trait `{}`", name, a, b, trait_name);
            wrong.push((f.name.span, msg, None));
        } else if f.has_self != has_self {
            let msg = match has_self {
                true => format!("`{}` has no `self`, but is a method in trait `{}`", name, trait_name),
                false => format!("`{}` is a method, but has no `self` in trait `{}`", name, trait_name),
            };
            wrong.push((f.name.span, msg, None));
        } else if sig.params.len() != want.params.len() {
            let skip = usize::from(has_self);
            let (a, b) = (count(sig.params.len() - skip, "argument"), number(want.params.len() - skip));
            let msg = format!("`{}` takes {}, but {} in trait `{}`", name, a, b, trait_name);
            wrong.push((f.name.span, msg, None));
        } else {
            let mut all = args.clone();
            all.push(GArg::Type(me));
            all.extend(own.iter().map(GParam::itself));
            let known = known_of(&params, &all);
            for (p, q) in params[n..].iter().zip(own) {
                if !self.same_bound(p, q, &known) {
                    let same_kind = std::mem::discriminant(&p.kind) == std::mem::discriminant(&q.kind);
                    let what = if same_kind { "has another bound" } else { "is another kind of parameter" };
                    let msg = format!("`{}` {} in trait `{}`", q.name.name, what, trait_name);
                    wrong.push((q.name.span, msg, None));
                }
            }
            let same_bounds = wrong.is_empty();
            for ((p, q), written) in want.params.iter().zip(&sig.params).zip(&f.params) {
                let ty = self.filled(&p.ty, &known, f.name.span);
                if p.mutable != q.mutable {
                    let (a, b) = if q.mutable { ("`mut`", "is not") } else { ("not `mut`", "is") };
                    let msg = format!("`{}` is {}, but it {} in trait `{}`", q.name, a, b, trait_name);
                    wrong.push((q.span, msg, None));
                } else if same_bounds && ty.as_ref().is_some_and(|t| *t != q.ty) {
                    let (a, b) = (self.ts(&q.ty), self.ts(&ty.unwrap()));
                    let msg = format!("`{}` is `{}`, but `{}` in trait `{}`", q.name, a, b, trait_name);
                    wrong.push((written.ty.span, msg, None));
                }
            }
            let ret = self.filled(&want.ret, &known, f.name.span);
            if same_bounds && ret.as_ref().is_some_and(|t| *t != sig.ret) {
                let (a, b) = (self.ts(&sig.ret), self.ts(&ret.unwrap()));
                let msg = format!("`{}` returns `{}`, but `{}` in trait `{}`", name, a, b, trait_name);
                wrong.push((f.ret.as_ref().map_or(f.name.span, |t| t.span), msg, None));
            }
            wrong.extend(
                self.weaker(name, &want, sig, &trait_name)
                    .into_iter()
                    .map(|(sp, m, h)| (sp.unwrap_or(f.name.span), m, h)),
            );
        }
        for (sp, msg, help) in wrong {
            let mut d = Diagnostic::error("E2021", sp, msg).secondary(want.name_span, "declared here");
            if let Some(h) = help {
                d = d.help(h);
            }
            self.err(d);
        }
    }

    /// Whether own parameter `q` of a function has the bound of `p`, its
    /// counterpart in the trait.
    fn same_bound(&mut self, p: &GParam, q: &GParam, known: &Known) -> bool {
        let kinds = match (p.kind, q.kind) {
            (GKind::Type(Some((c, u))), GKind::Type(Some((d, v)))) => {
                c == d
                    && match (u, v) {
                        (Some(u), Some(v)) => known.fill(&u).is_none_or(|(w, open)| open.is_empty() && w == v),
                        (u, v) => u == v,
                    }
            }
            (a, b) => a == b,
        };
        let bounds = |c: &Self, p: &GParam| c.g.bounds.get(&p.id).cloned().unwrap_or_default();
        let (want, have) = (bounds(self, p), bounds(self, q));
        kinds
            && want.len() == have.len()
            && want.iter().all(|(tr, args)| {
                let args = self.fill_args(args, known, q.name.span);
                have.iter().any(|(t, a)| t == tr && args.as_ref().is_none_or(|args| args == a))
            })
    }

    /// The promises of a trait's function that `sig` does not keep.
    fn weaker(
        &self,
        name: &str,
        want: &FnDef,
        sig: &FnDef,
        trait_name: &str,
    ) -> Vec<(Option<Span>, String, Option<String>)> {
        let mut out = Vec::new();
        // the limits imply `@realtime`
        let limits = want.attrs.stack_max.or(want.attrs.wcet_max).is_some();
        if want.attrs.realtime && !sig.attrs.realtime && !limits {
            let msg = format!("`{}` must be `@realtime`, as in trait `{}`", name, trait_name);
            out.push((None, msg, Some("write `@realtime` before `fn`".to_string())));
        }
        let limits = [
            ("stack_max", want.attrs.stack_max, sig.attrs.stack_max),
            ("wcet_max", want.attrs.wcet_max, sig.attrs.wcet_max),
        ];
        for (attr, want, have) in limits {
            let Some((most, _)) = want else { continue };
            if have.is_none_or(|(n, _)| n > most) {
                let msg = format!("`{}` must keep `@{}({})`, as in trait `{}`", name, attr, most, trait_name);
                let help = format!("write `@{}({})`, or less, before `fn`", attr, most);
                out.push((have.map(|h| h.1), msg, Some(help)));
            }
        }
        let same = |a: &Contract, b: &Contract| a.param == b.param && a.path == b.path;
        for c in &sig.contracts {
            let promised = want.contracts.iter().find(|w| same(w, c));
            if promised.map_or(self.p.fsms[c.fsm].all_states(), |w| w.entry) & !c.entry != 0 {
                let msg = format!("`{}` demands a state of `{}` that trait `{}` does not", name, c.shown, trait_name);
                out.push((Some(c.span), msg, Some("accept every state that the trait allows".to_string())));
            }
        }
        for w in &want.contracts {
            let Some(exit) = w.exit else { continue };
            let have = sig.contracts.iter().find(|c| same(c, w));
            if have.and_then(|c| c.exit).is_none_or(|e| e & !exit != 0) {
                let msg = format!("`{}` must promise the states of `{}`, as in trait `{}`", name, w.shown, trait_name);
                out.push((have.map(|c| c.span), msg, Some("add the `where` clause of the trait".to_string())));
            }
        }
        out
    }

    /// Check the bodies of ordinary functions in `impl` blocks of traits.
    pub(crate) fn check_impl_bodies(&mut self) {
        for k in 0..self.g.impls.len() {
            let imp = &self.g.impls[k];
            let (decl, plain) = (imp.decl.clone(), imp.plain.clone());
            self.cur = imp.module;
            self.g.env = self.self_env(imp.target);
            for (fid, at) in plain {
                self.check_body(fid, decl.fns[at].body.as_ref().unwrap());
            }
            self.g.env.clear();
        }
    }

    // ================================================================ lookup
    pub(crate) fn trait_fn(&self, tr: usize, name: &str) -> Option<usize> {
        self.g.methods.get(&(TypeName::Trait(tr), name.to_string())).copied()
    }

    /// The declared type that `t` is, or is an instance of.
    pub(crate) fn type_name_of(&self, t: &Type) -> Option<TypeName> {
        Some(match t {
            Type::Struct(i) => self.origin(*i).map_or(TypeName::Struct(*i), TypeName::Generic),
            Type::Enum(i) => TypeName::Enum(*i),
            Type::Fsm(i) => TypeName::Fsm(*i),
            _ => return None,
        })
    }

    /// How function `f` of trait `tr` is called for type `t`: `Lidar::read`, or
    /// `Lidar::Sensor::read` if `Lidar` has another `read`.
    pub(crate) fn trait_fn_name(&self, tr: usize, t: &Type, f: &str) -> String {
        let another = self.type_name_of(t).is_some_and(|tn| {
            let key = (tn, f.to_string());
            self.methods.contains_key(&key)
                || self.g.methods.contains_key(&key)
                || matches!(tn, TypeName::Fsm(_)) && f == "new"
                || self.traits_of(t).iter().any(|&o| o != tr && self.trait_fn(o, f).is_some())
        });
        let t = self.ts(t);
        if another {
            format!("{}::{}::{}", t, self.g.traits[tr].decl.name.name, f)
        } else {
            format!("{}::{}", t, f)
        }
    }

    /// The traits a type implements, or a parameter has to.
    pub(crate) fn traits_of(&self, t: &Type) -> Vec<usize> {
        if let Type::Param(id) = t {
            return self.g.bounds.get(id).iter().flat_map(|b| b.iter().map(|b| b.0)).collect();
        }
        let list = self.type_name_of(t).and_then(|tn| self.g.impls_of.get(&tn));
        list.into_iter().flatten().map(|&k| self.g.impls[k].tr).collect()
    }

    /// The function `name` that `t` has from a trait.
    pub(crate) fn trait_method(&mut self, t: &Type, name: &ast::Ident) -> Found {
        let all: Vec<(usize, usize)> =
            self.traits_of(t).into_iter().filter_map(|tr| Some((tr, self.trait_fn(tr, &name.name)?))).collect();
        let seen: Vec<(usize, usize)> = all
            .iter()
            .filter(|(tr, _)| self.g.traits[*tr].public || self.g.traits[*tr].module == self.cur)
            .copied()
            .collect();
        match (&seen[..], &all[..]) {
            ([], []) => Found::Nothing,
            ([], [(tr, _), ..]) => {
                let t = &self.g.traits[*tr];
                let (m, id) = (t.module, ast::Ident { name: t.decl.name.name.clone(), span: name.span });
                self.check_visible(m, false, "trait", &id);
                Found::Wrong
            }
            ([(_, gf)], _) => {
                self.note_trait_fn(name, *gf, t);
                Found::Fn(*gf)
            }
            _ => {
                let names: Vec<String> = seen.iter().map(|(tr, _)| self.g.traits[*tr].decl.name.name.clone()).collect();
                let list = names.iter().map(|n| format!("`{}`", n)).collect::<Vec<_>>().join(" and ");
                let msg = format!("`{}` has a function `{}` from {}", self.ts(t), name.name, list);
                self.err(
                    Diagnostic::error("E1006", name.span, msg)
                        .label("which one?")
                        .help(format!("name the trait: `{}::{}(..)`", names[0], name.name)),
                );
                Found::Wrong
            }
        }
    }

    /// The function that `name` stands for if `t` is, or was where the generic
    /// item is defined, a type parameter. An instance uses the function that
    /// was found there, whatever else its type has under this name.
    pub(crate) fn param_method(&mut self, t: &Type, name: &ast::Ident) -> Found {
        if let Some(&gf) = self.g.dispatch.get(&name.span) {
            return Found::Fn(gf);
        }
        if !matches!(t, Type::Param(_)) {
            return Found::Nothing;
        }
        let found = self.trait_method(t, name);
        if let Found::Fn(gf) = found {
            self.g.dispatch.insert(name.span, gf);
        }
        found
    }

    /// Mention a trait with function `name`, for a type that has none.
    pub(crate) fn trait_hint(&self, t: &Type, name: &str, d: Diagnostic) -> Diagnostic {
        let usable = |t: &super::traits::Trait| t.module == self.cur || t.public && self.imports(t.module);
        let found = (0..self.g.traits.len()).find(|&i| usable(&self.g.traits[i]) && self.trait_fn(i, name).is_some());
        let Some(tr) = found else { return d };
        let params = &self.g.traits[tr].params;
        let args: Vec<GArg> = params[..params.len() - 1].iter().map(GParam::itself).collect();
        let shown = format!("{}{}", self.trait_path(tr), self.show_args(&args));
        match t {
            Type::Param(id) if symbols::name(*id) != "Self" => {
                d.help(format!("give it a bound that has one: `{}`", self.with_bound(*id, &shown)))
            }
            _ if self.type_name_of(t).is_some() => {
                let name = self.trait_path(tr);
                d.note(format!("trait `{}` has one, but `{}` does not implement it", name, self.ts(t)))
            }
            _ => d,
        }
    }

    fn imports(&self, m: usize) -> bool {
        self.modules[self.cur].aliases.values().any(|&x| x == m)
    }

    /// A trait as it is written in the current module.
    fn trait_path(&self, tr: usize) -> String {
        let t = &self.g.traits[tr];
        let alias = self.modules[self.cur].aliases.iter().filter(|(_, m)| **m == t.module && t.module != self.cur);
        match alias.map(|(a, _)| a).min() {
            Some(a) => format!("{}::{}", a, t.decl.name.name),
            None => t.decl.name.name.clone(),
        }
    }

    /// The declaration of parameter `id` with one more bound.
    fn with_bound(&self, id: u32, more: &str) -> String {
        let mut out = format!("{}: ", symbols::name(id));
        for (tr, args) in self.g.bounds.get(&id).into_iter().flatten() {
            out += &format!("{}{} + ", self.trait_path(*tr), self.show_args(args));
        }
        out + more
    }

    /// The function to call for function `gf` of a trait, with these arguments:
    /// `None` if it is the trait's own, `Some(None)` after an error.
    pub(crate) fn implemented(&mut self, gf: usize, args: &[GArg], sp: Span) -> Option<Option<usize>> {
        let g = &self.g.fns[gf];
        let Some(Owner { tn: TypeName::Trait(tr), n, .. }) = g.owner else { return None };
        let GArg::Type(t) = &args[n - 1] else { return None };
        let has_body = g.decl.body.is_some();
        if matches!(t, Type::Param(_)) {
            return None;
        }
        let k = self.type_name_of(t).and_then(|tn| self.g.impl_index.get(&(tr, tn)).copied());
        let Some(k) = k else { return Some(None) };
        match self.g.impls[k].fns.get(&g.decl.name.name).copied() {
            Some(ImplFn::Plain(fid)) => Some(Some(fid)),
            Some(ImplFn::Generic(g2)) => {
                let mut all = match t {
                    Type::Struct(i) => self.g.origin.get(i).map(|o| o.1.clone()).unwrap_or_default(),
                    _ => Vec::new(),
                };
                all.extend(args[n..].iter().cloned());
                Some(self.instantiate_fn(g2, all, sp))
            }
            None if has_body => None,
            Some(ImplFn::Wrong) | None => Some(None),
        }
    }

    /// The function in the `impl` block of `tn` for function `gf` of a trait.
    pub(crate) fn impl_fn(&self, gf: usize, tn: TypeName) -> Option<ImplFn> {
        let g = &self.g.fns[gf];
        let Some(Owner { tn: TypeName::Trait(tr), .. }) = g.owner else { return None };
        let k = *self.g.impl_index.get(&(tr, tn))?;
        self.g.impls[k].fns.get(&g.decl.name.name).copied()
    }

    // ================================================================ bounds
    pub(crate) fn implements(&mut self, t: &Type, tr: usize, sp: Span) -> Has {
        if has_error(t) {
            return Has::Unknown;
        }
        if let Type::Param(id) = t {
            let own = self.g.bounds.get(id).and_then(|b| b.iter().find(|b| b.0 == tr));
            return own.map_or(Has::No, |b| Has::Yes(b.1.clone()));
        }
        let k = self.type_name_of(t).and_then(|tn| self.g.impl_index.get(&(tr, tn)));
        let Some(&k) = k else { return Has::No };
        let Some(args) = self.g.impls[k].args.clone() else { return Has::Unknown };
        let origin = if let Type::Struct(i) = t { self.g.origin.get(i).cloned() } else { None };
        let Some((g, actual)) = origin else { return Has::Yes(args) };
        let known = known_of(&self.g.structs[g].params, &actual);
        self.fill_args(&args, &known, sp).map_or(Has::Unknown, Has::Yes)
    }

    /// Report the first trait that an argument does not implement as its
    /// parameter asks.
    pub(crate) fn traits_allowed(&mut self, params: &[GParam], args: &[GArg], what: &str, span: Span) -> bool {
        let known = known_of(params, args);
        for (p, a) in params.iter().zip(args) {
            let GArg::Type(t) = a else { continue };
            for (tr, pattern) in self.g.bounds.get(&p.id).cloned().unwrap_or_default() {
                let have = match self.implements(t, tr, span) {
                    Has::Unknown => continue,
                    Has::No => None,
                    Has::Yes(have) => Some(have),
                };
                let want = match (self.fill_args(&pattern, &known, span), &have) {
                    (Some(want), _) => want,
                    (None, None) => pattern,
                    (None, _) => continue,
                };
                if have.as_ref() == Some(&want) {
                    continue;
                }
                let name = self.trait_path(tr);
                let need = format!("{}{}", name, self.show_args(&want));
                let shown = self.ts(t);
                let d = if p.name.name == "Self" {
                    Diagnostic::error("E2019", span, format!("`{}` does not implement `{}`", shown, need))
                } else {
                    let (name, at) = (&p.name.name, p.name.span);
                    let msg =
                        format!("`{}` cannot be the `{}` of {}, which must implement `{}`", shown, name, what, need);
                    Diagnostic::error("E2019", span, msg).secondary(at, "declared here")
                };
                let d = match (have, t) {
                    (Some(have), Type::Param(id)) => {
                        d.note(format!("it is declared as `{}: {}{}`", symbols::name(*id), name, self.show_args(&have)))
                    }
                    (Some(have), _) => d.note(format!("it implements `{}{}`", name, self.show_args(&have))),
                    (None, Type::Param(id)) => {
                        d.help(format!("give the caller's parameter this bound: `{}`", self.with_bound(*id, &need)))
                    }
                    (None, t) if self.type_name_of(t).is_some() => {
                        d.help(format!("write `impl {} for {} {{ .. }}`", need, shown))
                    }
                    _ => d.note("only structs, enums and state machines can implement a trait"),
                };
                self.err(d);
                return false;
            }
        }
        true
    }

    /// A type that implements a trait settles the arguments of the trait.
    pub(crate) fn learn_traits(&mut self, params: &[GParam], known: &mut Known, sp: Span) {
        let bounded: Vec<&GParam> = params.iter().filter(|p| self.g.bounds.contains_key(&p.id)).collect();
        // one may lead to another
        for _ in 0..bounded.len() {
            for p in &bounded {
                let Some(t) = known.type_of(p.id) else { continue };
                for (tr, pattern) in self.g.bounds[&p.id].clone() {
                    if let Has::Yes(have) = self.implements(&t, tr, sp) {
                        let mut found = Known::default();
                        self.learn_args(&pattern, &have, &mut found);
                        known.replace(found);
                        self.learn_args(&pattern, &have, known);
                    }
                }
            }
        }
    }
}

//! Generic functions and structs.
//!
//! A generic item is checked twice. First once and for all, where it is
//! defined, with its parameters standing for themselves: a type parameter is
//! an unknown type (or an unknown kind of number), a unit parameter one more
//! base dimension, a `const` parameter an unknown length. That finds almost
//! every mistake before the item is ever used, but its result is thrown away.
//! Then, for each distinct list of arguments, as an ordinary item with the
//! arguments in place of the parameters. Later passes only see those
//! instances, so every proof is about code that runs.

use super::expr::error_expr;
use super::traits::{Impl, Later, Trait};
use super::{join_kind, Checker, TypeName};
use crate::ast;
use crate::diag::{Diagnostic, Span};
use crate::hir::*;
use crate::symbols;
use crate::units::Unit;
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

/// How deep instances may ask for further instances.
const MAX_DEPTH: usize = 128;
/// How many instances of functions a program may have.
const MAX_INSTANCES: usize = 10_000;
/// How many parts a type argument may have.
const MAX_ARG_SIZE: usize = 1000;

#[derive(Clone)]
pub(crate) struct GParam {
    pub name: ast::Ident,
    pub id: u32,
    pub kind: GKind,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum GKind {
    /// With its bound: a class of numbers, of one unit or of any.
    Type(Option<(NumClass, Option<Unit>)>),
    Unit,
    Const,
}

/// The argument for one parameter.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum GArg {
    Type(Type),
    Unit(Unit),
    Len(u64),
}

impl GParam {
    /// The parameter as its own argument.
    pub fn itself(&self) -> GArg {
        match self.kind {
            GKind::Type(None) => GArg::Type(Type::Param(self.id)),
            GKind::Type(Some((c, u))) => {
                GArg::Type(Type::Num(NumKind::Param(self.id, c), u.unwrap_or(Unit::param(self.id))))
            }
            GKind::Unit => GArg::Unit(Unit::param(self.id)),
            GKind::Const => GArg::Len(symbols::length(self.id)),
        }
    }

    fn show(&self) -> String {
        match self.kind {
            GKind::Unit => format!("[{}]", self.name.name),
            _ => self.name.name.clone(),
        }
    }
}

pub(crate) struct GenStruct {
    module: usize,
    decl: Rc<ast::StructDecl>,
    pub params: Vec<GParam>,
    /// The instance whose arguments are the parameters themselves.
    pub own: usize,
    /// Its definition has errors, so its instances are not looked at.
    broken: bool,
    /// A bound is wrong, so its methods are not looked at either.
    bad_bounds: bool,
}

impl GenStruct {
    pub fn name_span(&self) -> Span {
        self.decl.name.span
    }
}

/// Where a function is declared, if not on its own.
#[derive(Clone)]
pub(crate) struct Owner {
    pub name: String,
    /// How many parameters of the function belong to it.
    pub n: usize,
    /// A type, or a trait, whose last parameter is `Self`.
    pub tn: TypeName,
    /// The trait, in an `impl` of one.
    pub of: Option<usize>,
}

pub(crate) struct GenFn {
    pub module: usize,
    pub public: bool,
    pub has_self: bool,
    pub decl: Rc<ast::FnDecl>,
    pub owner: Option<Owner>,
    pub params: Vec<GParam>,
    /// The signature in terms of the parameters.
    pub sig: FnDef,
    pub broken: bool,
}

/// What a call says about the parameters of a generic function.
#[derive(Default)]
pub(crate) struct Given<'x> {
    /// The type before `::`, if it is known.
    pub on: Option<Type>,
    /// The arguments written after that type,
    pub of_type: Option<&'x ast::PathArgs>,
    /// and after the function.
    pub own: Option<&'x ast::PathArgs>,
}

struct Job {
    fid: usize,
    gf: usize,
    args: Vec<GArg>,
    depth: usize,
}

/// Everything the checker knows about generic items.
#[derive(Default)]
pub(crate) struct Generics {
    pub structs: Vec<GenStruct>,
    pub fns: Vec<GenFn>,
    pub fn_names: HashMap<(usize, String), usize>,
    /// Also the functions of traits.
    pub methods: HashMap<(TypeName, String), usize>,
    pub traits: Vec<Trait>,
    pub impls: Vec<Impl>,
    pub impl_index: HashMap<(usize, TypeName), usize>,
    pub impls_of: HashMap<TypeName, Vec<usize>>,
    /// The traits that a type parameter has to implement.
    pub bounds: HashMap<u32, Vec<(usize, Vec<GArg>)>>,
    /// What names in generic items stand for, by their place: functions of
    /// traits, called through a type parameter.
    pub dispatch: HashMap<Span, usize>,
    /// Bounds to check later, while declarations are collected.
    pub later: Option<Vec<Later>>,
    struct_index: HashMap<(usize, Vec<GArg>), usize>,
    /// The generic struct and the arguments of a struct instance.
    pub origin: HashMap<usize, (usize, Vec<GArg>)>,
    fn_index: HashMap<(usize, Vec<GArg>), usize>,
    /// What the parameters stand for in the item being checked.
    pub env: HashMap<String, GArg>,
    /// Name and first use of the instance being checked.
    pub current: Option<(String, Span)>,
    jobs: VecDeque<Job>,
    depth: usize,
    struct_depth: usize,
    /// The limit on instances has been reported.
    full: bool,
    /// Checking definitions, not instances.
    definitions: bool,
}

/// What is known about parameters while inferring them. The kind and the unit
/// of a number are found independently.
#[derive(Default, Clone)]
pub(crate) struct Known {
    kinds: HashMap<u32, NumKind>,
    units: HashMap<u32, Unit>,
    types: HashMap<u32, Type>,
    lens: HashMap<u32, u64>,
    /// Written at the call, or known from the type before `.` or `::`.
    fixed: HashSet<u32>,
}

impl Known {
    pub fn type_of(&self, id: u32) -> Option<Type> {
        self.types.get(&id).cloned()
    }

    /// Prefer what `new` knows, except to what is fixed.
    pub fn replace(&mut self, new: Known) {
        let free = |id: &u32| !self.fixed.contains(id);
        self.kinds.extend(new.kinds.into_iter().filter(|x| free(&x.0)));
        self.units.extend(new.units.into_iter().filter(|x| free(&x.0)));
        self.types.extend(new.types.into_iter().filter(|x| free(&x.0)));
        self.lens.extend(new.lens.into_iter().filter(|x| free(&x.0)));
    }

    fn fix(&mut self, params: &[GParam], args: &[GArg]) {
        params.iter().zip(args).for_each(|(p, a)| self.learn(p, a));
        self.fixed.extend(params.iter().map(|p| p.id));
    }

    fn learn(&mut self, p: &GParam, a: &GArg) {
        match (p.kind, a) {
            (GKind::Type(None), GArg::Type(t)) => {
                self.types.insert(p.id, t.clone());
            }
            (GKind::Type(Some(_)), GArg::Type(Type::Num(k, u))) => {
                self.kinds.insert(p.id, *k);
                self.units.insert(p.id, *u);
            }
            (GKind::Unit, GArg::Unit(u)) => {
                self.units.insert(p.id, *u);
            }
            (GKind::Const, GArg::Len(n)) => {
                self.lens.insert(p.id, *n);
            }
            _ => {}
        }
    }

    /// What to expect of the vague value `e`: literals take their default
    /// types, and an array has as many elements as are written.
    fn guess(&self, pattern: &Type, e: &ast::Expr) -> Known {
        let mut out = self.clone();
        out.kinds.values_mut().for_each(|k| *k = k.defaulted());
        out.types.values_mut().for_each(|t| *t = t.defaulted());
        if let Type::Array(_, n) = pattern {
            let len = if let ast::ExprKind::ArrayLit(xs) = &e.kind { xs.len() as u64 } else { 1 };
            if let (Some(id), 1..) = (symbols::length_param(*n), len) {
                out.lens.entry(id).or_insert(len);
            }
        }
        out
    }

    fn argument(&self, p: &GParam) -> Option<GArg> {
        Some(match p.kind {
            GKind::Type(None) => GArg::Type(self.types.get(&p.id)?.defaulted()),
            GKind::Type(Some((class, unit))) => {
                let k = match self.kinds.get(&p.id)? {
                    NumKind::IntLit if class == NumClass::Float => NumKind::F64,
                    k => k.defaulted(),
                };
                GArg::Type(Type::Num(k, unit.or_else(|| self.units.get(&p.id).copied())?))
            }
            GKind::Unit => GArg::Unit(*self.units.get(&p.id)?),
            GKind::Const => GArg::Len(*self.lens.get(&p.id)?),
        })
    }

    fn arguments(&self, params: &[GParam]) -> Option<Vec<GArg>> {
        params.iter().map(|p| self.argument(p)).collect()
    }

    /// The unit `u` with everything known filled in, and what is not.
    pub fn fill(&self, u: &Unit) -> Option<(Unit, Vec<(u32, i8)>)> {
        let mut known = u.without_params();
        let mut open = Vec::new();
        for (id, e) in u.params() {
            match self.units.get(&id) {
                Some(v) => known = known.try_mul(&v.try_pow(e as i32)?)?,
                None => open.push((id, e)),
            }
        }
        Some((known, open))
    }

    /// Learn from `pattern == have`; `false` if that has to wait until more is
    /// known.
    fn solve(&mut self, pattern: &Unit, have: &Unit) -> bool {
        let Some((known, open)) = self.fill(pattern) else { return true };
        let [(id, e)] = open[..] else { return open.is_empty() };
        let root = have.try_div(&known).and_then(|r| match e {
            1 => Some(r),
            2 => r.sqrt(),
            -1 => r.try_pow(-1),
            -2 => r.try_pow(-1)?.sqrt(),
            _ => None,
        });
        if let Some(u) = root {
            self.units.insert(id, u);
        }
        true
    }
}

fn size(t: &Type) -> usize {
    1 + match t {
        Type::Array(t, _) | Type::RingBuf(t, _) | Type::Option(t) => size(t),
        Type::Result(a, b) => size(a) + size(b),
        _ => 0,
    }
}

impl<'a> Checker<'a> {
    // ================================================================ declarations
    /// The parameters in `<..>`, after those of the enclosing type. Traits that
    /// they have to implement follow in `trait_bounds`.
    pub(crate) fn generic_params(&mut self, decls: &[ast::GenericParam], outer: &[GParam]) -> Vec<GParam> {
        let mut out = outer.to_vec();
        let saved = std::mem::take(&mut self.g.env);
        for p in &out {
            self.g.env.insert(p.name.name.clone(), p.itself());
        }
        for d in decls {
            let n = &d.name.name;
            self.ident_ok(n, d.name.span);
            let kind = match &d.kind {
                ast::GenericParamKind::Unit => GKind::Unit,
                ast::GenericParamKind::Const => GKind::Const,
                ast::GenericParamKind::Type { bounds } => {
                    let class =
                        bounds.iter().find(|b| b.module.is_none()).map(|b| (NumClass::from_name(&b.name.name), b));
                    GKind::Type(match class {
                        Some((Some(class), b)) => {
                            let what = format!("`{}`", b.name.name);
                            self.written_args(&[], &b.args, &what, b.span);
                            Some((class, b.unit.as_ref().map(|u| self.eval_unit(u).unwrap_or_default())))
                        }
                        _ => None,
                    })
                }
            };
            let clash = if n == "Self" && kind == GKind::Unit {
                Some("a built-in type")
            } else if self.g.env.contains_key(n) && n != "Self" {
                Some("another parameter")
            } else if kind == GKind::Unit && Unit::named(n).is_some() {
                Some("a unit")
            } else {
                None
            };
            if let Some(what) = clash {
                let msg = format!("the name `{}` is already used by {}", n, what);
                self.err(Diagnostic::error("E1002", d.name.span, msg));
            }
            let id = match kind {
                GKind::Type(Some((_, unit))) => symbols::declare_type(n, unit),
                GKind::Type(None) => symbols::declare_type(n, None),
                _ => symbols::declare(n),
            };
            let p = GParam { name: d.name.clone(), id, kind };
            self.g.env.entry(n.clone()).or_insert(p.itself());
            out.push(p);
        }
        self.g.env = saved;
        out
    }

    /// Parameters may not hide items: `T` means one thing in a module. Reported
    /// at `at`, or where the parameter is declared.
    pub(crate) fn param_names_free(&mut self, params: &[GParam], at: Option<Span>) {
        for p in params {
            let key = (self.cur, p.name.name.clone());
            let what = match p.kind {
                GKind::Unit => continue,
                _ if self.type_names.contains_key(&key) => "a type",
                _ if super::RESERVED_TYPES.contains(&p.name.name.as_str()) => "a built-in type",
                _ if self.module_alias(&key.1).is_some() => "an imported module",
                GKind::Const if self.const_names.contains_key(&key) || self.static_names.contains_key(&key) => {
                    "a constant or static"
                }
                _ => continue,
            };
            let msg = format!("the name `{}` is already used by {}", p.name.name, what);
            self.err(Diagnostic::error("E1002", at.unwrap_or(p.name.span), msg));
        }
    }

    pub(crate) fn declare_generic_struct(&mut self, s: &ast::StructDecl) {
        let g = self.g.structs.len();
        self.type_names.insert((self.cur, s.name.name.clone()), TypeName::Generic(g));
        let decl = Rc::new(s.clone());
        self.g.structs.push(GenStruct {
            module: self.cur,
            decl,
            params: Vec::new(),
            own: usize::MAX,
            broken: false,
            bad_bounds: false,
        });
    }

    pub(crate) fn struct_params(&mut self) {
        for g in 0..self.g.structs.len() {
            let decl = self.g.structs[g].decl.clone();
            self.cur = self.g.structs[g].module;
            self.g.structs[g].params = self.generic_params(&decl.generics, &[]);
        }
    }

    pub(crate) fn struct_bounds(&mut self) {
        for g in 0..self.g.structs.len() {
            let (decl, params) = (self.g.structs[g].decl.clone(), self.g.structs[g].params.clone());
            self.cur = self.g.structs[g].module;
            let errors = self.d.items.len();
            self.trait_bounds(&decl.generics, &params, 0);
            self.g.structs[g].bad_bounds = self.d.items.len() > errors;
        }
    }

    /// Check the fields of every generic struct, in terms of its parameters.
    pub(crate) fn define_generic_structs(&mut self) {
        for g in 0..self.g.structs.len() {
            self.cur = self.g.structs[g].module;
            let errors = self.d.items.len();
            let params = self.g.structs[g].params.clone();
            self.param_names_free(&params, None);
            let args: Vec<GArg> = params.iter().map(GParam::itself).collect();
            if let Type::Struct(i) = self.instantiate_struct(g, args, Span::DUMMY) {
                self.g.structs[g].own = i;
            }
            self.g.structs[g].broken |= self.d.items.len() > errors;
        }
    }

    /// The generic struct that struct `i` is an instance of.
    pub(crate) fn origin(&self, i: usize) -> Option<usize> {
        self.g.origin.get(&i).map(|o| o.0)
    }

    pub(crate) fn break_struct(&mut self, i: usize) {
        if let Some(g) = self.origin(i) {
            self.g.structs[g].broken = true;
        }
    }

    /// Register a generic function, or a method that is generic itself or
    /// belongs to a generic type.
    pub(crate) fn declare_generic_fn(&mut self, f: &ast::FnDecl, owner: Option<Owner>) -> usize {
        let errors = self.d.items.len();
        let (outer, bad) = match owner.as_ref().map(|o| o.tn) {
            Some(TypeName::Generic(g)) => (self.g.structs[g].params.clone(), self.g.structs[g].bad_bounds),
            Some(TypeName::Trait(i)) => (self.g.traits[i].params.clone(), self.g.traits[i].broken),
            _ => (Vec::new(), false),
        };
        let params = self.generic_params(&f.generics, &outer);
        self.trait_bounds(&f.generics, &params, outer.len());
        self.param_names_free(&params[outer.len()..], None);
        for a in &f.attrs {
            if a.name.name == "task" || a.name.name == "isr" {
                let what = if matches!(owner, Some(Owner { tn: TypeName::Trait(_), .. })) {
                    "function of a trait"
                } else {
                    "generic function"
                };
                let msg = format!("a {} cannot be a `@{}`", what, a.name.name);
                self.err(
                    Diagnostic::error("E4006", a.span, msg)
                        .help("write an ordinary function that calls it with the types you need"),
                );
            }
        }
        if let Some(a) = f.attrs.iter().find(|a| a.name.name == "test" && f.is_test_case()) {
            self.err(
                Diagnostic::error("E0102", a.span, "a generic function without parameters cannot be `@test`")
                    .note("nothing says for which types it should run"),
            );
        }
        let mut f = f.clone();
        f.attrs.retain(|a| a.name.name != "task" && a.name.name != "isr");
        let f = &f;
        let args: Vec<GArg> = params.iter().map(GParam::itself).collect();
        let names = self.fn_env(&owner, &params, &args, f.name.span);
        let saved = std::mem::replace(&mut self.g.env, names);
        let mut sig = self.fn_sig(&f.name, &f.params, f.ret.as_ref(), &f.attrs, false, f.span);
        sig.contracts = self.contracts(&f.states, &sig);
        self.g.env = saved;
        sig.name = self.instance_name(&f.name.name, &owner, self.cur, &args);
        let broken = bad || self.d.items.len() > errors;
        self.g.fns.push(GenFn {
            module: self.cur,
            public: f.public,
            has_self: f.has_self,
            decl: Rc::new(f.clone()),
            owner,
            params,
            sig,
            broken,
        });
        self.g.fns.len() - 1
    }

    /// Whether `impl Name<..>` repeats the parameters of the type.
    pub(crate) fn impl_params_match(&mut self, g: usize, imp: &ast::ImplDecl) -> bool {
        let params = &self.g.structs[g].params;
        let same = params.len() == imp.args.len()
            && params.iter().zip(&imp.args).all(|(p, a)| match a {
                ast::GenericArg::Type(ast::TypeExpr {
                    kind: ast::TypeExprKind::Named { module: None, name, args, unit: None },
                    ..
                }) => p.kind != GKind::Unit && args.is_empty() && name.name == p.name.name,
                ast::GenericArg::Unit(u) => {
                    p.kind == GKind::Unit && matches!(&u.kind, ast::UnitExprKind::Name(n) if *n == p.name.name)
                }
                _ => false,
            });
        if !same {
            let list = params.iter().map(GParam::show).collect::<Vec<_>>().join(", ");
            let msg = format!("an `impl` block must repeat the parameters of `{}`", imp.target.name);
            self.err(
                Diagnostic::error("E1003", imp.target.span, msg)
                    .help(format!("write `impl {}<{}> {{ .. }}`", imp.target.name, list)),
            );
        }
        same
    }

    /// Check every generic function in terms of its parameters.
    pub(crate) fn check_definitions(&mut self) {
        self.g.definitions = true;
        let first = self.p.fns.len();
        for i in 0..self.g.fns.len() {
            let g = &self.g.fns[i];
            if g.broken {
                continue;
            }
            let (decl, sig, owner, params) = (g.decl.clone(), g.sig.clone(), g.owner.clone(), g.params.clone());
            let Some(body) = &decl.body else { continue };
            let args: Vec<GArg> = params.iter().map(GParam::itself).collect();
            self.cur = g.module;
            self.g.env = self.fn_env(&owner, &params, &args, decl.name.span);
            let errors = self.d.items.len();
            self.p.fns.push(sig);
            self.check_body(self.p.fns.len() - 1, body);
            self.g.fns[i].broken = self.d.items.len() > errors;
        }
        // only the messages were wanted
        self.p.fns.truncate(first);
        self.g.fn_index.clear();
        self.g.env.clear();
        self.g.definitions = false;
    }

    /// Check the bodies of all instances, and of those that they need.
    pub(crate) fn check_instances(&mut self) {
        while let Some(job) = self.g.jobs.pop_front() {
            let g = &self.g.fns[job.gf];
            if g.broken {
                continue;
            }
            let (decl, owner, params) = (g.decl.clone(), g.owner.clone(), g.params.clone());
            let Some(body) = &decl.body else { continue };
            self.cur = g.module;
            self.g.depth = job.depth;
            self.g.env = self.fn_env(&owner, &params, &job.args, decl.name.span);
            let f = &self.p.fns[job.fid];
            self.g.current = f.instance_of.map(|sp| (f.name.clone(), sp));
            self.check_body(job.fid, body);
        }
        self.g.env.clear();
        self.g.current = None;
        self.g.depth = 0;
    }

    // ================================================================ instances
    /// Whether a type mentions a parameter of a generic item.
    pub(crate) fn is_open(&self, t: &Type) -> bool {
        match t {
            Type::Param(_) | Type::Num(NumKind::Param(..), _) => true,
            Type::Num(_, u) => u.has_params(),
            Type::Array(t, n) | Type::RingBuf(t, n) => symbols::length_param(*n).is_some() || self.is_open(t),
            Type::Option(t) => self.is_open(t),
            Type::Result(a, b) => self.is_open(a) || self.is_open(b),
            Type::Struct(i) => self.p.structs[*i].generic,
            _ => false,
        }
    }

    fn show_arg(&self, a: &GArg) -> String {
        match a {
            GArg::Type(t) => self.ts(t),
            GArg::Unit(u) => format!("[{}]", u),
            GArg::Len(n) => symbols::show_length(*n),
        }
    }

    pub(crate) fn show_args(&self, args: &[GArg]) -> String {
        if args.is_empty() {
            return String::new();
        }
        let s = args.iter().map(|a| self.show_arg(a)).collect::<Vec<_>>().join(", ");
        // names of nested instances contain one another
        if s.len() > 200 {
            let start: String = s.chars().take(60).collect();
            return format!("<{}..>", start);
        }
        format!("<{}>", s)
    }

    /// The full name of an instance of a function of module `m`.
    fn instance_name(&self, name: &str, owner: &Option<Owner>, m: usize, args: &[GArg]) -> String {
        let Some(o) = owner else { return self.qual_in(m, &format!("{}{}", name, self.show_args(args))) };
        let (outer, own) = args.split_at(o.n);
        let tr = match o.tn {
            TypeName::Trait(tr) => Some(tr),
            _ => o.of,
        };
        match (tr, self.owner_type(o, args)) {
            (Some(tr), Some(t)) => format!("{}{}", self.trait_fn_name(tr, &t, name), self.show_args(own)),
            _ => self.qual_in(m, &format!("{}{}::{}{}", o.name, self.show_args(outer), name, self.show_args(own))),
        }
    }

    /// What `Self` is in an instance of a function of `o`.
    fn owner_type(&self, o: &Owner, args: &[GArg]) -> Option<Type> {
        match (o.tn, args[..o.n].last()) {
            (TypeName::Trait(_), Some(GArg::Type(t))) => Some(t.clone()),
            (TypeName::Generic(g), _) => self.g.struct_index.get(&(g, args[..o.n].to_vec())).map(|&i| Type::Struct(i)),
            (tn, _) => Some(tn.to_type()),
        }
    }

    /// What names stand for in an instance of a function.
    fn fn_env(&mut self, owner: &Option<Owner>, params: &[GParam], args: &[GArg], sp: Span) -> HashMap<String, GArg> {
        let mut out: HashMap<String, GArg> =
            params.iter().map(|p| p.name.name.clone()).zip(args.iter().cloned()).collect();
        if let Some(o) = owner {
            if let TypeName::Generic(g) = o.tn {
                self.instantiate_struct(g, args[..o.n].to_vec(), sp);
            }
            let t = self.owner_type(o, args).unwrap_or(Type::Error);
            out.insert("Self".to_string(), GArg::Type(t));
        }
        out
    }

    /// Whether one more instance is too many: `depth` instances led to it, and
    /// there are `count` already. Reports it.
    fn endless(&mut self, name: &str, args: &[GArg], depth: usize, count: usize, span: Span) -> bool {
        let too_big = args.iter().any(|a| matches!(a, GArg::Type(t) if size(t) > MAX_ARG_SIZE));
        let e = if depth >= MAX_DEPTH || too_big {
            Diagnostic::error("E2020", span, format!("`{}` needs an instance for ever larger arguments", name))
                .note(format!("instances may lead to one another at most {} levels deep", MAX_DEPTH))
                .help("a generic item can only use itself with the same or simpler arguments")
        } else if count >= MAX_INSTANCES {
            if std::mem::replace(&mut self.g.full, true) {
                return true; // reported once for the program
            }
            Diagnostic::error("E2020", span, format!("the program needs more than {} generic instances", MAX_INSTANCES))
                .note("each use of a generic item with new arguments makes one, and so do the uses inside it")
        } else {
            return false;
        };
        self.err(e);
        true
    }

    fn instantiate_struct(&mut self, g: usize, args: Vec<GArg>, sp: Span) -> Type {
        if args.iter().any(|a| matches!(a, GArg::Type(t) if has_error(t))) {
            return Type::Error;
        }
        let key = (g, args);
        if let Some(&i) = self.g.struct_index.get(&key) {
            return Type::Struct(i);
        }
        if self.g.structs[g].broken {
            return Type::Error;
        }
        let args = key.1.clone();
        let decl = self.g.structs[g].decl.clone();
        let (depth, count) = (self.g.struct_depth, self.g.struct_index.len());
        if self.endless(&decl.name.name, &args, depth, count, decl.name.span) {
            self.g.structs[g].broken = true;
            return Type::Error;
        }
        let open = args.iter().any(|a| match a {
            GArg::Type(t) => self.is_open(t),
            GArg::Unit(u) => u.has_params(),
            GArg::Len(n) => symbols::length_param(*n).is_some(),
        });
        let module = self.g.structs[g].module;
        let name = self.qual_in(module, &format!("{}{}", decl.name.name, self.show_args(&args)));
        let i = self.p.structs.len();
        self.p.structs.push(StructDef { name: name.clone(), fields: Vec::new(), span: decl.name.span, generic: open });
        self.g.struct_index.insert(key, i);
        let names = self.g.structs[g].params.iter().map(|p| p.name.name.clone());
        let e = names.zip(args.iter().cloned()).collect();
        self.g.origin.insert(i, (g, args));
        // the first instance is the definition itself
        let current = if self.g.structs[g].own == usize::MAX && sp == Span::DUMMY { None } else { Some((name, sp)) };
        let saved_env = std::mem::replace(&mut self.g.env, e);
        let saved_cur = std::mem::replace(&mut self.cur, module);
        let saved = std::mem::replace(&mut self.g.current, current);
        self.g.struct_depth += 1;
        let fields = self.fields_of(&decl);
        self.g.struct_depth -= 1;
        self.p.structs[i].fields = fields;
        self.g.current = saved;
        self.cur = saved_cur;
        self.g.env = saved_env;
        Type::Struct(i)
    }

    /// The function `gf` for these arguments; `None` after an error.
    pub(crate) fn instantiate_fn(&mut self, gf: usize, args: Vec<GArg>, sp: Span) -> Option<usize> {
        if self.g.fns[gf].broken || args.iter().any(|a| matches!(a, GArg::Type(t) if has_error(t))) {
            return None;
        }
        let key = (gf, args);
        if let Some(&fid) = self.g.fn_index.get(&key) {
            return Some(fid);
        }
        if let Some(found) = self.implemented(gf, &key.1, sp) {
            return found;
        }
        let args = key.1.clone();
        let decl = self.g.fns[gf].decl.clone();
        if self.endless(&decl.name.name, &args, self.g.depth, self.g.fn_index.len(), decl.name.span) {
            self.g.fns[gf].broken = true;
            return None;
        }
        let g = &self.g.fns[gf];
        let (module, owner, params) = (g.module, g.owner.clone(), g.params.clone());
        let e = self.fn_env(&owner, &params, &args, sp);
        let name = self.instance_name(&decl.name.name, &owner, module, &args);
        let saved_cur = std::mem::replace(&mut self.cur, module);
        let saved_env = std::mem::replace(&mut self.g.env, e);
        let saved = self.g.current.replace((name.clone(), sp));
        let mut def = self.fn_sig(&decl.name, &decl.params, decl.ret.as_ref(), &decl.attrs, false, decl.span);
        def.name = name;
        def.contracts = self.contracts(&decl.states, &def);
        def.instance_of = Some(sp);
        self.g.current = saved;
        self.g.env = saved_env;
        self.cur = saved_cur;
        let fid = self.p.fns.len();
        self.p.fns.push(def);
        self.g.fn_index.insert(key, fid);
        if !self.g.definitions {
            self.g.jobs.push_back(Job { fid, gf, args, depth: self.g.depth + 1 });
        }
        Some(fid)
    }

    // ================================================================ arguments
    /// Evaluate the arguments written in `<..>`.
    pub(crate) fn written_args(
        &mut self,
        params: &[GParam],
        args: &[ast::GenericArg],
        what: &str,
        span: Span,
    ) -> Option<Vec<GArg>> {
        if args.len() != params.len() && params.is_empty() {
            self.err(Diagnostic::error("E1003", span, format!("{} takes no generic arguments", what)));
            return None;
        }
        if args.len() != params.len() {
            let list = params.iter().map(GParam::show).collect::<Vec<_>>().join(", ");
            let n = params.len();
            let msg = format!("{} expects {} generic argument{}", what, n, if n == 1 { "" } else { "s" });
            self.err(Diagnostic::error("E1003", span, msg).note(format!("its parameters are `<{}>`", list)));
            return None;
        }
        let mut out = Vec::new();
        let mut ok = true;
        for (p, a) in params.iter().zip(args) {
            let v = match (p.kind, a) {
                (GKind::Type(_), ast::GenericArg::Type(t)) => {
                    let t = self.resolve_type(t);
                    ok &= !has_error(&t);
                    Some(GArg::Type(t))
                }
                (GKind::Unit, ast::GenericArg::Unit(u)) => self.eval_unit(u).map(GArg::Unit),
                (GKind::Const, ast::GenericArg::Type(_) | ast::GenericArg::Int(..)) => {
                    self.generic_size(a).map(GArg::Len)
                }
                _ => {
                    let msg = match p.kind {
                        GKind::Type(_) => format!("`{}` is a type parameter", p.name.name),
                        GKind::Unit => format!("`{}` is a unit parameter", p.name.name),
                        GKind::Const => format!("`{}` is a `const` parameter", p.name.name),
                    };
                    let help = match p.kind {
                        GKind::Type(_) => "write a type, e.g. `f32[m]`",
                        GKind::Unit => "write a unit in brackets, e.g. `[m/s]`",
                        GKind::Const => "write a number or an integer constant",
                    };
                    self.err(Diagnostic::error("E1003", a.span(), msg).help(help));
                    None
                }
            };
            ok &= v.is_some();
            out.extend(v);
        }
        (ok && self.args_allowed(params, &out, what, span)).then_some(out)
    }

    /// Whether some arguments could turn the pattern into the type `have`, as
    /// far as its outermost part tells.
    fn same_shape(&self, pattern: &Type, have: &Type) -> bool {
        match (pattern, have) {
            (Type::Param(_) | Type::Error, _) | (_, Type::Error | Type::Never) => true,
            (Type::Struct(i), Type::Struct(j)) => {
                self.origin(*i).is_some() && self.origin(*i) == self.origin(*j) || i == j
            }
            _ => std::mem::discriminant(pattern) == std::mem::discriminant(have),
        }
    }

    /// Whether the arguments satisfy the bounds of the parameters.
    pub(crate) fn args_allowed(&mut self, params: &[GParam], args: &[GArg], what: &str, span: Span) -> bool {
        for (p, a) in params.iter().zip(args) {
            let (GKind::Type(bound), GArg::Type(t)) = (p.kind, a) else { continue };
            let Some(need) = unmet(bound, t) else { continue };
            let msg = format!("`{}` cannot be the `{}` of {}, which must be {}", self.ts(t), p.name.name, what, need);
            let mut d = Diagnostic::error("E2019", span, msg).secondary(p.name.span, "declared here");
            if let (Type::Param(id) | Type::Num(NumKind::Param(id, _), _), Some((c, _))) = (t, bound) {
                d = d.help(format!("give the caller's parameter this bound: `{}: {}`", symbols::name(*id), c.name()));
            }
            self.err(d);
            return false;
        }
        if let Some(mut list) = self.g.later.take() {
            // the traits in the bounds may not be known yet
            list.push(Later::new(params, args, what, span, &self.g));
            self.g.later = Some(list);
            return true;
        }
        !params.iter().any(|p| self.g.bounds.contains_key(&p.id)) || self.traits_allowed(params, args, what, span)
    }

    /// The type `Name<args>`.
    pub(crate) fn generic_type(&mut self, g: usize, args: &[ast::GenericArg], span: Span) -> Type {
        let params = self.g.structs[g].params.clone();
        let what = format!("`{}`", self.g.structs[g].decl.name.name);
        match self.written_args(&params, args, &what, span) {
            Some(args) => self.instantiate_struct(g, args, span),
            None => Type::Error,
        }
    }

    // ================================================================ inference
    /// Learn about the parameters in `pattern` from the type of a value;
    /// `false` if a unit has to wait.
    fn learn(&self, pattern: &Type, have: &Type, known: &mut Known) -> bool {
        match (pattern, have) {
            (_, Type::Error | Type::Never) => true,
            (Type::Param(id), t) => {
                let t = match known.types.get(id) {
                    Some(old) => self.join_ty(old, t).unwrap_or(old.clone()),
                    None => t.clone(),
                };
                known.types.insert(*id, t);
                true
            }
            (Type::Num(pk, pu), Type::Num(k, u)) => {
                if let NumKind::Param(id, _) = pk {
                    let old = known.kinds.get(id).copied();
                    known.kinds.insert(*id, old.map_or(*k, |o| join_kind(o, *k).unwrap_or(o)));
                }
                known.solve(pu, u)
            }
            (Type::Array(p, n), Type::Array(t, m)) | (Type::RingBuf(p, n), Type::RingBuf(t, m)) => {
                self.learn_len(*n, *m, known);
                self.learn(p, t, known)
            }
            (Type::Option(p), Type::Option(t)) => self.learn(p, t, known),
            (Type::Result(p, q), Type::Result(t, u)) => self.learn(p, t, known) & self.learn(q, u, known),
            (Type::Struct(i), Type::Struct(j)) => match (self.g.origin.get(i), self.g.origin.get(j)) {
                (Some((g, ps)), Some((h, ts))) if g == h => self.learn_args(ps, ts, known),
                _ => true,
            },
            _ => true,
        }
    }

    pub(crate) fn learn_args(&self, pattern: &[GArg], have: &[GArg], known: &mut Known) -> bool {
        pattern.iter().zip(have).fold(true, |done, (p, t)| {
            done & match (p, t) {
                (GArg::Type(p), GArg::Type(t)) => self.learn(p, t, known),
                (GArg::Unit(p), GArg::Unit(t)) => known.solve(p, t),
                (GArg::Len(p), GArg::Len(t)) => {
                    self.learn_len(*p, *t, known);
                    true
                }
                _ => true,
            }
        })
    }

    fn learn_len(&self, pattern: u64, have: u64, known: &mut Known) {
        if let Some(id) = symbols::length_param(pattern) {
            known.lens.entry(id).or_insert(have);
        }
    }

    /// `pattern` with its parameters filled in, once all of them are known.
    pub(crate) fn filled(&mut self, pattern: &Type, known: &Known, sp: Span) -> Option<Type> {
        let len = |n: u64| symbols::length_param(n).map_or(Some(n), |id| known.lens.get(&id).copied());
        Some(match pattern {
            Type::Param(id) => known.types.get(id).filter(|t| !t.is_soft())?.clone(),
            Type::Num(k, u) => {
                let k = match k {
                    NumKind::Param(id, _) => *known.kinds.get(id).filter(|k| !k.is_soft())?,
                    k => *k,
                };
                let (u, open) = known.fill(u)?;
                if !open.is_empty() {
                    return None;
                }
                Type::Num(k, u)
            }
            Type::Array(t, n) => Type::Array(Box::new(self.filled(t, known, sp)?), len(*n)?),
            Type::RingBuf(t, n) => Type::RingBuf(Box::new(self.filled(t, known, sp)?), len(*n)?),
            Type::Option(t) => Type::Option(Box::new(self.filled(t, known, sp)?)),
            Type::Result(a, b) => {
                Type::Result(Box::new(self.filled(a, known, sp)?), Box::new(self.filled(b, known, sp)?))
            }
            Type::Struct(i) => {
                let Some((g, args)) = self.g.origin.get(i).cloned() else { return Some(pattern.clone()) };
                let out = self.fill_args(&args, known, sp)?;
                let fits = self.g.structs[g].params.iter().zip(&out).all(|(p, a)| match (p.kind, a) {
                    (GKind::Type(b), GArg::Type(t)) => unmet(b, t).is_none(),
                    _ => true,
                });
                if !fits {
                    return None;
                }
                self.instantiate_struct(g, out, sp)
            }
            t => t.clone(),
        })
    }

    /// Arguments with the parameters in them filled in, once all are known.
    pub(crate) fn fill_args(&mut self, args: &[GArg], known: &Known, sp: Span) -> Option<Vec<GArg>> {
        let mut out = Vec::new();
        for a in args {
            out.push(match a {
                GArg::Type(t) => GArg::Type(self.filled(t, known, sp)?),
                GArg::Unit(u) => match known.fill(u)? {
                    (u, open) if open.is_empty() => GArg::Unit(u),
                    _ => return None,
                },
                GArg::Len(n) => match symbols::length_param(*n) {
                    Some(id) => GArg::Len(*known.lens.get(&id)?),
                    None => GArg::Len(*n),
                },
            });
        }
        Some(out)
    }

    fn mentioned_in(&self, args: &[GArg], out: &mut HashSet<u32>) {
        for a in args {
            match a {
                GArg::Type(t) => self.mentioned(t, out),
                GArg::Unit(u) => out.extend(u.params().map(|p| p.0)),
                GArg::Len(n) => out.extend(symbols::length_param(*n)),
            }
        }
    }

    /// The parameters that `t` mentions.
    fn mentioned(&self, t: &Type, out: &mut HashSet<u32>) {
        match t {
            Type::Param(id) => {
                out.insert(*id);
            }
            Type::Num(k, u) => {
                if let NumKind::Param(id, _) = k {
                    out.insert(*id);
                }
                out.extend(u.params().map(|p| p.0));
            }
            Type::Array(t, n) | Type::RingBuf(t, n) => {
                out.extend(symbols::length_param(*n));
                self.mentioned(t, out);
            }
            Type::Option(t) => self.mentioned(t, out),
            Type::Result(a, b) => {
                self.mentioned(a, out);
                self.mentioned(b, out);
            }
            Type::Struct(i) => {
                if let Some((_, args)) = self.g.origin.get(i) {
                    self.mentioned_in(args, out);
                }
            }
            _ => {}
        }
    }

    /// Find the arguments for `params` from the values passed for `patterns`
    /// and, failing that, from the type expected of the result. Also returns
    /// the checked values.
    #[allow(clippy::too_many_arguments)]
    fn infer(
        &mut self,
        params: &[GParam],
        mut known: Known,
        patterns: &[(Type, &ast::Expr)],
        result: &Type,
        expected: Option<&Type>,
        what: &str,
        help: &str,
        sp: Span,
    ) -> (Option<Vec<GArg>>, Vec<Expr>) {
        // a statement expects nothing of its value
        let expected = expected.filter(|t| **t != Type::Void);
        let mut wanted = known.clone();
        if let Some(t) = expected {
            self.learn(result, t, &mut wanted);
            self.learn_traits(params, &mut wanted, sp);
        }
        self.learn_traits(params, &mut known, sp);
        // no value says anything about these
        let mut seen = HashSet::new();
        patterns.iter().for_each(|(p, _)| self.mentioned(p, &mut seen));
        params
            .iter()
            .filter_map(|p| self.g.bounds.get(&p.id))
            .flatten()
            .for_each(|b| self.mentioned_in(&b.1, &mut seen));
        for p in params.iter().filter(|p| !seen.contains(&p.id)) {
            if let Some(a) = wanted.argument(p) {
                known.learn(p, &a);
            }
        }
        // first the values whose type is clear, which may help with the others
        let mut order: Vec<usize> = (0..patterns.len()).collect();
        order.sort_by_key(|i| vagueness(patterns[*i].1));
        let mut values: Vec<Expr> = patterns.iter().map(|(_, e)| error_expr(e.span)).collect();
        for i in order {
            let (pattern, e) = &patterns[i];
            let mut hint = self.filled(pattern, &known, sp).or_else(|| self.filled(pattern, &wanted, sp));
            if hint.is_none() && vagueness(e) == 2 {
                hint = self.filled(pattern, &known.guess(pattern, e), sp);
            }
            let v = self.expr(e, hint.as_ref());
            self.learn(pattern, &v.ty, &mut known);
            self.learn_traits(params, &mut known, sp);
            values[i] = v;
        }
        // units that had to wait; each round settles at least one
        for _ in 0..params.len() {
            let mut done = true;
            for ((pattern, _), v) in patterns.iter().zip(&values) {
                done &= self.learn(pattern, &v.ty, &mut known);
            }
            if done {
                break;
            }
        }
        if let Some(t) = expected {
            self.learn(result, t, &mut known);
            self.learn_traits(params, &mut known, sp);
        }
        if values.iter().any(|v| has_error(&v.ty)) || expected.is_some_and(has_error) {
            return (None, values);
        }
        for ((pattern, _), v) in patterns.iter().zip(&values) {
            let Some((id, t)) = misfit(pattern, &v.ty) else { continue };
            let p = params.iter().find(|p| p.id == id && known.argument(p).is_none()).cloned();
            if p.is_some_and(|p| !self.args_allowed(&[p], &[GArg::Type(t)], what, v.span)) {
                return (None, values);
            }
        }
        let args = match known.arguments(params) {
            Some(a) => self.args_allowed(params, &a, what, sp).then_some(a),
            None => {
                let odd = patterns.iter().zip(&values).find(|((p, _), v)| !self.same_shape(p, &v.ty));
                if let Some(((pattern, _), v)) = odd {
                    let msg = format!("mismatched types: expected `{}`, found `{}`", self.ts(pattern), self.ts(&v.ty));
                    self.err(Diagnostic::error("E2001", v.span, msg));
                    return (None, values);
                }
                // a type without the trait does not settle the arguments of it
                let (ps, found): (Vec<GParam>, Vec<GArg>) =
                    params.iter().filter_map(|p| Some((p.clone(), known.argument(p)?))).unzip();
                if !self.traits_allowed(&ps, &found, what, sp) {
                    return (None, values);
                }
                let open: Vec<&GParam> = params.iter().filter(|p| known.argument(p).is_none()).collect();
                let mut follow = HashSet::new();
                for b in open.iter().filter_map(|p| self.g.bounds.get(&p.id)).flatten() {
                    self.mentioned_in(&b.1, &mut follow);
                }
                let open: Vec<String> =
                    open.iter().filter(|p| !follow.contains(&p.id)).map(|p| format!("`{}`", p.show())).collect();
                let msg = format!("cannot infer {} of {}", open.join(" and "), what);
                self.err(Diagnostic::error("E2008", sp, msg).help(help));
                None
            }
        };
        (args, values)
    }

    /// Report `::<..>` after the name of something that is not generic.
    pub(crate) fn no_generic_args(&mut self, name: &str, given: Option<&ast::PathArgs>) {
        if let Some(a) = given {
            self.err(Diagnostic::error("E1003", a.span, format!("`{}` takes no generic arguments", name)));
        }
    }

    /// Call generic function `gf`. As for `call_checked`, `recv` fills `self`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn call_generic(
        &mut self,
        gf: usize,
        name: &str,
        given: Given,
        recv: Option<Arg>,
        args: &[ast::CallArg],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let g = &self.g.fns[gf];
        let (params, sig) = (g.params.clone(), g.sig.params.clone());
        let (ret, broken, at) = (g.sig.ret.clone(), g.broken, g.sig.name_span);
        let outer = g.owner.as_ref().map_or(0, |o| o.n);
        let in_trait = matches!(g.owner, Some(Owner { tn: TypeName::Trait(_), .. }));
        let mut known = Known::default();
        let mut ok = true;
        match &given.on {
            Some(t) if in_trait => known.fix(&params[outer - 1..outer], &[GArg::Type(t.clone())]),
            Some(Type::Struct(i)) => {
                let args = self.g.origin.get(i).map(|o| o.1.clone()).unwrap_or_default();
                known.fix(&params[..outer], &args);
            }
            _ => {}
        }
        for (given, ps) in [(given.of_type, &params[..outer]), (given.own, &params[outer..])] {
            let Some(a) = given else { continue };
            if in_trait && ps.len() == outer {
                let msg = format!("the arguments of the trait in `{}` are not written here", name);
                self.err(Diagnostic::error("E1003", a.span, msg).note("they follow from the type that implements it"));
                ok = false;
                continue;
            }
            if ps.is_empty() {
                self.no_generic_args(name, given);
                ok = false;
                continue;
            }
            match self.written_args(ps, &a.args, &format!("`{}`", name), a.span) {
                Some(v) => known.fix(ps, &v),
                None => ok = false,
            }
        }
        let skip = usize::from(recv.is_some());
        if !self.arg_count(recv.is_some(), name, args.len(), sig.len() - skip, at, sp) {
            ok = false;
        }
        if !ok || broken {
            for a in args {
                self.expr(&a.expr, None);
            }
            return error_expr(sp);
        }
        if let Some(r) = &recv {
            self.learn(&sig[0].ty, &r.expr.ty, &mut known);
        }
        let patterns: Vec<(Type, &ast::Expr)> =
            sig[skip..].iter().zip(args).map(|(p, a)| (p.ty.clone(), &a.expr)).collect();
        let list = |ps: &[GParam]| match ps {
            [] => String::new(),
            ps => format!("::<{}>", ps.iter().map(GParam::show).collect::<Vec<_>>().join(", ")),
        };
        let explicit = match name.rsplit_once("::") {
            Some((t, f)) if recv.is_none() => {
                format!("{}{}::{}{}(..)", t, list(&params[..outer]), f, list(&params[outer..]))
            }
            _ => format!("{}{}(..)", name.rsplit("::").next().unwrap(), list(&params[outer..])),
        };
        let what = format!("`{}`", name);
        let help = if in_trait && known.type_of(params[outer - 1].id).is_none() {
            format!("call it on the type that implements the trait: `Type::{}(..)`", name.rsplit("::").next().unwrap())
        } else {
            or_write(&explicit)
        };
        let (gargs, values) = self.infer(&params, known, &patterns, &ret, expected, &what, &help, sp);
        let Some(fid) = gargs.and_then(|a| self.instantiate_fn(gf, a, sp)) else { return error_expr(sp) };
        let f = &self.p.fns[fid];
        debug_assert!(recv.as_ref().is_none_or(|r| has_error(&r.expr.ty) || r.expr.ty == f.params[0].ty));
        let shown = f.name.clone();
        self.call_checked(fid, &shown, recv, args, Some(values), sp)
    }

    /// The struct of a literal `Name { .. }` of generic struct `g`, and the
    /// checked values of the fields that exist.
    pub(crate) fn infer_struct(
        &mut self,
        g: usize,
        name: &str,
        given: Option<&ast::PathArgs>,
        fields: &[(ast::Ident, ast::Expr)],
        expected: Option<&Type>,
        sp: Span,
    ) -> (Option<usize>, Vec<Option<Expr>>) {
        let what = format!("`{}`", name);
        let params = self.g.structs[g].params.clone();
        let own = self.g.structs[g].own;
        let none = vec![None; fields.len()];
        if let Some(a) = given {
            let t = self.generic_type(g, &a.args, a.span);
            return (if let Type::Struct(i) = t { Some(i) } else { None }, none);
        }
        if self.g.structs[g].broken || own == usize::MAX {
            return (None, none);
        }
        let decl = self.p.structs[own].fields.clone();
        let mut patterns = Vec::new();
        let mut known_field = Vec::new();
        for (n, e) in fields {
            let f = decl.iter().find(|(m, _)| *m == n.name);
            known_field.push(f.is_some());
            if let Some((_, t)) = f {
                patterns.push((t.clone(), e));
            }
        }
        let complete = decl.iter().all(|(n, _)| fields.iter().any(|(f, _)| f.name == *n));
        let errors = self.d.items.len();
        let list = params.iter().map(GParam::show).collect::<Vec<_>>().join(", ");
        let help = or_write(&format!("{}::<{}> {{ .. }}", name, list));
        let result = Type::Struct(own);
        let (args, values) = self.infer(&params, Known::default(), &patterns, &result, expected, &what, &help, sp);
        if args.is_none() && !complete {
            // the missing field is the cause
            let new = self.d.items.split_off(errors);
            self.d.items.extend(new.into_iter().filter(|d| d.code != "E2008" || d.span != sp));
        }
        let mut values = values.into_iter();
        let values = known_field.iter().map(|k| if *k { values.next() } else { None }).collect();
        let i = args.and_then(|a| match self.instantiate_struct(g, a, sp) {
            Type::Struct(i) => Some(i),
            _ => None,
        });
        (i, values)
    }

    /// Look up a generic method of `tn`, checking visibility.
    pub(crate) fn generic_method_in(&mut self, tn: TypeName, name: &ast::Ident) -> Option<usize> {
        let gf = self.g.methods.get(&(tn, name.name.clone())).copied()?;
        let g = &self.g.fns[gf];
        let (m, public) = (g.module, g.public);
        if !matches!(tn, TypeName::Trait(_)) {
            self.check_visible(m, public, "method", name);
        }
        self.note(name.span, self.g.fns[gf].sig.name_span, None);
        Some(gf)
    }

    /// The fields of generic struct `g`, in terms of its parameters.
    pub(crate) fn generic_fields(&self, g: usize) -> Vec<(String, Type)> {
        self.p.structs.get(self.g.structs[g].own).map(|s| s.fields.clone()).unwrap_or_default()
    }

    /// What the name of a parameter stands for.
    pub(crate) fn param(&self, name: &str) -> Option<&GArg> {
        self.g.env.get(name)
    }
}

fn or_write(explicit: &str) -> String {
    format!("annotate the result with its type, or write the arguments: `{}`", explicit)
}

/// Every parameter, with its argument.
pub(crate) fn known_of(params: &[GParam], args: &[GArg]) -> Known {
    let mut known = Known::default();
    params.iter().zip(args).for_each(|(p, a)| known.learn(p, a));
    known
}

/// A value where the pattern wants a number of the type of a parameter.
fn misfit(pattern: &Type, have: &Type) -> Option<(u32, Type)> {
    match (pattern, have) {
        (_, Type::Error | Type::Never) | (Type::Num(..), Type::Num(..)) => None,
        (Type::Num(NumKind::Param(id, _), _), t) => Some((*id, t.clone())),
        (Type::Array(a, _), Type::Array(b, _)) | (Type::RingBuf(a, _), Type::RingBuf(b, _)) => misfit(a, b),
        (Type::Option(a), Type::Option(b)) => misfit(a, b),
        (Type::Result(a, x), Type::Result(b, y)) => misfit(a, b).or_else(|| misfit(x, y)),
        _ => None,
    }
}

/// How much `e` depends on what is expected: 0 not at all, 1 perhaps (a call
/// of a generic function), 2 surely (`None`).
fn vagueness(e: &ast::Expr) -> u8 {
    match &e.kind {
        ast::ExprKind::Path(p) => 2 * u8::from(p.len() == 1 && p[0].name == "None"),
        ast::ExprKind::Call(f, args) => match &f.kind {
            ast::ExprKind::Path(p) => match p[p.len() - 1].name.as_str() {
                "Ok" | "Err" => 2,
                "new" if p[0].name == "RingBuf" => 2,
                "Some" => args.iter().map(|a| vagueness(&a.expr)).max().unwrap_or(0),
                _ => 1,
            },
            _ => 1,
        },
        ast::ExprKind::StructLit(_, _, fields) => fields.iter().map(|(_, e)| vagueness(e)).max().unwrap_or(0),
        ast::ExprKind::ArrayLit(xs) => xs.iter().map(vagueness).max().unwrap_or(2),
        ast::ExprKind::ArrayRepeat(x, _) => vagueness(x),
        _ => 0,
    }
}

/// What a type argument would have to be, if it breaks the bound.
fn unmet(bound: Option<(NumClass, Option<Unit>)>, t: &Type) -> Option<String> {
    Some(match (bound, t) {
        _ if has_error(t) => return None,
        (_, Type::Void | Type::Str | Type::Never) => "a type that can be stored".to_string(),
        (None, _) => return None,
        (Some((c, None)), Type::Num(k, _)) if c.contains(*k) => return None,
        (Some((c, Some(u))), Type::Num(k, v)) if c.contains(*k) && u == *v => return None,
        (Some((c, None)), _) => format!("`{}`", c.name()),
        (Some((c, Some(u))), _) => format!("`{}[{}]`", c.name(), u),
    })
}

pub(crate) fn has_error(t: &Type) -> bool {
    match t {
        Type::Error => true,
        Type::Array(t, _) | Type::RingBuf(t, _) | Type::Option(t) => has_error(t),
        Type::Result(a, b) => has_error(a) || has_error(b),
        _ => false,
    }
}

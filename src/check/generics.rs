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
use super::{join_kind, suggest, Checker, TypeName};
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
    fn itself(&self) -> GArg {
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
    params: Vec<GParam>,
    /// The instance whose arguments are the parameters themselves.
    own: usize,
    /// Its definition has errors, so its instances are not looked at.
    broken: bool,
}

pub(crate) struct GenFn {
    pub module: usize,
    pub public: bool,
    pub has_self: bool,
    decl: Rc<ast::FnDecl>,
    /// The type with this method, and how many of `params` belong to it.
    owner: Option<(String, usize)>,
    params: Vec<GParam>,
    /// The signature in terms of the parameters.
    sig: FnDef,
    broken: bool,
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
    structs: Vec<GenStruct>,
    fns: Vec<GenFn>,
    pub fn_names: HashMap<(usize, String), usize>,
    pub methods: HashMap<(TypeName, String), usize>,
    struct_index: HashMap<(usize, Vec<GArg>), usize>,
    /// The generic struct and the arguments of a struct instance.
    origin: HashMap<usize, (usize, Vec<GArg>)>,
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
}

impl Known {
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
    fn fill(&self, u: &Unit) -> Option<(Unit, Vec<(u32, i8)>)> {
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
    /// The parameters in `<..>`, after those of the enclosing type.
    fn generic_params(&mut self, decls: &[ast::GenericParam], outer: &[GParam]) -> Vec<GParam> {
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
                ast::GenericParamKind::Type { bound: None } => GKind::Type(None),
                ast::GenericParamKind::Type { bound: Some((b, unit)) } => {
                    let class = NumClass::from_name(&b.name);
                    if class.is_none() {
                        let mut e = Diagnostic::error("E1003", b.span, format!("unknown bound `{}`", b.name))
                            .note("a type parameter is any type, or `Num`, `Signed`, `Int` or `Float`");
                        if let Some(s) = suggest(&b.name, NumClass::ALL.into_iter()) {
                            e = e.help(format!("did you mean `{}`?", s));
                        }
                        self.err(e);
                    }
                    let unit = unit.as_ref().map(|u| self.eval_unit(u).unwrap_or_default());
                    GKind::Type(Some((class.unwrap_or(NumClass::Num), unit)))
                }
            };
            let clash = if self.g.env.contains_key(n) {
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

    /// Parameters may not hide items: `T` means one thing in a module.
    fn param_names_free(&mut self, params: &[GParam]) {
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
            self.err(Diagnostic::error("E1002", p.name.span, msg));
        }
    }

    pub(crate) fn declare_generic_struct(&mut self, s: &ast::StructDecl) {
        let params = self.generic_params(&s.generics, &[]);
        let g = self.g.structs.len();
        self.type_names.insert((self.cur, s.name.name.clone()), TypeName::Generic(g));
        let decl = Rc::new(s.clone());
        self.g.structs.push(GenStruct { module: self.cur, decl, params, own: usize::MAX, broken: false });
    }

    /// Check the fields of every generic struct, in terms of its parameters.
    pub(crate) fn define_generic_structs(&mut self) {
        for g in 0..self.g.structs.len() {
            self.cur = self.g.structs[g].module;
            let errors = self.d.items.len();
            let params = self.g.structs[g].params.clone();
            self.param_names_free(&params);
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
    pub(crate) fn declare_generic_fn(&mut self, f: &ast::FnDecl, owner: Option<(String, TypeName)>) -> usize {
        let errors = self.d.items.len();
        let outer = match owner {
            Some((_, TypeName::Generic(g))) => self.g.structs[g].params.clone(),
            _ => Vec::new(),
        };
        let params = self.generic_params(&f.generics, &outer);
        self.param_names_free(&params[outer.len()..]);
        for a in &f.attrs {
            if a.name.name == "task" || a.name.name == "isr" {
                let msg = format!("a generic function cannot be a `@{}`", a.name.name);
                self.err(
                    Diagnostic::error("E4006", a.span, msg)
                        .help("write an ordinary function that calls it with the types you need"),
                );
            }
        }
        let mut f = f.clone();
        f.attrs.retain(|a| a.name.name != "task" && a.name.name != "isr");
        let f = &f;
        let owner = owner.map(|(n, _)| (n, outer.len()));
        let args: Vec<GArg> = params.iter().map(GParam::itself).collect();
        let name = self.instance_name(&f.name.name, &owner, &args);
        let saved = std::mem::replace(&mut self.g.env, env(&params, &args));
        let ident = ast::Ident { name, span: f.name.span };
        let mut sig = self.fn_sig(&ident, &f.params, f.ret.as_ref(), &f.attrs, false, f.span);
        sig.contracts = self.contracts(&f.states, &sig);
        self.g.env = saved;
        let broken = self.d.items.len() > errors;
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
            let (decl, sig) = (g.decl.clone(), g.sig.clone());
            let args: Vec<GArg> = g.params.iter().map(GParam::itself).collect();
            self.cur = g.module;
            self.g.env = env(&self.g.fns[i].params, &args);
            let errors = self.d.items.len();
            self.p.fns.push(sig);
            self.check_body(self.p.fns.len() - 1, &decl.body);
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
            let decl = g.decl.clone();
            self.cur = g.module;
            self.g.env = env(&g.params, &job.args);
            self.g.depth = job.depth;
            let f = &self.p.fns[job.fid];
            self.g.current = f.instance_of.map(|sp| (f.name.clone(), sp));
            self.check_body(job.fid, &decl.body);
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

    fn show_args(&self, args: &[GArg]) -> String {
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

    fn instance_name(&self, name: &str, owner: &Option<(String, usize)>, args: &[GArg]) -> String {
        match owner {
            Some((t, n)) => format!("{}{}::{}{}", t, self.show_args(&args[..*n]), name, self.show_args(&args[*n..])),
            None => format!("{}{}", name, self.show_args(args)),
        }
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
        let e = env(&self.g.structs[g].params, &args);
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
        let args = key.1.clone();
        let decl = self.g.fns[gf].decl.clone();
        if self.endless(&decl.name.name, &args, self.g.depth, self.g.fn_index.len(), decl.name.span) {
            self.g.fns[gf].broken = true;
            return None;
        }
        let g = &self.g.fns[gf];
        let name = self.instance_name(&decl.name.name, &g.owner, &args);
        let full = self.qual_in(g.module, &name);
        let e = env(&g.params, &args);
        let saved_cur = std::mem::replace(&mut self.cur, g.module);
        let saved_env = std::mem::replace(&mut self.g.env, e);
        let saved = self.g.current.replace((full, sp));
        let ident = ast::Ident { name, span: decl.name.span };
        let mut def = self.fn_sig(&ident, &decl.params, decl.ret.as_ref(), &decl.attrs, false, decl.span);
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
    fn written_args(
        &mut self,
        params: &[GParam],
        args: &[ast::GenericArg],
        what: &str,
        span: Span,
    ) -> Option<Vec<GArg>> {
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
    fn args_allowed(&mut self, params: &[GParam], args: &[GArg], what: &str, span: Span) -> bool {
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
        true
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
                (Some((g, ps)), Some((h, ts))) if g == h => ps.iter().zip(ts).fold(true, |done, (p, t)| {
                    done & match (p, t) {
                        (GArg::Type(p), GArg::Type(t)) => self.learn(p, t, known),
                        (GArg::Unit(p), GArg::Unit(t)) => known.solve(p, t),
                        (GArg::Len(p), GArg::Len(t)) => {
                            self.learn_len(*p, *t, known);
                            true
                        }
                        _ => true,
                    }
                }),
                _ => true,
            },
            _ => true,
        }
    }

    fn learn_len(&self, pattern: u64, have: u64, known: &mut Known) {
        if let Some(id) = symbols::length_param(pattern) {
            known.lens.entry(id).or_insert(have);
        }
    }

    /// `pattern` with its parameters filled in, once all of them are known.
    fn filled(&mut self, pattern: &Type, known: &Known, sp: Span) -> Option<Type> {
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
                let mut out = Vec::new();
                for a in args {
                    out.push(match a {
                        GArg::Type(t) => GArg::Type(self.filled(&t, known, sp)?),
                        GArg::Unit(u) => match known.fill(&u)? {
                            (u, open) if open.is_empty() => GArg::Unit(u),
                            _ => return None,
                        },
                        GArg::Len(n) => GArg::Len(len(n)?),
                    });
                }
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
                for a in self.g.origin.get(i).iter().flat_map(|o| &o.1) {
                    match a {
                        GArg::Type(t) => self.mentioned(t, out),
                        GArg::Unit(u) => out.extend(u.params().map(|p| p.0)),
                        GArg::Len(n) => out.extend(symbols::length_param(*n)),
                    }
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
        explicit: &str,
        sp: Span,
    ) -> (Option<Vec<GArg>>, Vec<Expr>) {
        // a statement expects nothing of its value
        let expected = expected.filter(|t| **t != Type::Void);
        let mut wanted = known.clone();
        if let Some(t) = expected {
            self.learn(result, t, &mut wanted);
        }
        // no value says anything about these
        let mut seen = HashSet::new();
        patterns.iter().for_each(|(p, _)| self.mentioned(p, &mut seen));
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
                let open: Vec<String> =
                    params.iter().filter(|p| known.argument(p).is_none()).map(|p| format!("`{}`", p.show())).collect();
                let msg = format!("cannot infer {} of {}", open.join(" and "), what);
                self.err(
                    Diagnostic::error("E2008", sp, msg)
                        .help(format!("annotate the result with its type, or write the arguments: `{}`", explicit)),
                );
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

    /// Call generic function `gf`, with the arguments written for its type and
    /// for itself. As for `call_checked`, `recv` fills `self`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn call_generic(
        &mut self,
        gf: usize,
        name: &str,
        (type_args, fn_args): (Option<&ast::PathArgs>, Option<&ast::PathArgs>),
        recv: Option<Arg>,
        args: &[ast::CallArg],
        sp: Span,
        expected: Option<&Type>,
    ) -> Expr {
        let g = &self.g.fns[gf];
        let (params, sig) = (g.params.clone(), g.sig.params.clone());
        let (ret, broken, at) = (g.sig.ret.clone(), g.broken, g.sig.name_span);
        let outer = g.owner.as_ref().map_or(0, |o| o.1);
        let mut known = Known::default();
        let mut ok = true;
        for (given, ps) in [(type_args, &params[..outer]), (fn_args, &params[outer..])] {
            let Some(a) = given else { continue };
            if ps.is_empty() {
                self.no_generic_args(name, given);
                ok = false;
                continue;
            }
            match self.written_args(ps, &a.args, &format!("`{}`", name), a.span) {
                Some(v) => ps.iter().zip(&v).for_each(|(p, v)| known.learn(p, v)),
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
        let (gargs, values) = self.infer(&params, known, &patterns, &ret, expected, &what, &explicit, sp);
        let Some(fid) = gargs.and_then(|a| self.instantiate_fn(gf, a, sp)) else { return error_expr(sp) };
        let shown = self.p.fns[fid].name.clone();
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
        let explicit = format!("{}::<{}> {{ .. }}", name, list);
        let result = Type::Struct(own);
        let (args, values) = self.infer(&params, Known::default(), &patterns, &result, expected, &what, &explicit, sp);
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
        self.check_visible(m, public, "method", name);
        Some(gf)
    }

    /// The fields of generic struct `g`, in terms of its parameters.
    pub(crate) fn generic_fields(&self, g: usize) -> Vec<(String, Type)> {
        self.p.structs.get(self.g.structs[g].own).map(|s| s.fields.clone()).unwrap_or_default()
    }

    pub(crate) fn generic_has_self(&self, gf: usize) -> bool {
        self.g.fns[gf].has_self
    }

    pub(crate) fn generic_self_mut(&self, gf: usize) -> bool {
        self.g.fns[gf].sig.params[0].mutable
    }

    /// What the name of a parameter stands for.
    pub(crate) fn param(&self, name: &str) -> Option<&GArg> {
        self.g.env.get(name)
    }
}

fn env(params: &[GParam], args: &[GArg]) -> HashMap<String, GArg> {
    params.iter().map(|p| p.name.name.clone()).zip(args.iter().cloned()).collect()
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

fn has_error(t: &Type) -> bool {
    match t {
        Type::Error => true,
        Type::Array(t, _) | Type::RingBuf(t, _) | Type::Option(t) => has_error(t),
        Type::Result(a, b) => has_error(a) || has_error(b),
        _ => false,
    }
}

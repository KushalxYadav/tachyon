//! Semantic analysis: name resolution, type checking, unit checking and the
//! memory-safety rules (mutability, exclusivity, bounds proofs). Produces the
//! typed HIR.

use std::collections::{HashMap, HashSet};

use crate::ast;
use crate::diag::{Diagnostic, Diags, Span};
use crate::hir::*;
use crate::index::{Index, CURSOR};
use crate::symbols;
use crate::units::{Scale, Unit};
use generics::{GArg, Generics, Owner};

mod calls;
mod expr;
mod generics;
mod ide;
mod pat;
mod traits;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum TypeName {
    Struct(usize),
    Enum(usize),
    Fsm(usize),
    /// A generic struct, not one of its instances.
    Generic(usize),
    /// Not a type, but its name could be one.
    Trait(usize),
}

impl TypeName {
    pub(crate) fn to_type(self) -> Type {
        match self {
            TypeName::Struct(i) => Type::Struct(i),
            TypeName::Enum(i) => Type::Enum(i),
            TypeName::Fsm(i) => Type::Fsm(i),
            TypeName::Generic(_) | TypeName::Trait(_) => Type::Error,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstState {
    Pending,
    InProgress,
    Done,
}

#[derive(Default)]
pub(crate) struct LoopCtx {
    pub has_break: bool,
}

pub(crate) struct FnCtx {
    pub locals: Vec<Local>,
    pub scopes: Vec<HashMap<String, usize>>,
    pub ret: Type,
    pub loops: Vec<LoopCtx>,
    pub in_const: bool,
    /// Loop depth at the entry of each enclosing `critical` block.
    pub critical: Vec<usize>,
    /// The body of a `@test` function.
    pub test: bool,
}

impl Default for FnCtx {
    fn default() -> Self {
        FnCtx {
            locals: Vec::new(),
            scopes: vec![HashMap::new()],
            ret: Type::Void,
            loops: Vec::new(),
            in_const: false,
            critical: Vec::new(),
            test: false,
        }
    }
}

/// Where a coercion happens; only affects message wording.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Site {
    Arg,
    Return,
    Let,
    Assign,
    Field,
    Elem,
    Branch,
    Cond,
}

impl Site {
    fn what(self) -> &'static str {
        match self {
            Site::Arg => "argument",
            Site::Return => "return value",
            Site::Let => "binding",
            Site::Assign => "assignment",
            Site::Field => "field initializer",
            Site::Elem => "array element",
            Site::Branch => "branch",
            Site::Cond => "condition",
        }
    }
}

enum Compat {
    Ok,
    Kind,
    Unit,
}

pub(crate) const RESERVED_TYPES: &[&str] = &[
    "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "bool", "str", "Array", "RingBuf", "Option",
    "Result", "Self",
];

pub(crate) const RESERVED_VALUES: &[&str] = &[
    "abs", "min", "max", "clamp", "sqrt", "sin", "cos", "tan", "atan2", "print", "println", "trace", "Some", "None",
    "Ok", "Err", "assert",
];

pub struct Checker<'a> {
    pub(crate) d: &'a mut Diags,
    pub(crate) p: Program,
    pub(crate) type_names: HashMap<(usize, String), TypeName>,
    pub(crate) fn_names: HashMap<(usize, String), usize>,
    pub(crate) const_names: HashMap<(usize, String), usize>,
    pub(crate) static_names: HashMap<(usize, String), usize>,
    static_asts: Vec<(usize, ast::StaticDecl)>,
    pub(crate) pub_types: HashSet<(usize, String)>,
    pub(crate) pub_values: HashSet<(usize, String)>,
    const_asts: Vec<(usize, ast::ConstDecl)>,
    const_state: Vec<ConstState>,
    pub(crate) fx: FnCtx,
    pub(crate) modules: Vec<ModInfo>,
    /// The module whose items are being checked.
    pub(crate) cur: usize,
    /// Methods and associated functions from `impl` blocks: (type, name) → fn.
    pub(crate) methods: HashMap<(TypeName, String), usize>,
    pub(crate) method_info: HashMap<usize, MethodInfo>,
    pub(crate) g: Generics,
    /// What names stand for, if an editor wants to know.
    pub(crate) ix: Option<Index>,
}

pub(crate) struct MethodInfo {
    /// Module containing the `impl` block.
    pub module: usize,
    pub public: bool,
    /// Takes a receiver (`self` / `mut self`).
    pub has_self: bool,
}

pub(crate) struct ModInfo {
    /// `""` for the root module, else its path, e.g. `sensors::imu`.
    pub name: String,
    pub aliases: HashMap<String, usize>,
}

/// One parsed module of a program. Module 0 is the root.
pub struct Module {
    /// `""` for the root, else the import path (`sensors::imu`).
    pub name: String,
    pub ast: ast::Program,
    /// 0 for the program itself.
    pub package: usize,
    /// (local name, module index) for every `import` in this module.
    pub imports: Vec<(ast::Ident, usize)>,
}

/// Type-check a single-file program, producing typed HIR.
pub fn check(prog: &ast::Program, diags: &mut Diags) -> Program {
    check_modules(&[Module { name: String::new(), ast: prog.clone(), package: 0, imports: Vec::new() }], diags)
}

/// Type-check a whole program made of modules (module 0 is the root).
pub fn check_modules(mods: &[Module], diags: &mut Diags) -> Program {
    check_and_index(mods, diags, None).0
}

/// The same, and completes an index of the names in the program.
pub fn check_and_index(mods: &[Module], diags: &mut Diags, index: Option<Index>) -> (Program, Option<Index>) {
    let mut c = Checker {
        d: diags,
        p: Program::default(),
        type_names: HashMap::new(),
        fn_names: HashMap::new(),
        const_names: HashMap::new(),
        static_names: HashMap::new(),
        static_asts: Vec::new(),
        pub_types: HashSet::new(),
        pub_values: HashSet::new(),
        const_asts: Vec::new(),
        const_state: Vec::new(),
        fx: FnCtx::default(),
        modules: Vec::new(),
        cur: 0,
        methods: HashMap::new(),
        method_info: HashMap::new(),
        g: Generics::default(),
        ix: index,
    };
    c.run(mods);
    (c.p, c.ix)
}

/// Closest candidate by edit distance, for "did you mean" hints.
pub(crate) fn suggest<'s>(name: &str, cands: impl Iterator<Item = &'s str>) -> Option<String> {
    fn lev(a: &str, b: &str) -> usize {
        let b: Vec<char> = b.chars().collect();
        let mut prev: Vec<usize> = (0..=b.len()).collect();
        for (i, ca) in a.chars().enumerate() {
            let mut cur = vec![i + 1];
            for (j, cb) in b.iter().enumerate() {
                let cost = if ca == *cb { 0 } else { 1 };
                cur.push((prev[j] + cost).min(prev[j + 1] + 1).min(cur[j] + 1));
            }
            prev = cur;
        }
        prev[b.len()]
    }
    let mut best: Option<(usize, &str)> = None;
    for c in cands {
        let dist = lev(name, c);
        if dist <= (name.len() / 3).max(1) && best.is_none_or(|(bd, _)| dist < bd) {
            best = Some((dist, c));
        }
    }
    best.map(|(_, c)| c.to_string())
}

impl<'a> Checker<'a> {
    pub(crate) fn err(&mut self, d: Diagnostic) {
        let from = self.d.items.len();
        match &self.g.current {
            Some((name, at)) => {
                self.d.push(d);
                self.d.in_instance(from, name, Some(*at));
            }
            None => {
                // the definition speaks for its instances
                self.d.items.retain(|e| !(e.in_instance && e.code == d.code && e.span == d.span));
                self.d.push(d);
            }
        }
    }

    pub(crate) fn ts(&self, t: &Type) -> String {
        self.p.ty_str(t)
    }

    // ================================================================ driver
    /// Display name of an item declared in module `m` (`imu::read` or `read`).
    pub(crate) fn qual_in(&self, m: usize, name: &str) -> String {
        let mn = &self.modules[m].name;
        if mn.is_empty() {
            name.to_string()
        } else {
            format!("{}::{}", mn, name)
        }
    }

    pub(crate) fn qual(&self, name: &str) -> String {
        self.qual_in(self.cur, name)
    }

    fn run(&mut self, mods: &[Module]) {
        // 0. module table and import aliases
        for m in mods {
            self.modules.push(ModInfo { name: m.name.clone(), aliases: HashMap::new() });
        }
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                if let ast::Item::Import(d) = item {
                    for seg in d.path.iter().chain(d.alias.iter()) {
                        self.ident_ok(&seg.name, seg.span);
                    }
                }
            }
            for (alias, target) in &m.imports {
                if self.modules[mi].aliases.contains_key(&alias.name) {
                    self.err(Diagnostic::error(
                        "E1002",
                        alias.span,
                        format!("the module name `{}` is imported more than once", alias.name),
                    ));
                    continue;
                }
                self.modules[mi].aliases.insert(alias.name.clone(), *target);
            }
        }
        // 1. type and const names
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                self.collect_item(item);
            }
        }
        // 2. struct fields, and what the bounds of generic items need to know
        self.declare_bounds(mods);
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                if let ast::Item::Struct(s) = item {
                    self.struct_fields(s);
                }
            }
        }
        self.check_recursive_structs();
        // 3. function signatures
        let mut externs: HashMap<String, usize> = HashMap::new();
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                let (name, params, ret, attrs, is_extern, span, states) = match item {
                    ast::Item::Fn(f) => (&f.name, &f.params, f.ret.as_ref(), &f.attrs, false, f.span, &f.states),
                    ast::Item::Extern(f) => (&f.name, &f.params, f.ret.as_ref(), &f.attrs, true, f.span, &f.states),
                    _ => continue,
                };
                let key = (mi, name.name.clone());
                if self.fn_names.get(&key) != Some(&usize::MAX) {
                    continue;
                }
                if let Some(at) = self.g.fn_names.get(&key).copied() {
                    if let ast::Item::Fn(f) = item {
                        // a second function of this name is already reported
                        if at == usize::MAX && !f.generics.is_empty() {
                            let gf = self.declare_generic_fn(f, None);
                            self.g.fn_names.insert(key, gf);
                        }
                    }
                    continue;
                }
                let mut def = self.fn_sig(name, params, ret, attrs, is_extern, span);
                def.contracts = self.contracts(states, &def);
                if is_extern {
                    // the same C symbol may be declared by several modules, identically
                    if let Some(&prev) = externs.get(&name.name) {
                        let p = &self.p.fns[prev];
                        let same = p.ret == def.ret
                            && p.params.len() == def.params.len()
                            && p.params.iter().zip(&def.params).all(|(a, b)| a.ty == b.ty && a.mutable == b.mutable)
                            && p.contracts.len() == def.contracts.len()
                            && p.contracts.iter().all(|c| def.contracts.iter().any(|d| c.same(d)));
                        if !same {
                            let first = p.name_span;
                            self.err(
                                Diagnostic::error(
                                    "E1002",
                                    name.span,
                                    format!("conflicting declarations of extern function `{}`", name.name),
                                )
                                .secondary(first, "first declared here with a different signature"),
                            );
                        }
                    }
                }
                let idx = self.p.fns.len();
                if is_extern {
                    externs.entry(name.name.clone()).or_insert(idx);
                }
                self.p.fns.push(def);
                self.fn_names.insert(key, idx);
            }
        }
        // 3b. methods and associated functions (`impl` blocks), then traits
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                if let ast::Item::Impl(imp) = item {
                    if imp.of.is_none() {
                        self.impl_sigs(imp);
                    }
                }
            }
        }
        self.declare_trait_fns();
        self.declare_impl_fns();
        // 4. constants
        for id in 0..self.const_asts.len() {
            self.ensure_const(id);
        }
        // 4b. statics (constant initialisers)
        for id in 0..self.static_asts.len() {
            self.check_static(id);
        }
        // 5. bodies: generic definitions, ordinary functions, then instances
        self.check_definitions();
        for (mi, m) in mods.iter().enumerate() {
            self.cur = mi;
            for item in &m.ast.items {
                if let ast::Item::Impl(imp) = item {
                    let Some(tn) = self.type_names.get(&(mi, imp.target.name.clone())).copied() else { continue };
                    self.g.env = self.self_env(tn);
                    for f in &imp.fns {
                        if let Some(&fid) = self.methods.get(&(tn, f.name.name.clone())) {
                            if self.p.fns[fid].span == f.span {
                                self.check_body(fid, f.body.as_ref().unwrap());
                            }
                        }
                    }
                    self.g.env.clear();
                }
                if let ast::Item::Fn(f) = item {
                    if let Some(&fid) = self.fn_names.get(&(mi, f.name.name.clone())) {
                        if fid != usize::MAX && self.p.fns[fid].span == f.span {
                            self.check_body(fid, f.body.as_ref().unwrap());
                        }
                    }
                }
            }
        }
        self.check_impl_bodies();
        self.check_instances();
        debug_assert!(
            self.d.has_errors() || self.p.fns.iter().all(|f| f.locals.iter().all(|l| !self.is_open(&l.ty))),
            "a generic parameter is left in an instance"
        );
        // 6. entry point (root module only)
        if let Some(&fid) = self.fn_names.get(&(0, "main".to_string())) {
            if fid != usize::MAX && !self.p.fns[fid].is_extern {
                let f = &self.p.fns[fid];
                let ok_ret = matches!(f.ret, Type::Void) || f.ret == Type::num(NumKind::I32);
                if !f.params.is_empty() || !ok_ret || f.attrs.is_task || f.attrs.test {
                    let sp = f.name_span;
                    self.err(
                        Diagnostic::error("E2017", sp, "invalid signature for entry point `main`")
                            .help("declare it as `fn main()` or `fn main() -> i32`"),
                    );
                } else {
                    self.p.main = Some(fid);
                }
            }
        }
    }

    fn collect_item(&mut self, item: &ast::Item) {
        let cur = self.cur;
        match item {
            ast::Item::Import(_) => {}
            ast::Item::Impl(i) => self.no_tests(&i.fns),
            ast::Item::Static(st) => {
                self.no_attrs(&st.attrs, "static");
                self.ident_ok(&st.name.name, st.name.span);
                if self.declare_value(&st.name, st.public) {
                    let idx = self.p.statics.len();
                    self.static_names.insert((cur, st.name.name.clone()), idx);
                    self.static_asts.push((cur, st.clone()));
                    let name = self.qual(&st.name.name);
                    self.p.statics.push(StaticDef {
                        name,
                        ty: Type::Error,
                        value: ConstVal::Int(0),
                        span: st.name.span,
                    });
                }
            }
            ast::Item::Struct(s) => {
                self.no_attrs(&s.attrs, "struct");
                if self.declare_type(&s.name, s.public) {
                    if !s.generics.is_empty() {
                        self.declare_generic_struct(s);
                        return;
                    }
                    let idx = self.p.structs.len();
                    let name = self.qual(&s.name.name);
                    self.p.structs.push(StructDef { name, fields: Vec::new(), span: s.name.span, generic: false });
                    self.type_names.insert((cur, s.name.name.clone()), TypeName::Struct(idx));
                }
            }
            ast::Item::Trait(t) => {
                self.no_attrs(&t.attrs, "trait");
                self.no_tests(&t.fns);
                if self.declare_type(&t.name, t.public) {
                    self.declare_trait(t);
                }
            }
            ast::Item::Enum(e) => {
                self.no_attrs(&e.attrs, "enum");
                if self.declare_type(&e.name, e.public) {
                    let mut variants: Vec<String> = Vec::new();
                    for v in &e.variants {
                        self.ident_ok(&v.name, v.span);
                        if variants.contains(&v.name) {
                            self.err(Diagnostic::error(
                                "E1002",
                                v.span,
                                format!("variant `{}` is defined more than once", v.name),
                            ));
                        } else {
                            variants.push(v.name.clone());
                        }
                    }
                    if variants.is_empty() {
                        self.err(Diagnostic::error("E1002", e.name.span, "an enum must have at least one variant"));
                        variants.push("Empty".into());
                    }
                    let idx = self.p.enums.len();
                    let name = self.qual(&e.name.name);
                    self.p.enums.push(EnumDef { name, variants, span: e.name.span });
                    self.type_names.insert((cur, e.name.name.clone()), TypeName::Enum(idx));
                }
            }
            ast::Item::Fsm(f) => {
                self.no_attrs(&f.attrs, "fsm");
                if self.declare_type(&f.name, f.public) {
                    let def = self.build_fsm(f);
                    let idx = self.p.fsms.len();
                    self.p.fsms.push(def);
                    self.type_names.insert((cur, f.name.name.clone()), TypeName::Fsm(idx));
                }
            }
            ast::Item::Const(c) => {
                self.no_attrs(&c.attrs, "const");
                self.ident_ok(&c.name.name, c.name.span);
                if self.declare_value(&c.name, c.public) {
                    let idx = self.p.consts.len();
                    self.const_names.insert((cur, c.name.name.clone()), idx);
                    self.const_asts.push((cur, c.clone()));
                    self.const_state.push(ConstState::Pending);
                    let name = self.qual(&c.name.name);
                    self.p.consts.push(ConstDef { name, ty: Type::Error, value: ConstVal::Int(0), span: c.name.span });
                }
            }
            ast::Item::Fn(f) => {
                self.ident_ok(&f.name.name, f.name.span);
                if self.declare_value(&f.name, f.public) {
                    if !f.generics.is_empty() {
                        self.g.fn_names.insert((cur, f.name.name.clone()), usize::MAX);
                        if cur == 0 && f.name.name == "main" {
                            self.err(
                                Diagnostic::error("E2017", f.name.span, "the entry point `main` cannot be generic")
                                    .help("declare it as `fn main()` or `fn main() -> i32`"),
                            );
                        }
                    }
                    self.fn_names.insert((cur, f.name.name.clone()), usize::MAX);
                }
            }
            ast::Item::Extern(f) => {
                if f.name.name.starts_with("ty_")
                    || f.name.name.starts_with("tyc_")
                    || f.name.name.starts_with("tyk_")
                    || f.name.name.starts_with("tyrt_")
                {
                    self.err(Diagnostic::error(
                        "E1008",
                        f.name.span,
                        format!(
                            "extern function `{}` uses a prefix reserved for compiler-generated C names",
                            f.name.name
                        ),
                    ));
                }
                let n = f.name.name.as_str();
                if n == "main" || crate::codegen::C_KEYWORDS.contains(&n) {
                    let why = if n == "main" { "the program's entry point" } else { "a keyword of C" };
                    self.err(
                        Diagnostic::error("E1008", f.name.span, format!("extern function `{}` is {}", n, why))
                            .note("an `extern \"C\"` function has the same name in C"),
                    );
                }
                if self.declare_value(&f.name, f.public) {
                    self.fn_names.insert((cur, f.name.name.clone()), usize::MAX);
                }
            }
        }
    }

    /// Register the methods of an `impl` block (signatures only).
    fn impl_sigs(&mut self, imp: &ast::ImplDecl) {
        let Some(tn) = self.impl_target(imp) else { return };
        for f in &imp.fns {
            self.ident_ok(&f.name.name, f.name.span);
            let mkey = (tn, f.name.name.clone());
            let clash = self.methods.contains_key(&mkey)
                || self.g.methods.contains_key(&mkey)
                || matches!(tn, TypeName::Fsm(_)) && f.name.name == "new";
            if clash {
                let msg = if f.name.name == "new" && matches!(tn, TypeName::Fsm(_)) {
                    format!(
                        "`{}::new` is built in (it yields the initial state) and cannot be redefined",
                        imp.target.name
                    )
                } else {
                    format!("`{}::{}` is defined more than once", imp.target.name, f.name.name)
                };
                self.err(Diagnostic::error("E1002", f.name.span, msg));
                continue;
            }
            if !f.generics.is_empty() || matches!(tn, TypeName::Generic(_)) {
                let n = if let TypeName::Generic(g) = tn { self.g.structs[g].params.len() } else { 0 };
                let owner = Owner { name: imp.target.name.clone(), n, tn, of: None };
                let gf = self.declare_generic_fn(f, Some(owner));
                self.g.methods.insert(mkey, gf);
                continue;
            }
            let full = ast::Ident { name: format!("{}::{}", imp.target.name, f.name.name), span: f.name.span };
            self.g.env = self.self_env(tn);
            let mut def = self.fn_sig(&full, &f.params, f.ret.as_ref(), &f.attrs, false, f.span);
            def.contracts = self.contracts(&f.states, &def);
            self.g.env.clear();
            let fid = self.p.fns.len();
            self.p.fns.push(def);
            self.methods.insert(mkey, fid);
            self.method_info.insert(fid, MethodInfo { module: self.cur, public: f.public, has_self: f.has_self });
        }
    }

    /// Look up a method or associated function of a type, checking visibility.
    pub(crate) fn method_in(&mut self, tn: TypeName, name: &ast::Ident) -> Option<usize> {
        let fid = self.methods.get(&(tn, name.name.clone())).copied()?;
        let info = &self.method_info[&fid];
        let (m, public) = (info.module, info.public);
        self.check_visible(m, public, "method", name);
        self.note(name.span, self.p.fns[fid].name_span, None);
        Some(fid)
    }

    /// The functions of a type, its own and those of its traits, or of a trait.
    pub(crate) fn method_names(&self, tn: TypeName) -> Vec<String> {
        let traits: Vec<TypeName> =
            self.traits_of(&self.own_type(tn)).into_iter().map(TypeName::Trait).chain([tn]).collect();
        let all = self.methods.keys().chain(self.g.methods.keys());
        all.filter(|(t, _)| traits.contains(t)).map(|(_, n)| n.clone()).collect()
    }

    fn struct_fields(&mut self, s: &ast::StructDecl) {
        let Some(TypeName::Struct(idx)) = self.type_names.get(&(self.cur, s.name.name.clone())).copied() else {
            return;
        };
        if self.p.structs[idx].span != s.name.span {
            return; // duplicate declaration
        }
        self.p.structs[idx].fields = self.fields_of(s);
    }

    pub(crate) fn fields_of(&mut self, s: &ast::StructDecl) -> Vec<(String, Type)> {
        let mut fields: Vec<(String, Type)> = Vec::new();
        for f in &s.fields {
            self.ident_ok(&f.name.name, f.name.span);
            let ty = self.resolve_type(&f.ty);
            if fields.iter().any(|(n, _)| *n == f.name.name) {
                self.err(Diagnostic::error(
                    "E1002",
                    f.name.span,
                    format!("field `{}` is declared more than once", f.name.name),
                ));
                continue;
            }
            if matches!(ty, Type::Void | Type::Str) {
                self.err(Diagnostic::error(
                    "E2001",
                    f.ty.span,
                    format!("struct fields cannot have type `{}`", self.ts(&ty)),
                ));
            }
            fields.push((f.name.name.clone(), ty));
        }
        if fields.is_empty() {
            self.err(Diagnostic::error("E1004", s.name.span, "a struct must have at least one field"));
        }
        fields
    }

    // ================================================================ module-aware resolution
    /// Resolve a module name used as a path qualifier, reporting E1009.
    pub(crate) fn resolve_alias(&mut self, alias: &ast::Ident) -> Option<usize> {
        if ide::is_cursor(alias) {
            self.complete_value(alias.span);
        }
        if let Some(m) = self.module_alias(&alias.name) {
            self.note_alias(alias);
            return Some(m);
        }
        let mut d = Diagnostic::error("E1009", alias.span, format!("`{}` is not an imported module", alias.name));
        let cands: Vec<String> = self.modules[self.cur].aliases.keys().cloned().collect();
        d = match suggest(&alias.name, cands.iter().map(String::as_str)) {
            Some(sg) => d.help(format!("did you mean `{}`?", sg)),
            None => d.help(format!("add `import {};` at the top of this file", alias.name)),
        };
        self.err(d);
        None
    }

    /// The module an alias names in the current module, if any.
    pub(crate) fn module_alias(&self, name: &str) -> Option<usize> {
        self.modules[self.cur].aliases.get(name).copied()
    }

    /// Report use of a private item from another module (E1010).
    pub(crate) fn check_visible(&mut self, m: usize, public: bool, what: &str, name: &ast::Ident) {
        if m != self.cur && !public {
            let d = Diagnostic::error(
                "E1010",
                name.span,
                format!("{} `{}` is private to module `{}`", what, name.name, self.modules[m].name),
            )
            .help(format!("mark it `pub` in module `{}`", self.modules[m].name));
            self.err(d);
        }
    }

    /// Look up a type named `name` in module `m`, checking visibility.
    pub(crate) fn type_in(&mut self, m: usize, name: &ast::Ident) -> Option<TypeName> {
        let key = (m, name.name.clone());
        let t = self.type_names.get(&key).copied()?;
        let public = self.pub_types.contains(&key);
        self.check_visible(m, public, if matches!(t, TypeName::Trait(_)) { "trait" } else { "type" }, name);
        self.note_type(name, t);
        Some(t)
    }

    /// Look up a function named `name` in module `m`, checking visibility.
    pub(crate) fn fn_in(&mut self, m: usize, name: &ast::Ident) -> Option<usize> {
        let key = (m, name.name.clone());
        let f = self.fn_names.get(&key).copied()?;
        let public = self.pub_values.contains(&key);
        self.check_visible(m, public, "function", name);
        let def = match (self.p.fns.get(f), self.g.fn_names.get(&key)) {
            (Some(def), _) => Some(def.name_span),
            (_, Some(&g)) => self.g.fns.get(g).map(|g| g.sig.name_span),
            _ => None,
        };
        if let Some(def) = def {
            self.note(name.span, def, None);
        }
        Some(f)
    }

    /// Look up a constant named `name` in module `m`, checking visibility.
    /// Look up a `static mut` named `name` in module `m`, checking visibility.
    pub(crate) fn static_in(&mut self, m: usize, name: &ast::Ident) -> Option<usize> {
        let key = (m, name.name.clone());
        let id = self.static_names.get(&key).copied()?;
        let public = self.pub_values.contains(&key);
        self.check_visible(m, public, "static", name);
        self.note(name.span, self.p.statics[id].span, None);
        Some(id)
    }

    /// Type-check a static's declaration and fold its initialiser.
    fn check_static(&mut self, id: usize) {
        let (sm, decl) = self.static_asts[id].clone();
        let saved_mod = std::mem::replace(&mut self.cur, sm);
        let ty = self.resolve_type(&decl.ty);
        if self.p.contains_fsm(&ty) {
            self.err(
                Diagnostic::error(
                    "E4203",
                    decl.ty.span,
                    format!("static `{}` cannot hold a verified fsm (type `{}`)", decl.name.name, self.ts(&ty)),
                )
                .note("an interrupt could change a shared state machine behind the transition proof")
                .help("keep fsm values in task state passed as `mut` parameters"),
            );
        }
        if matches!(ty, Type::Void) {
            self.err(Diagnostic::error("E2001", decl.ty.span, "a static cannot have type `()`"));
        }
        let saved = std::mem::take(&mut self.fx);
        self.fx.in_const = true;
        let mut e = self.expr(&decl.value, Some(&ty));
        self.coerce(&mut e, &ty, Site::Let);
        self.fx = saved;
        let value = if e.ty.is_error() || ty.is_error() {
            ConstVal::Int(0)
        } else {
            match self.const_eval(&e) {
                Some(v) => v,
                None => {
                    self.err(Diagnostic::error(
                        "E2014",
                        decl.value.span,
                        "static initializer is not a compile-time constant",
                    ));
                    ConstVal::Int(0)
                }
            }
        };
        self.p.statics[id].ty = ty;
        self.p.statics[id].value = value;
        self.cur = saved_mod;
    }

    pub(crate) fn const_in(&mut self, m: usize, name: &ast::Ident) -> Option<usize> {
        let key = (m, name.name.clone());
        let c = self.const_names.get(&key).copied()?;
        let public = self.pub_values.contains(&key);
        self.check_visible(m, public, "constant", name);
        self.note(name.span, self.p.consts[c].span, None);
        Some(c)
    }

    /// Resolve the leading type of a path (`T` or `module::T`); returns the
    /// type and the number of segments it used.
    pub(crate) fn type_prefix(&mut self, segs: &[ast::Ident]) -> Option<(TypeName, usize)> {
        match segs {
            [a] | [a, _] if ide::is_cursor(a) => self.complete_value(a.span),
            [m, b, ..] if ide::is_cursor(b) => self.complete_path(std::slice::from_ref(m), false),
            _ => {}
        }
        if let Some(GArg::Type(t)) = self.param(&segs.first()?.name) {
            let tn = self.type_name_of(t); // `Self`
            self.note_param(&segs[0].name, segs[0].span);
            return tn.map(|tn| (tn, 1));
        }
        if segs.len() >= 2 {
            if let Some(m) = self.module_alias(&segs[0].name) {
                self.note_alias(&segs[0]);
                return self.type_in(m, &segs[1]).map(|t| (t, 2));
            }
        }
        let cur = self.cur;
        self.type_in(cur, segs.first()?).map(|t| (t, 1))
    }

    /// Names declared in the current module (for "did you mean" hints).
    pub(crate) fn local_names<T>(&self, map: &HashMap<(usize, String), T>) -> Vec<String> {
        map.keys().filter(|(m, _)| *m == self.cur).map(|(_, n)| n.clone()).collect()
    }

    /// Reject identifiers reserved for the C back end (E1008).
    pub(crate) fn ident_ok(&mut self, name: &str, span: Span) {
        if name.contains("__") {
            self.err(
                Diagnostic::error("E1008", span, format!("identifier `{}` contains `__`, which is reserved", name))
                    .note("double underscores are used by the compiler to build unique C names"),
            );
        }
    }

    fn no_attrs(&mut self, attrs: &[ast::Attr], what: &str) {
        for a in attrs {
            self.err(Diagnostic::error(
                "E0102",
                a.span,
                format!("attribute `@{}` is not allowed on {} declarations", a.name.name, what),
            ));
        }
    }

    fn no_tests(&mut self, fns: &[ast::FnDecl]) {
        for a in fns.iter().flat_map(|f| &f.attrs).filter(|a| a.name.name == "test") {
            self.err(
                Diagnostic::error("E0102", a.span, "a function of a type or trait cannot be `@test`")
                    .help("write the test as a function outside of the block"),
            );
        }
    }

    fn declare_type(&mut self, name: &ast::Ident, public: bool) -> bool {
        self.ident_ok(&name.name, name.span);
        let key = (self.cur, name.name.clone());
        if self.fn_names.contains_key(&key)
            || self.const_names.contains_key(&key)
            || self.static_names.contains_key(&key)
        {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the name `{}` is already used by a function or constant", name.name),
            ));
            return false;
        }
        if RESERVED_TYPES.contains(&name.name.as_str()) {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("`{}` is a built-in type and cannot be redefined", name.name),
            ));
            return false;
        }
        if self.module_alias(&name.name).is_some() {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the name `{}` is already used by an imported module", name.name),
            ));
            return false;
        }
        if self.type_names.contains_key(&key) {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the type `{}` is defined multiple times", name.name),
            ));
            return false;
        }
        if public {
            self.pub_types.insert(key);
        }
        true
    }

    fn declare_value(&mut self, name: &ast::Ident, public: bool) -> bool {
        let key = (self.cur, name.name.clone());
        if self.type_names.contains_key(&key) {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the name `{}` is already used by a type", name.name),
            ));
            return false;
        }
        if RESERVED_VALUES.contains(&name.name.as_str()) {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("`{}` is a built-in and cannot be redefined", name.name),
            ));
            return false;
        }
        if self.module_alias(&name.name).is_some() {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the name `{}` is already used by an imported module", name.name),
            ));
            return false;
        }
        if self.fn_names.contains_key(&key)
            || self.const_names.contains_key(&key)
            || self.static_names.contains_key(&key)
        {
            self.err(Diagnostic::error(
                "E1002",
                name.span,
                format!("the name `{}` is defined multiple times", name.name),
            ));
            return false;
        }
        if public {
            self.pub_values.insert(key);
        }
        true
    }

    // ================================================================ fsm declarations
    fn build_fsm(&mut self, f: &ast::FsmDecl) -> FsmDef {
        let mut states: Vec<String> = Vec::new();
        let mut spans = Vec::new();
        let mut decls: Vec<&ast::FsmStateDecl> = Vec::new();
        for s in &f.states {
            self.ident_ok(&s.name.name, s.name.span);
            if states.contains(&s.name.name) {
                self.err(Diagnostic::error(
                    "E4106",
                    s.name.span,
                    format!("state `{}` is declared more than once in fsm `{}`", s.name.name, f.name.name),
                ));
                continue;
            }
            states.push(s.name.name.clone());
            spans.push(s.name.span);
            decls.push(s);
        }
        if states.len() > MAX_STATES {
            self.err(
                Diagnostic::error(
                    "E4106",
                    f.name.span,
                    format!("fsm `{}` has {} states; at most {} are supported", f.name.name, states.len(), MAX_STATES),
                )
                .help("split it into several state machines"),
            );
        }
        if states.is_empty() {
            self.err(Diagnostic::error("E4106", f.name.span, format!("fsm `{}` declares no states", f.name.name)));
            states.push(f.initial.name.clone());
            spans.push(f.initial.span);
        }
        let initial = match states.iter().position(|s| *s == f.initial.name) {
            Some(i) => i,
            None => {
                let mut d = Diagnostic::error(
                    "E4106",
                    f.initial.span,
                    format!("initial state `{}` is not a state of fsm `{}`", f.initial.name, f.name.name),
                );
                if let Some(s) = suggest(&f.initial.name, states.iter().map(String::as_str)) {
                    d = d.help(format!("did you mean `{}`?", s));
                }
                self.err(d);
                0
            }
        };
        let mut succ = vec![Vec::new(); states.len()];
        let mut terminal = vec![false; states.len()];
        let mut bad_target = vec![false; states.len()];
        for (i, s) in decls.iter().enumerate() {
            terminal[i] = s.terminal;
            if s.terminal && !s.targets.is_empty() {
                self.err(
                    Diagnostic::error(
                        "E4106",
                        s.span,
                        format!("terminal state `{}` cannot have outgoing transitions", s.name.name),
                    )
                    .help("remove `terminal` or the `-> ...` list"),
                );
            }
            for t in &s.targets {
                match states.iter().position(|x| *x == t.name) {
                    Some(j) => {
                        if !succ[i].contains(&j) {
                            succ[i].push(j);
                        }
                    }
                    None => {
                        bad_target[i] = true;
                        let mut d = Diagnostic::error(
                            "E4106",
                            t.span,
                            format!("transition target `{}` is not a state of fsm `{}`", t.name, f.name.name),
                        );
                        if let Some(sg) = suggest(&t.name, states.iter().map(String::as_str)) {
                            d = d.help(format!("did you mean `{}`?", sg));
                        }
                        self.err(d);
                    }
                }
            }
        }
        // reachability from the initial state
        let mut seen = vec![false; states.len()];
        let mut stack = vec![initial];
        seen[initial] = true;
        while let Some(s) = stack.pop() {
            for &t in &succ[s] {
                if !seen[t] {
                    seen[t] = true;
                    stack.push(t);
                }
            }
        }
        for i in 0..states.len() {
            if !seen[i] {
                self.err(
                    Diagnostic::error(
                        "E4102",
                        spans[i],
                        format!("state `{}` of fsm `{}` is unreachable", states[i], f.name.name),
                    )
                    .label(format!("not reachable from initial state `{}`", states[initial]))
                    .help("add a transition into this state or remove it"),
                );
            }
            if succ[i].is_empty() && !terminal[i] && !bad_target[i] && i < decls.len() {
                self.err(
                    Diagnostic::error(
                        "E4103",
                        spans[i],
                        format!(
                            "state `{}` of fsm `{}` is a sink but is not marked `terminal`",
                            states[i], f.name.name
                        ),
                    )
                    .label("no outgoing transitions")
                    .help(format!(
                        "declare it `terminal state {};` if the machine is meant to stop here, or add transitions",
                        states[i]
                    )),
                );
            }
        }
        FsmDef { name: self.qual(&f.name.name), states, state_spans: spans, initial, terminal, succ, span: f.name.span }
    }

    // ================================================================ structs
    fn struct_deps(&self, t: &Type, out: &mut Vec<usize>) {
        match t {
            Type::Struct(i) => out.push(*i),
            Type::Array(e, _) | Type::RingBuf(e, _) | Type::Option(e) => self.struct_deps(e, out),
            Type::Result(a, b) => {
                self.struct_deps(a, out);
                self.struct_deps(b, out)
            }
            _ => {}
        }
    }

    fn check_recursive_structs(&mut self) {
        let n = self.p.structs.len();
        // 0 = white, 1 = grey, 2 = black
        let mut color = vec![0u8; n];
        let mut bad = vec![false; n];
        fn dfs(c: &Checker, i: usize, color: &mut [u8], bad: &mut [bool]) {
            color[i] = 1;
            let mut deps = Vec::new();
            for (_, t) in &c.p.structs[i].fields {
                c.struct_deps(t, &mut deps);
            }
            for d in deps {
                if color[d] == 1 {
                    bad[d] = true;
                } else if color[d] == 0 {
                    dfs(c, d, color, bad);
                }
            }
            color[i] = 2;
        }
        for i in 0..n {
            if color[i] == 0 {
                dfs(self, i, &mut color, &mut bad);
            }
        }
        for (i, is_bad) in bad.iter().enumerate() {
            if *is_bad {
                let s = &self.p.structs[i];
                let span = s.span;
                let d = Diagnostic::error("E2016", span, format!("recursive type `{}` has infinite size", s.name))
                    .help("Tachyon has no heap or pointers in data; restructure the type");
                if !self.d.items.iter().any(|d| d.code == "E2016" && d.span == span) {
                    self.err(d); // once for all instances of a generic struct
                }
                self.break_struct(i);
                // break the cycle so later passes terminate
                let fields = std::mem::take(&mut self.p.structs[i].fields);
                self.p.structs[i].fields = fields
                    .into_iter()
                    .map(|(n, t)| (n, if self.mentions_struct(&t, i) { Type::Error } else { t }))
                    .collect();
            }
        }
    }

    fn mentions_struct(&self, t: &Type, target: usize) -> bool {
        let mut v = Vec::new();
        self.struct_deps(t, &mut v);
        let mut seen = std::collections::HashSet::new();
        while let Some(s) = v.pop() {
            if s == target {
                return true;
            }
            if seen.insert(s) {
                for (_, ft) in &self.p.structs[s].fields {
                    self.struct_deps(ft, &mut v);
                }
            }
        }
        false
    }

    // ================================================================ types & units
    pub(crate) fn eval_unit(&mut self, u: &ast::UnitExpr) -> Option<Unit> {
        match &u.kind {
            ast::UnitExprKind::One => Some(Unit::DIMENSIONLESS),
            ast::UnitExprKind::Name(n) => match (self.param(n), Unit::named(n)) {
                (Some(GArg::Unit(unit)), _) => {
                    let unit = *unit;
                    self.note_param(n, u.span);
                    Some(unit)
                }
                (_, Some(unit)) => {
                    self.note_unit(n, u.span);
                    Some(unit)
                }
                (_, None) if n == CURSOR => {
                    self.complete_unit(u.span);
                    None
                }
                (p, None) => {
                    if p.is_some() {
                        self.err(
                            Diagnostic::error(
                                "E1005",
                                u.span,
                                format!("`{}` is a generic parameter, but not a unit", n),
                            )
                            .help("a unit parameter is declared in brackets: `<[U]>`"),
                        );
                        return None;
                    }
                    let mut d = Diagnostic::error("E1005", u.span, format!("unknown unit `{}`", n));
                    if let Some(s) = suggest(n, Unit::known_symbols()) {
                        d = d.help(format!("did you mean `{}`?", s));
                    } else {
                        d = d.note(format!("known units: {}", Unit::known_symbols().collect::<Vec<_>>().join(", ")));
                    }
                    self.err(d);
                    None
                }
            },
            ast::UnitExprKind::Mul(a, b) => {
                let a = self.eval_unit(a);
                let b = self.eval_unit(b);
                let r = a?.try_mul(&b?);
                self.unit_in_range(r, u.span)
            }
            ast::UnitExprKind::Div(a, b) => {
                let a = self.eval_unit(a);
                let b = self.eval_unit(b);
                let r = a?.try_div(&b?);
                self.unit_in_range(r, u.span)
            }
            ast::UnitExprKind::Pow(a, e) => {
                let r = self.eval_unit(a)?.try_pow(*e);
                self.unit_in_range(r, u.span)
            }
        }
    }

    fn unit_in_range(&mut self, u: Option<Unit>, span: Span) -> Option<Unit> {
        if u.is_none() {
            self.err(
                Diagnostic::error("E2007", span, "this unit is out of range")
                    .note("exponents are limited to -127..=127 and scale factors to exact 127-bit ratios"),
            );
        }
        u
    }

    /// An integer `.to[u]()` multiplies by its factor, which must itself fit
    /// the integer type.
    pub(crate) fn int_factor_fits(&mut self, factor: Scale, k: NumKind, span: Span) -> bool {
        let (_, hi) = k.int_range();
        let ok = factor.as_integer().is_some_and(|f| f <= hi);
        if !ok {
            let msg = format!("the conversion factor {} does not fit in `{}`", factor.to_f64(), k.name());
            self.err(Diagnostic::error("E2005", span, msg).help("use `i64` or a float type for this conversion"));
        }
        ok
    }

    pub(crate) fn generic_size(&mut self, arg: &ast::GenericArg) -> Option<u64> {
        let (v, span) = match arg {
            ast::GenericArg::Int(v, sp) => (*v as i128, *sp),
            ast::GenericArg::Unit(u) => {
                self.err(Diagnostic::error("E2014", u.span, "array capacity must be an integer constant"));
                return None;
            }
            ast::GenericArg::Type(t) => {
                let (module, name) = match &t.kind {
                    ast::TypeExprKind::Named { module, name, args, unit } if args.is_empty() && unit.is_none() => {
                        (module, name)
                    }
                    _ => {
                        self.err(Diagnostic::error("E2014", t.span, "array capacity must be an integer constant"));
                        return None;
                    }
                };
                if ide::is_cursor(name) {
                    self.complete_size(name.span);
                }
                if let (None, Some(&GArg::Len(n))) = (module, self.param(&name.name)) {
                    self.note_param(&name.name, name.span);
                    return Some(n);
                }
                let m = match module {
                    Some(alias) => self.resolve_alias(alias)?,
                    None => self.cur,
                };
                match self.const_in(m, name) {
                    Some(id) => {
                        self.ensure_const(id);
                        match self.p.consts[id].value {
                            ConstVal::Int(v) if self.p.consts[id].ty.int_kind().is_some() => (v, t.span),
                            _ => {
                                self.err(Diagnostic::error(
                                    "E2014",
                                    t.span,
                                    format!("constant `{}` is not an integer and cannot be a capacity", name.name),
                                ));
                                return None;
                            }
                        }
                    }
                    None => {
                        self.err(Diagnostic::error(
                            "E2014",
                            t.span,
                            format!(
                                "`{}` is not an integer constant; capacities must be compile-time constants",
                                name.name
                            ),
                        ));
                        return None;
                    }
                }
            }
        };
        if !(1..=(1 << 31)).contains(&v) {
            self.err(Diagnostic::error("E2014", span, format!("capacity {} is out of range (1..=2^31)", v)));
            return None;
        }
        Some(v as u64)
    }

    pub(crate) fn resolve_type(&mut self, t: &ast::TypeExpr) -> Type {
        let (module, name, args, unit) = match &t.kind {
            ast::TypeExprKind::Void => return Type::Void,
            ast::TypeExprKind::Named { module, name, args, unit } => (module, name, args, unit),
        };
        if let Some(alias) = module {
            if let Some(ue) = unit {
                self.err(
                    Diagnostic::error("E2006", ue.span, format!("units cannot be attached to `{}`", name.name))
                        .help("units are allowed on f32, f64, i32 and i64"),
                );
            }
            let Some(m) = self.resolve_alias(alias) else { return Type::Error };
            if ide::is_cursor(name) {
                self.complete_type(Some(m), name.span);
            }
            return match self.type_in(m, name) {
                Some(TypeName::Generic(g)) => self.generic_type(g, args, t.span),
                Some(TypeName::Trait(_)) => self.trait_as_type(name),
                Some(tn) if args.is_empty() => tn.to_type(),
                Some(_) => {
                    self.err(Diagnostic::error(
                        "E1003",
                        t.span,
                        format!("type `{}` takes no generic arguments", name.name),
                    ));
                    Type::Error
                }
                None => {
                    let mut d = Diagnostic::error(
                        "E1003",
                        name.span,
                        format!("module `{}` has no type `{}`", self.modules[m].name, name.name),
                    );
                    let cands: Vec<String> =
                        self.type_names.keys().filter(|(mm, _)| *mm == m).map(|(_, n)| n.clone()).collect();
                    if let Some(sg) = suggest(&name.name, cands.iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}::{}`?", alias.name, sg));
                    }
                    self.err(d);
                    Type::Error
                }
            };
        }
        if ide::is_cursor(name) {
            self.complete_type(None, name.span);
        }
        let nargs_err = |c: &mut Self, n: usize| {
            c.err(Diagnostic::error(
                "E1003",
                t.span,
                format!("type `{}` expects {} generic argument{}", name.name, n, if n == 1 { "" } else { "s" }),
            ));
            Type::Error
        };
        let unit_err = |c: &mut Self, u: &ast::UnitExpr, what: &str| {
            c.err(
                Diagnostic::error("E2006", u.span, format!("units cannot be attached to `{}`", what))
                    .help("units are allowed on f32, f64, i32 and i64"),
            );
        };
        if let Some(k) = NumKind::from_name(&name.name) {
            if !args.is_empty() {
                return nargs_err(self, 0);
            }
            let mut u = Unit::DIMENSIONLESS;
            if let Some(ue) = unit {
                if !k.allows_units() {
                    unit_err(self, ue, &name.name);
                } else if let Some(v) = self.eval_unit(ue) {
                    u = v;
                } else {
                    return Type::Error;
                }
            }
            return Type::Num(k, u);
        }
        if let Some(p) = self.param(&name.name).cloned() {
            if !args.is_empty() {
                return nargs_err(self, 0);
            }
            self.note_param(&name.name, name.span);
            return self.param_type(p, name, unit.as_ref());
        }
        if let Some(ue) = unit {
            unit_err(self, ue, &name.name);
        }
        let ty_arg = |c: &mut Self, a: &ast::GenericArg| -> Type {
            match a {
                ast::GenericArg::Type(t) => c.resolve_type(t),
                ast::GenericArg::Int(_, sp) => {
                    c.err(Diagnostic::error("E1003", *sp, "expected a type, found an integer"));
                    Type::Error
                }
                ast::GenericArg::Unit(u) => {
                    c.err(Diagnostic::error("E1003", u.span, "expected a type, found a unit"));
                    Type::Error
                }
            }
        };
        match name.name.as_str() {
            "bool" | "str" => {
                if !args.is_empty() {
                    return nargs_err(self, 0);
                }
                if name.name == "bool" {
                    Type::Bool
                } else {
                    Type::Str
                }
            }
            "Array" | "RingBuf" => {
                if args.len() != 2 {
                    return nargs_err(self, 2);
                }
                let elem = ty_arg(self, &args[0]);
                if matches!(elem, Type::Void | Type::Str) {
                    self.err(Diagnostic::error("E2001", t.span, "container elements cannot be `()` or `str`"));
                }
                let n = self.generic_size(&args[1]);
                match n {
                    Some(n) if name.name == "Array" => Type::Array(Box::new(elem), n),
                    Some(n) => Type::RingBuf(Box::new(elem), n),
                    None => Type::Error,
                }
            }
            "Option" => {
                if args.len() != 1 {
                    return nargs_err(self, 1);
                }
                Type::Option(Box::new(ty_arg(self, &args[0])))
            }
            "Result" => {
                if args.len() != 2 {
                    return nargs_err(self, 2);
                }
                let a = ty_arg(self, &args[0]);
                let b = ty_arg(self, &args[1]);
                Type::Result(Box::new(a), Box::new(b))
            }
            other => match self.type_in(self.cur, name) {
                Some(TypeName::Generic(g)) => self.generic_type(g, args, t.span),
                Some(TypeName::Trait(_)) => self.trait_as_type(name),
                Some(tn) => {
                    if !args.is_empty() {
                        return nargs_err(self, 0);
                    }
                    tn.to_type()
                }
                None => {
                    let mut d = Diagnostic::error("E1003", name.span, format!("cannot find type `{}`", other));
                    if other == "Self" {
                        self.err(d.note("`Self` is the type of the enclosing `impl` block or trait"));
                        return Type::Error;
                    }
                    let names: Vec<String> = self
                        .local_names(&self.type_names)
                        .into_iter()
                        .chain(RESERVED_TYPES.iter().map(|s| s.to_string()))
                        .collect();
                    if let Some(s) = suggest(other, names.iter().map(String::as_str)) {
                        d = d.help(format!("did you mean `{}`?", s));
                    }
                    self.err(d);
                    Type::Error
                }
            },
        }
    }

    fn trait_as_type(&mut self, name: &ast::Ident) -> Type {
        let msg = format!("`{}` is a trait, not a type", name.name);
        self.err(
            Diagnostic::error("E1003", name.span, msg)
                .help(format!("take any type that implements it: `fn f<T: {}>(x: T)`", name.name))
                .note("which function a call runs is known when the program is compiled"),
        );
        Type::Error
    }

    /// The type written as parameter `T` or `T[unit]`.
    fn param_type(&mut self, p: GArg, name: &ast::Ident, unit: Option<&ast::UnitExpr>) -> Type {
        let t = match p {
            GArg::Type(t) => t,
            GArg::Unit(_) => {
                let msg = format!("`{}` is a unit, not a type", name.name);
                let help = format!("write it in brackets after a number type: `f32[{}]`", name.name);
                self.err(Diagnostic::error("E1003", name.span, msg).help(help));
                return Type::Error;
            }
            GArg::Len(_) => {
                let msg = format!("`{}` is a `const` parameter, not a type", name.name);
                self.err(Diagnostic::error("E1003", name.span, msg));
                return Type::Error;
            }
        };
        let Some(ue) = unit else { return t };
        let Some(u) = self.eval_unit(ue) else { return Type::Error };
        let Type::Num(k, own) = t else {
            if !t.is_error() {
                let mut d =
                    Diagnostic::error("E2006", ue.span, format!("units cannot be attached to `{}`", self.ts(&t)));
                if name.name != "Self" {
                    d = d.help(format!("if `{0}` is always a number, declare it as `{0}: Num`", name.name));
                }
                self.err(d);
            }
            return Type::Error;
        };
        let product = own.try_mul(&u);
        let Some(u) = self.unit_in_range(product, ue.span) else { return Type::Error };
        if !k.allows_units() && !u.is_dimensionless() {
            self.err(
                Diagnostic::error("E2006", ue.span, format!("units cannot be attached to `{}`", k.name()))
                    .help("units are allowed on f32, f64, i32 and i64"),
            );
            return Type::Error;
        }
        Type::Num(k, u)
    }

    // ================================================================ constants
    fn ensure_const(&mut self, id: usize) {
        match self.const_state[id] {
            ConstState::Done => return,
            ConstState::InProgress => {
                let sp = self.const_asts[id].1.name.span;
                let n = self.const_asts[id].1.name.name.clone();
                self.err(Diagnostic::error("E2014", sp, format!("constant `{}` depends on itself", n)));
                return;
            }
            ConstState::Pending => {}
        }
        self.const_state[id] = ConstState::InProgress;
        let (cm, decl) = self.const_asts[id].clone();
        let saved_mod = std::mem::replace(&mut self.cur, cm);
        let ty = self.resolve_type(&decl.ty);
        let saved = std::mem::take(&mut self.fx);
        self.fx.in_const = true;
        let mut e = self.expr(&decl.value, Some(&ty));
        self.coerce(&mut e, &ty, Site::Let);
        self.fx = saved;
        let value = if e.ty.is_error() || ty.is_error() {
            ConstVal::Int(0)
        } else {
            match self.const_eval(&e) {
                Some(v) => v,
                None => {
                    self.err(
                        Diagnostic::error("E2014", decl.value.span, "constant initializer is not a compile-time constant")
                            .note("constants may use literals, other constants, arithmetic, unit conversions, casts and literals of structs/arrays"),
                    );
                    ConstVal::Int(0)
                }
            }
        };
        self.p.consts[id].ty = ty;
        self.p.consts[id].value = value;
        self.const_state[id] = ConstState::Done;
        self.cur = saved_mod;
    }

    pub(crate) fn const_value(&mut self, id: usize) -> ConstVal {
        self.ensure_const(id);
        self.p.consts[id].value.clone()
    }

    pub(crate) fn const_int(&mut self, e: &Expr) -> Option<i128> {
        match self.const_eval(e)? {
            ConstVal::Int(v) => Some(v),
            _ => None,
        }
    }

    /// Compile-time evaluation of an HIR expression.
    pub(crate) fn const_eval(&self, e: &Expr) -> Option<ConstVal> {
        Self::const_eval_in(&self.p, e, false)
    }

    /// The same for later passes. With `parts`, a field or an element of a
    /// constant has a value too; the language does not count these as constant
    /// expressions. A constant is evaluated before an expression mentions it.
    pub(crate) fn const_eval_in(p: &Program, e: &Expr, parts: bool) -> Option<ConstVal> {
        let v = Self::const_eval_exact(p, e, parts)?;
        // every f32 intermediate is rounded, exactly as at run time
        Some(match (v, &e.ty) {
            (ConstVal::Float(f), Type::Num(NumKind::F32, _)) => ConstVal::Float(f as f32 as f64),
            (v, _) => v,
        })
    }

    fn const_eval_exact(p: &Program, e: &Expr, parts: bool) -> Option<ConstVal> {
        use crate::ast::{BinOp as B, UnOp as U};
        if matches!(e.ty, Type::Num(NumKind::Param(..), _)) {
            return None; // how it wraps and rounds depends on the instance
        }
        let wrap = |v: i128, t: &Type| -> i128 {
            match t {
                Type::Num(k, _) if !k.is_soft() && k.is_int() => wrap_int(v, *k),
                _ => v,
            }
        };
        Some(match &e.kind {
            ExprKind::Int(v) => ConstVal::Int(*v),
            ExprKind::Float(v) => ConstVal::Float(*v),
            ExprKind::Bool(b) => ConstVal::Bool(*b),
            ExprKind::Const(id) => p.consts[*id].value.clone(),
            ExprKind::Unary(op, x) => match (op, Self::const_eval_in(p, x, parts)?) {
                (U::Neg, ConstVal::Int(v)) => ConstVal::Int(wrap(-v, &e.ty)),
                (U::Neg, ConstVal::Float(v)) => ConstVal::Float(-v),
                (U::Not, ConstVal::Bool(b)) => ConstVal::Bool(!b),
                (U::Not, ConstVal::Int(v)) => ConstVal::Int(wrap(!v, &e.ty)),
                _ => return None,
            },
            ExprKind::Binary(op, l, r) => {
                let a = Self::const_eval_in(p, l, parts)?;
                let b = Self::const_eval_in(p, r, parts)?;
                match (a, b) {
                    (ConstVal::Int(x), ConstVal::Int(y)) => match op {
                        B::Add => ConstVal::Int(wrap(x.wrapping_add(y), &e.ty)),
                        B::Sub => ConstVal::Int(wrap(x.wrapping_sub(y), &e.ty)),
                        B::Mul => ConstVal::Int(wrap(x.wrapping_mul(y), &e.ty)),
                        B::Div => ConstVal::Int(if y == 0 { 0 } else { wrap(x.wrapping_div(y), &e.ty) }),
                        B::Rem => ConstVal::Int(if y == 0 { 0 } else { wrap(x.wrapping_rem(y), &e.ty) }),
                        B::BitAnd => ConstVal::Int(x & y),
                        B::BitOr => ConstVal::Int(x | y),
                        B::BitXor => ConstVal::Int(x ^ y),
                        // shift counts are masked to the operand width, as at run time
                        B::Shl | B::Shr => {
                            let bits = l.ty.int_kind()?.size() as i128 * 8;
                            let n = (y & (bits - 1)) as u32;
                            ConstVal::Int(if *op == B::Shl { wrap(x << n, &e.ty) } else { x >> n })
                        }
                        B::Eq => ConstVal::Bool(x == y),
                        B::Ne => ConstVal::Bool(x != y),
                        B::Lt => ConstVal::Bool(x < y),
                        B::Le => ConstVal::Bool(x <= y),
                        B::Gt => ConstVal::Bool(x > y),
                        B::Ge => ConstVal::Bool(x >= y),
                        B::And | B::Or => return None,
                    },
                    (ConstVal::Float(x), ConstVal::Float(y)) => match op {
                        B::Add => ConstVal::Float(x + y),
                        B::Sub => ConstVal::Float(x - y),
                        B::Mul => ConstVal::Float(x * y),
                        B::Div => ConstVal::Float(x / y),
                        B::Rem => ConstVal::Float(x % y),
                        B::Eq => ConstVal::Bool(x == y),
                        B::Ne => ConstVal::Bool(x != y),
                        B::Lt => ConstVal::Bool(x < y),
                        B::Le => ConstVal::Bool(x <= y),
                        B::Gt => ConstVal::Bool(x > y),
                        B::Ge => ConstVal::Bool(x >= y),
                        _ => return None,
                    },
                    (ConstVal::Bool(x), ConstVal::Bool(y)) => match op {
                        B::And => ConstVal::Bool(x && y),
                        B::Or => ConstVal::Bool(x || y),
                        B::Eq => ConstVal::Bool(x == y),
                        B::Ne => ConstVal::Bool(x != y),
                        _ => return None,
                    },
                    (ConstVal::Enum(x), ConstVal::Enum(y)) => match op {
                        B::Eq => ConstVal::Bool(x == y),
                        B::Ne => ConstVal::Bool(x != y),
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            ExprKind::Convert(x, f) => match Self::const_eval_in(p, x, parts)? {
                ConstVal::Float(v) if matches!(e.ty, Type::Num(NumKind::F32, _)) => {
                    ConstVal::Float(v * (f.to_f64() as f32) as f64)
                }
                ConstVal::Float(v) => ConstVal::Float(v * f.to_f64()),
                ConstVal::Int(v) => ConstVal::Int(wrap(v.checked_mul(f.as_integer()?)?, &e.ty)),
                _ => return None,
            },
            ExprKind::Method(Method::Value, x, _) => Self::const_eval_in(p, x, parts)?,
            ExprKind::Cast(x) => {
                let v = Self::const_eval_in(p, x, parts)?;
                match (&e.ty, v) {
                    (Type::Num(NumKind::F32, _), ConstVal::Int(i)) => ConstVal::Float(i as f32 as f64),
                    (Type::Num(k, _), ConstVal::Int(i)) if k.is_float() => ConstVal::Float(i as f64),
                    (Type::Num(k, _), ConstVal::Int(i)) => ConstVal::Int(wrap_int(i, *k)),
                    (Type::Num(k, _), ConstVal::Float(f)) if k.is_float() => ConstVal::Float(f),
                    (Type::Num(k, _), ConstVal::Float(f)) => {
                        let (lo, hi) = k.int_range();
                        ConstVal::Int(if f.is_nan() { 0 } else { (f.trunc() as i128).clamp(lo, hi) })
                    }
                    _ => return None,
                }
            }
            ExprKind::Builtin(b, args) => {
                let vals: Option<Vec<ConstVal>> = args.iter().map(|a| Self::const_eval_in(p, a, parts)).collect();
                let vals = vals?;
                let f = |v: &ConstVal| match v {
                    ConstVal::Float(x) => Some(*x),
                    ConstVal::Int(x) => Some(*x as f64),
                    _ => None,
                };
                let is_int = matches!(vals.first(), Some(ConstVal::Int(_)));
                let res = match b {
                    Builtin::Abs => match &vals[0] {
                        ConstVal::Int(x) => return Some(ConstVal::Int(wrap(x.abs(), &e.ty))),
                        v => f(v)?.abs(),
                    },
                    Builtin::Min | Builtin::Max | Builtin::Clamp if is_int => {
                        let xs: Vec<i128> =
                            vals.iter().map(|v| if let ConstVal::Int(x) = v { *x } else { 0 }).collect();
                        return Some(ConstVal::Int(match b {
                            Builtin::Min => xs[0].min(xs[1]),
                            Builtin::Max => xs[0].max(xs[1]),
                            _ if xs[0] < xs[1] => xs[1],
                            _ => xs[0].min(xs[2]),
                        }));
                    }
                    // same comparisons as the runtime helpers (NaN, `lo > hi`)
                    Builtin::Min | Builtin::Max => {
                        let (x, y) = (f(&vals[0])?, f(&vals[1])?);
                        let first = if *b == Builtin::Min { x < y } else { x > y };
                        if first {
                            x
                        } else {
                            y
                        }
                    }
                    Builtin::Clamp => {
                        let (x, lo, hi) = (f(&vals[0])?, f(&vals[1])?, f(&vals[2])?);
                        if x < lo {
                            lo
                        } else if x > hi {
                            hi
                        } else {
                            x
                        }
                    }
                    Builtin::Sqrt => f(&vals[0])?.sqrt(),
                    Builtin::Sin => f(&vals[0])?.sin(),
                    Builtin::Cos => f(&vals[0])?.cos(),
                    Builtin::Tan => f(&vals[0])?.tan(),
                    Builtin::Atan2 => f(&vals[0])?.atan2(f(&vals[1])?),
                };
                ConstVal::Float(res)
            }
            ExprKind::StructLit(_, fs) => {
                let mut vs = Vec::new();
                for f in fs {
                    vs.push(Self::const_eval_in(p, f, parts)?);
                }
                ConstVal::Struct(vs)
            }
            ExprKind::ArrayLit(xs) => {
                let mut vs = Vec::new();
                for x in xs {
                    vs.push(Self::const_eval_in(p, x, parts)?);
                }
                ConstVal::Array(vs)
            }
            ExprKind::ArrayRepeat(x, n) => ConstVal::Array(vec![Self::const_eval_in(p, x, parts)?; *n as usize]),
            ExprKind::EnumVariant(_, v) => ConstVal::Enum(*v),
            ExprKind::FsmNew(i) => ConstVal::Enum(p.fsms[*i].initial),
            ExprKind::None => ConstVal::None,
            ExprKind::RingNew => ConstVal::EmptyRing,
            ExprKind::Some(x) => ConstVal::Some(Box::new(Self::const_eval_in(p, x, parts)?)),
            ExprKind::If(c, t, els) => {
                let c = Self::const_eval_in(p, c, parts)?;
                if c == ConstVal::Bool(true) {
                    if !t.stmts.is_empty() {
                        return None;
                    }
                    Self::const_eval_in(p, t.tail.as_ref()?, parts)?
                } else {
                    Self::const_eval_in(p, els.as_ref()?, parts)?
                }
            }
            ExprKind::Block(b) if b.stmts.is_empty() => Self::const_eval_in(p, b.tail.as_ref()?, parts)?,
            ExprKind::Field(..) | ExprKind::Index(..) if parts => Self::const_part(p, e)?.clone(),
            _ => return None,
        })
    }

    fn const_part<'p>(p: &'p Program, e: &Expr) -> Option<&'p ConstVal> {
        match &e.kind {
            ExprKind::Const(id) => Some(&p.consts[*id].value),
            ExprKind::Field(b, i) => match Self::const_part(p, b)? {
                ConstVal::Struct(vs) => vs.get(*i),
                _ => None,
            },
            ExprKind::Index(b, i) => match (Self::const_part(p, b)?, Self::const_eval_in(p, i, true)?) {
                (ConstVal::Array(vs), ConstVal::Int(i)) => vs.get(usize::try_from(i).ok()?),
                _ => None,
            },
            _ => None,
        }
    }

    // ================================================================ signatures
    pub(crate) fn fn_sig(
        &mut self,
        name: &ast::Ident,
        params: &[ast::Param],
        ret: Option<&ast::TypeExpr>,
        attrs: &[ast::Attr],
        is_extern: bool,
        span: Span,
    ) -> FnDef {
        let mut ps: Vec<ParamSig> = Vec::new();
        let mut locals = Vec::new();
        for p in params {
            self.ident_ok(&p.name.name, p.name.span);
            let ty = self.resolve_type(&p.ty);
            if ps.iter().any(|q| q.name == p.name.name) {
                self.err(Diagnostic::error(
                    "E1002",
                    p.name.span,
                    format!("parameter `{}` is declared more than once", p.name.name),
                ));
            }
            if matches!(ty, Type::Void) {
                self.err(Diagnostic::error("E2001", p.ty.span, "parameters cannot have type `()`"));
            }
            self.note_variable(&p.name, &ty, p.mutable, LocalKind::Param, false);
            ps.push(ParamSig { name: p.name.name.clone(), ty: ty.clone(), mutable: p.mutable, span: p.span });
            locals.push(Local {
                name: p.name.name.clone(),
                ty,
                mutable: p.mutable,
                by_ref: p.mutable,
                kind: LocalKind::Param,
                span: p.name.span,
            });
        }
        let ret = ret.map(|t| self.resolve_type(t)).unwrap_or(Type::Void);
        let fattrs = self.fn_attrs(attrs, is_extern);
        if fattrs.isr_priority.is_some() && (!ps.is_empty() || ret != Type::Void || fattrs.is_task) {
            self.err(
                Diagnostic::error(
                    "E4006",
                    name.span,
                    format!(
                        "interrupt handler `{}` must take no parameters, return `()`, and not be a `@task`",
                        name.name
                    ),
                )
                .help("share data with the rest of the program through `static mut` items"),
            );
        }
        if fattrs.is_task && (ps.len() > 1 || ps.iter().any(|p| !p.mutable)) {
            self.err(
                Diagnostic::error(
                    "E4006",
                    name.span,
                    format!("task `{}` may take at most one parameter, and it must be `mut` (its state)", name.name),
                )
                .help("tasks are invoked by the scheduler with a pointer to their state: `fn t(mut s: State)`"),
            );
        }
        if fattrs.is_task && ret != Type::Void {
            self.err(Diagnostic::error("E4006", name.span, format!("task `{}` must return `()`", name.name)));
        }
        FnDef {
            name: if is_extern { name.name.clone() } else { self.qual(&name.name) },
            name_span: name.span,
            params: ps,
            ret,
            contracts: Vec::new(),
            attrs: fattrs,
            is_extern,
            span,
            instance_of: None,
            locals,
            body: None,
        }
    }

    /// Resolves a `where` clause against the parameters of `def`.
    pub(crate) fn contracts(&mut self, clauses: &[ast::StateClause], def: &FnDef) -> Vec<Contract> {
        let mut out: Vec<Contract> = Vec::new();
        for c in clauses {
            let shown = c.place.iter().map(|x| x.name.as_str()).collect::<Vec<_>>().join(".");
            let base = &c.place[0];
            if ide::is_cursor(base) {
                self.complete_parameter(def);
            }
            let Some(param) = def.params.iter().position(|p| p.name == base.name) else {
                let mut d =
                    Diagnostic::error("E1001", base.span, format!("no parameter `{}` in this function", base.name))
                        .note("a `where` clause describes the state machines among the parameters");
                if let Some(s) = suggest(&base.name, def.params.iter().map(|p| p.name.as_str())) {
                    d = d.help(format!("did you mean `{}`?", s));
                }
                self.err(d);
                continue;
            };
            let mut ty = def.params[param].ty.clone();
            self.note(base.span, def.locals[param].span, Some(&ty));
            let mut path = Vec::new();
            for f in &c.place[1..] {
                let field = match &ty {
                    Type::Struct(i) => {
                        let s = &self.p.structs[*i];
                        s.fields.iter().position(|(n, _)| *n == f.name).map(|k| (k, s.fields[k].1.clone()))
                    }
                    _ => None,
                };
                let Some((k, t)) = field else {
                    if !ty.is_error() {
                        let msg = format!("type `{}` has no field `{}`", self.ts(&ty), f.name);
                        self.err(Diagnostic::error("E1004", f.span, msg));
                    }
                    ty = Type::Error;
                    break;
                };
                if let Type::Struct(i) = ty {
                    self.note_member(f, self.p.structs[i].span, Some(&t));
                }
                path.push(PathElem::Field(k));
                ty = t;
            }
            let fsm = match ty {
                Type::Fsm(i) => i,
                Type::Error => continue,
                other => {
                    let msg = format!("`{}` must be a state machine, found `{}`", shown, self.ts(&other));
                    self.err(Diagnostic::error("E2001", c.span, msg));
                    continue;
                }
            };
            let all = self.p.fsms[fsm].all_states();
            let (Some(entry), Some(exit)) = (
                c.entry.as_ref().map_or(Some(all), |s| self.state_bits(fsm, s, c.span)),
                c.exit.as_ref().map_or(Some(0), |s| self.state_bits(fsm, s, c.span)),
            ) else {
                continue;
            };
            let wrong = if out.iter().any(|o| o.param == param && o.path == path) {
                Some(format!("`{}` is described more than once", shown))
            } else if def.attrs.is_task {
                Some("a `@task` cannot have a `where` clause: the scheduler calls it, in whatever state".to_string())
            } else if c.exit.is_some() && !def.params[param].mutable {
                Some(format!("`{}` is passed by value, so its state in the caller cannot change", shown))
            } else if c.entry.is_none() && c.exit.is_none() {
                Some(format!("`{} in _` says nothing", shown))
            } else {
                None
            };
            if let Some(msg) = wrong {
                self.err(Diagnostic::error("E4109", c.span, msg));
                continue;
            }
            let exit = c.exit.is_some().then_some(exit);
            out.push(Contract { param, path, fsm, entry, exit, shown, span: c.span });
        }
        out
    }

    fn state_bits(&mut self, fsm: usize, states: &[Vec<ast::Ident>], sp: Span) -> Option<u64> {
        let mut bits = 0;
        for s in states {
            let i = self.state_named(fsm, s, sp).filter(|i| *i < MAX_STATES)?;
            if bits & (1 << i) != 0 {
                let at = s[s.len() - 1].span;
                let msg = format!("state `{}` is listed twice", self.p.fsms[fsm].states[i]);
                self.err(Diagnostic::error("E4109", at, msg));
            }
            bits |= 1 << i;
        }
        Some(bits)
    }

    /// The constant frequency of a `rate = ..` argument, in Hz.
    fn rate(&mut self, rate: &ast::Expr, what: &str) -> Option<f64> {
        let saved = std::mem::take(&mut self.fx);
        self.fx.in_const = true;
        let mut e = self.expr(rate, None);
        self.finish(&mut e);
        self.fx = saved;
        let val = match self.const_eval(&e) {
            Some(ConstVal::Float(f)) => Some(f),
            Some(ConstVal::Int(i)) => Some(i as f64),
            _ => None,
        };
        match (&e.ty, val) {
            (Type::Num(_, u), Some(v)) if u.is_frequency() && v > 0.0 => return Some(v * u.scale.to_f64()),
            (Type::Num(_, u), Some(_)) if !u.is_frequency() => {
                let msg = format!("{} rate must be a frequency, found `{}`", what, self.ts(&e.ty));
                self.err(Diagnostic::error("E4006", rate.span, msg).help("use `Hz` or `kHz`, e.g. `rate = 400[Hz]`"));
            }
            (Type::Error, _) => {}
            _ => {
                let msg = format!("{} rate must be a positive compile-time constant frequency", what);
                self.err(Diagnostic::error("E4006", rate.span, msg));
            }
        }
        None
    }

    fn fn_attrs(&mut self, attrs: &[ast::Attr], is_extern: bool) -> FnAttrs {
        let mut out = FnAttrs::default();
        let mut seen: Vec<String> = Vec::new();
        for a in attrs {
            let n = a.name.name.as_str();
            if seen.iter().any(|s| s == n) {
                self.err(Diagnostic::error("E0102", a.span, format!("duplicate attribute `@{}`", n)));
                continue;
            }
            seen.push(n.to_string());
            match n {
                "realtime" => {
                    if a.has_parens {
                        self.err(Diagnostic::error("E0102", a.span, "`@realtime` takes no arguments"));
                    }
                    out.realtime = true;
                }
                "stack_max" => {
                    let v = match a.args.as_slice() {
                        [ast::AttrArg { key: None, value }] => match &value.kind {
                            ast::ExprKind::Int(v, None) if *v > 0 => Some(*v as u64),
                            _ => None,
                        },
                        _ => None,
                    };
                    match v {
                        Some(v) => out.stack_max = Some((v, a.span)),
                        None => self.err(
                            Diagnostic::error("E4006", a.span, "`@stack_max` requires a positive integer byte count")
                                .help("write e.g. `@stack_max(512)`"),
                        ),
                    }
                    if !is_extern {
                        out.realtime = true;
                    }
                }
                "wcet_max" => {
                    let v = match a.args.as_slice() {
                        [ast::AttrArg { key: None, value }] => match &value.kind {
                            ast::ExprKind::Int(v, None) if *v > 0 => Some(*v as u64),
                            _ => None,
                        },
                        _ => None,
                    };
                    match v {
                        Some(v) => out.wcet_max = Some((v, a.span)),
                        None => self.err(
                            Diagnostic::error("E4006", a.span, "`@wcet_max` requires a positive integer cycle count")
                                .help("write e.g. `@wcet_max(2000)`"),
                        ),
                    }
                    if !is_extern {
                        out.realtime = true;
                    }
                }
                "isr" => {
                    if is_extern {
                        self.err(Diagnostic::error("E0102", a.span, "`@isr` cannot be applied to extern functions"));
                        continue;
                    }
                    let get = |name: &str| {
                        let mut found = a.args.iter().filter(|x| x.key.as_ref().is_some_and(|k| k.name == name));
                        found.next().map(|x| &x.value)
                    };
                    let (prio, rate) = (get("priority"), get("rate"));
                    let known = usize::from(prio.is_some()) + usize::from(rate.is_some());
                    match prio.map(|v| &v.kind) {
                        Some(ast::ExprKind::Int(v, None)) if (1..=255).contains(v) && a.args.len() == known => {
                            out.isr_priority = Some(*v as u32)
                        }
                        _ => self.err(
                            Diagnostic::error("E4006", a.span, "`@isr` requires `priority = N` with N in 1..=255")
                                .help("higher numbers preempt lower ones, e.g. `@isr(priority = 3)`")
                                .help("`rate = X[Hz]` can say how often the interrupt comes at most"),
                        ),
                    }
                    if let Some(rate) = rate {
                        out.isr_rate_hz = self.rate(rate, "interrupt");
                    }
                    out.realtime = true;
                }
                "task" => {
                    if is_extern {
                        self.err(Diagnostic::error("E0102", a.span, "`@task` cannot be applied to extern functions"));
                        continue;
                    }
                    out.is_task = true;
                    out.realtime = true;
                    let rate = match a.args.as_slice() {
                        [ast::AttrArg { key: Some(k), value }] if k.name == "rate" => Some(value),
                        _ => None,
                    };
                    let Some(rate) = rate else {
                        self.err(
                            Diagnostic::error("E4006", a.span, "`@task` requires a rate argument")
                                .help("write e.g. `@task(rate = 400[Hz])`"),
                        );
                        continue;
                    };
                    out.task_rate_hz = self.rate(rate, "task");
                }
                "test" => {
                    if a.has_parens {
                        self.err(Diagnostic::error("E0102", a.span, "`@test` takes no arguments"));
                    }
                    if is_extern {
                        self.err(Diagnostic::error("E0102", a.span, "`@test` cannot be applied to extern functions"));
                        continue;
                    }
                    if attrs.len() > 1 {
                        self.err(
                            Diagnostic::error("E0102", a.span, "`@test` cannot be combined with other attributes")
                                .help("call the function that has them from the test"),
                        );
                    }
                    out.test = true;
                }
                _ => {
                    let mut d = Diagnostic::error("E0102", a.name.span, format!("unknown attribute `@{}`", n));
                    if let Some(s) =
                        suggest(n, ["realtime", "stack_max", "task", "isr", "wcet_max", "test"].into_iter())
                    {
                        d = d.help(format!("did you mean `@{}`?", s));
                    }
                    self.err(d);
                }
            }
        }
        out
    }

    pub(crate) fn check_body(&mut self, fid: usize, body: &ast::Block) {
        let f = &self.p.fns[fid];
        let ret = f.ret.clone();
        let mut fx = FnCtx { locals: f.locals.clone(), ret: ret.clone(), test: f.attrs.test, ..FnCtx::default() };
        for (i, l) in f.locals.iter().enumerate() {
            fx.scopes[0].insert(l.name.clone(), i);
        }
        self.fx = fx;
        let errors = self.d.items.len();
        let expected = if ret == Type::Void { Type::Void } else { ret.clone() };
        let mut b = self.block(body, Some(&expected));
        if ret != Type::Void && !ret.is_error() {
            let tail_is_value = b.tail.as_ref().is_some_and(|t| t.ty != Type::Void);
            match &mut b.tail {
                Some(_) if tail_is_value => self.coerce_block(&mut b, &ret, Site::Return),
                _ => {
                    if b.ty != Type::Never {
                        let end = Span { lo: body.span.hi.saturating_sub(1), hi: body.span.hi };
                        let name = self.p.fns[fid].name.clone();
                        let d = Diagnostic::error(
                            "E2013",
                            end,
                            format!("function `{}` may reach its end without returning a `{}`", name, self.ts(&ret)),
                        )
                        .label("control can reach here")
                        .secondary(self.p.fns[fid].name_span, "function declared here");
                        self.err(d);
                    }
                }
            }
        }
        let mut spans = Vec::new();
        if self.d.items.len() == errors {
            diverging_block(&b, &mut spans);
        }
        if cfg!(debug_assertions) && !self.d.has_errors() && spans.is_empty() {
            visit_block(&b, &mut |e| assert_settled(e));
        }
        for sp in spans {
            self.err(no_value(sp));
        }
        self.note_types(&b);
        let fx = std::mem::take(&mut self.fx);
        let f = &mut self.p.fns[fid];
        f.locals = fx.locals;
        f.body = Some(b);
    }

    // ================================================================ locals
    pub(crate) fn declare(&mut self, name: &str, ty: Type, mutable: bool, kind: LocalKind, span: Span) -> usize {
        self.ident_ok(name, span);
        let id = self.fx.locals.len();
        self.fx.locals.push(Local { name: name.to_string(), ty, mutable, by_ref: false, kind, span });
        self.fx.scopes.last_mut().unwrap().insert(name.to_string(), id);
        id
    }

    pub(crate) fn lookup(&self, name: &str) -> Option<usize> {
        self.fx.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }

    // ================================================================ coercion
    fn compat(&self, have: &Type, want: &Type) -> Compat {
        match (have, want) {
            (Type::Error, _) | (_, Type::Error) | (Type::Never, _) => Compat::Ok,
            (Type::Num(hk, hu), Type::Num(wk, wu)) => {
                let kind_ok = hk == wk || *hk == NumKind::IntLit || (*hk == NumKind::FloatLit && wk.is_float());
                if !kind_ok {
                    Compat::Kind
                } else if hu != wu {
                    Compat::Unit
                } else {
                    Compat::Ok
                }
            }
            (Type::Array(a, n), Type::Array(b, m)) | (Type::RingBuf(a, n), Type::RingBuf(b, m)) => {
                if n != m {
                    Compat::Kind
                } else {
                    self.compat(a, b)
                }
            }
            (Type::Option(a), Type::Option(b)) => self.compat(a, b),
            (Type::Result(a, b), Type::Result(c, d)) => match self.compat(a, c) {
                Compat::Ok => self.compat(b, d),
                other => other,
            },
            (a, b) => {
                if a == b {
                    Compat::Ok
                } else {
                    Compat::Kind
                }
            }
        }
    }

    pub(crate) fn unit_mismatch_diag(
        &self,
        code: &'static str,
        span: Span,
        have: &Type,
        want: &Type,
        msg: String,
    ) -> Diagnostic {
        let mut d = Diagnostic::error(code, span, msg);
        if let (Some(hu), Some(wu)) = (num_unit(have), num_unit(want)) {
            if hu.same_dims(&wu) {
                d = d.help(format!("convert explicitly with `.to[{}]()`", wu));
            } else if hu.has_params() || wu.has_params() {
                for (id, _) in hu.params().chain(wu.params()) {
                    let n = symbols::name(id);
                    let (note, help) = if symbols::own_unit(id).has_params() {
                        let help = format!("for numbers without a unit, declare `{}: Num[1]` or `{}: Float[1]`", n, n);
                        (format!("`{}` may have any unit, written `unit({})` here", n, n), Some(help))
                    } else {
                        (format!("`{}` may be any unit", n), None)
                    };
                    if !d.notes.contains(&note) {
                        d = d.note(note);
                        d.help.extend(help);
                    }
                }
            } else {
                d = d.note(format!(
                    "dimensions differ: `{}` is {} but `{}` is {}",
                    hu,
                    hu.dimension_formula(),
                    wu,
                    wu.dimension_formula()
                ));
            }
        }
        d
    }

    /// Check that `e` can be used where `want` is required, fixing literal types.
    pub(crate) fn coerce(&mut self, e: &mut Expr, want: &Type, site: Site) -> bool {
        match self.compat(&e.ty, want) {
            Compat::Ok => {
                self.retype(e, want);
                true
            }
            Compat::Kind => {
                let msg = format!("mismatched types: expected `{}`, found `{}`", self.ts(want), self.ts(&e.ty));
                let mut d =
                    Diagnostic::error("E2001", e.span, msg).label(format!("{} has the wrong type", site.what()));
                if let (Type::Num(hk, _), Type::Num(wk, _)) = (&e.ty, want) {
                    if !hk.is_soft() && hk != wk {
                        d = d.help(format!("Tachyon has no implicit conversions; use `as {}`", wk.name()));
                    }
                }
                self.err(d);
                false
            }
            Compat::Unit => {
                let msg = format!("unit mismatch: expected `{}`, found `{}`", self.ts(want), self.ts(&e.ty));
                let d = self.unit_mismatch_diag("E2003", e.span, &e.ty, want, msg).label(format!(
                    "{} has unit `{}`",
                    site.what(),
                    num_unit(&e.ty).unwrap_or_default()
                ));
                self.err(d);
                false
            }
        }
    }

    pub(crate) fn coerce_block(&mut self, b: &mut Block, want: &Type, site: Site) {
        if let Some(t) = &mut b.tail {
            if b.ty != Type::Never {
                self.coerce(t, want, site);
                if !t.ty.is_error() && t.ty != Type::Never {
                    b.ty = want.clone();
                }
            }
        }
    }

    /// Default every remaining literal type (`{integer}` → i32, `{float}` → f64).
    pub(crate) fn finish(&mut self, e: &mut Expr) {
        let d = e.ty.defaulted();
        if d != e.ty {
            self.retype(e, &d);
        }
    }

    fn retype_block(&mut self, b: &mut Block, want: &Type) {
        if let Some(t) = &mut b.tail {
            self.retype(t, want);
        }
        if b.ty.is_soft() {
            b.ty = want.clone();
        }
    }

    /// Push a (compatible) concrete type into a soft-typed expression tree.
    /// An integer literal can become a float, but not what `<<` or `&` makes of it.
    fn only_for_integers(&mut self, op: &str, k: NumKind, span: Span) {
        let msg = format!("mismatched types: `{}` gives an integer, but `{}` is needed here", op, k.name());
        let help = format!("convert the result: `(..) as {}`", k.name());
        let d = Diagnostic::error("E2001", span, msg);
        self.err(if k.is_soft() { d.help("convert the result with `as`") } else { d.help(help) });
    }

    pub(crate) fn retype(&mut self, e: &mut Expr, want: &Type) {
        use crate::ast::BinOp as B;
        if !e.ty.is_soft() || matches!(want, Type::Error | Type::Never) || e.ty == *want {
            return;
        }
        let want_kind = match want {
            Type::Num(k, _) => Some(*k),
            _ => None,
        };
        let was_int = e.ty.int_kind().is_some(); // else it is reported already
        let sub = |x: &Expr, k: NumKind| Type::Num(k, num_unit(&x.ty).unwrap_or_default());
        match &mut e.kind {
            ExprKind::Int(v) => {
                if let Some(k) = want_kind {
                    if k.is_float() {
                        e.kind = ExprKind::Float(*v as f64);
                    } else if !k.is_soft() {
                        let (lo, hi) = k.int_range();
                        if *v < lo || *v > hi {
                            let d = Diagnostic::error(
                                "E0003",
                                e.span,
                                format!("literal `{}` does not fit in `{}` (range {}..={})", v, k.name(), lo, hi),
                            );
                            self.err(d);
                        }
                    }
                }
            }
            ExprKind::Unary(op, x) => {
                if let (crate::ast::UnOp::Not, Some(k)) = (*op, want_kind.filter(|k| was_int && !k.is_int())) {
                    self.only_for_integers("!", k, e.span);
                }
                self.retype(x, want)
            }
            ExprKind::Binary(op, l, r) => {
                if let Some(k) = want_kind {
                    let bits = matches!(op, B::Shl | B::Shr | B::BitAnd | B::BitOr | B::BitXor);
                    if bits && was_int && !k.is_int() {
                        self.only_for_integers(op.symbol(), k, e.span);
                    }
                    match op {
                        B::Shl | B::Shr => {
                            let t = sub(l, k);
                            self.retype(l, &t)
                        }
                        B::Add | B::Sub | B::Mul | B::Div | B::Rem | B::BitAnd | B::BitOr | B::BitXor => {
                            let tl = sub(l, k);
                            let tr = sub(r, k);
                            self.retype(l, &tl);
                            self.retype(r, &tr);
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Convert(x, factor) => {
                if let Some(k) = want_kind {
                    let (t, factor) = (sub(x, k), *factor);
                    self.retype(x, &t);
                    if k.is_int() && !k.is_soft() {
                        self.int_factor_fits(factor, k, e.span);
                    }
                }
            }
            ExprKind::Method(Method::Value, x, _) => {
                if let Some(k) = want_kind {
                    let t = sub(x, k);
                    self.retype(x, &t);
                }
            }
            ExprKind::Builtin(_, args) => {
                if let Some(k) = want_kind {
                    for a in args.iter_mut() {
                        let t = sub(a, k);
                        self.retype(a, &t);
                    }
                }
            }
            ExprKind::If(_, t, els) => {
                self.retype_block(t, want);
                if let Some(x) = els {
                    self.retype(x, want);
                }
            }
            ExprKind::Match(_, arms) => {
                for a in arms.iter_mut() {
                    self.retype(&mut a.body, want);
                }
            }
            ExprKind::Block(b) => self.retype_block(b, want),
            ExprKind::Some(x) => {
                if let Type::Option(t) = want {
                    self.retype(x, t);
                }
            }
            ExprKind::Ok(x) => {
                if let Type::Result(t, _) = want {
                    self.retype(x, t);
                }
            }
            ExprKind::Err(x) => {
                if let Type::Result(_, t) = want {
                    self.retype(x, t);
                }
            }
            ExprKind::ArrayLit(xs) => {
                if let Type::Array(t, _) = want {
                    for x in xs.iter_mut() {
                        self.retype(x, t);
                    }
                }
            }
            ExprKind::ArrayRepeat(x, _) => {
                if let Type::Array(t, _) = want {
                    self.retype(x, t);
                }
            }
            ExprKind::Index(x, _) => {
                if let Type::Array(_, n) = x.ty {
                    self.retype(x, &Type::Array(Box::new(want.clone()), n));
                }
            }
            ExprKind::Method(Method::ArrGet | Method::RbGet | Method::RbLatest | Method::RbAverage, x, _) => {
                let recv = match (&x.ty, want) {
                    (Type::Array(_, n), Type::Option(t)) => Some(Type::Array(t.clone(), *n)),
                    (Type::RingBuf(_, n), Type::Option(t)) => Some(Type::RingBuf(t.clone(), *n)),
                    _ => None,
                };
                if let Some(t) = recv {
                    self.retype(x, &t);
                }
            }
            ExprKind::Method(Method::OptUnwrapOr | Method::ResUnwrapOr, x, args) => {
                let recv = match &x.ty {
                    Type::Result(_, err) => Type::Result(Box::new(want.clone()), err.clone()),
                    _ => Type::Option(Box::new(want.clone())),
                };
                self.retype(x, &recv);
                for a in args.iter_mut() {
                    self.retype(a, want);
                }
            }
            _ => {}
        }
        e.ty = want.clone();
    }
}

pub(crate) fn num_unit(t: &Type) -> Option<Unit> {
    match t {
        Type::Num(_, u) => Some(*u),
        _ => None,
    }
}

/// Two's-complement wrap of `v` into the range of integer kind `k`.
pub(crate) fn wrap_int(v: i128, k: NumKind) -> i128 {
    let bits = k.size() * 8;
    let m = 1i128 << bits;
    let mut r = v.rem_euclid(m);
    if k.is_signed() && r >= m / 2 {
        r -= m;
    }
    r
}

/// The join of two numeric kinds (literal kinds adopt concrete ones).
/// Whether a number of literals is an integer in any place, because it is made
/// with an operator for bits.
pub(crate) fn has_bits(e: &Expr) -> bool {
    use crate::ast::BinOp as B;
    if !e.ty.is_soft() {
        return false;
    }
    let tail = |b: &Block| b.tail.as_ref().is_some_and(|t| has_bits(t));
    match &e.kind {
        ExprKind::Unary(crate::ast::UnOp::Not, _) => true,
        ExprKind::Binary(B::Shl | B::Shr | B::BitAnd | B::BitOr | B::BitXor, ..) => true,
        ExprKind::Binary(_, l, r) => has_bits(l) || has_bits(r),
        ExprKind::Unary(_, x) | ExprKind::Convert(x, _) | ExprKind::Method(Method::Value, x, _) => has_bits(x),
        ExprKind::Builtin(_, xs) => xs.iter().any(has_bits),
        ExprKind::Block(b) => tail(b),
        ExprKind::If(_, t, els) => tail(t) || els.as_ref().is_some_and(|x| has_bits(x)),
        ExprKind::Match(_, arms) => arms.iter().any(|a| has_bits(&a.body)),
        _ => false,
    }
}

pub(crate) fn join_kind(a: NumKind, b: NumKind) -> Option<NumKind> {
    use NumKind::*;
    if a == b {
        return Some(a);
    }
    match (a, b) {
        (IntLit, k) | (k, IntLit) => Some(k),
        (FloatLit, k) | (k, FloatLit) if k.is_float() => Some(k),
        _ => None,
    }
}

/// Every literal must have a concrete type once a body is checked: the code
/// generator would silently pick the default for one that does not.
fn assert_settled(e: &Expr) {
    assert!(!e.ty.is_soft(), "the literal type `{:?}` was never settled at {:?}", e.ty, e.span);
    visit_children(e, &mut |c| assert_settled(c));
}

// ------------------------------------------------------------ E2018

pub(crate) fn no_value(sp: Span) -> Diagnostic {
    Diagnostic::error("E2018", sp, "this expression never produces a value")
        .label("control always leaves here")
        .help("make the `return`, `break` or `continue` a statement of its own")
}

/// Collects operands of type `!`. Only statements, block tails, branches and
/// the operand of `return` may diverge; anywhere else a value is needed.
fn diverging_expr(e: &Expr, out: &mut Vec<Span>) {
    match &e.kind {
        ExprKind::If(c, t, els) => {
            diverging_operand(c, out);
            diverging_block(t, out);
            if let Some(x) = els {
                diverging_expr(x, out);
            }
        }
        ExprKind::Match(s, arms) => {
            diverging_operand(s, out);
            arms.iter().for_each(|a| diverging_expr(&a.body, out));
        }
        ExprKind::Block(b) => diverging_block(b, out),
        ExprKind::Return(Some(v)) => diverging_expr(v, out),
        _ => visit_children(e, &mut |c| diverging_operand(c, out)),
    }
}

fn diverging_operand(e: &Expr, out: &mut Vec<Span>) {
    if e.ty == Type::Never {
        out.push(e.span);
    } else {
        diverging_expr(e, out);
    }
}

fn diverging_block(b: &Block, out: &mut Vec<Span>) {
    for s in &b.stmts {
        match s {
            Stmt::Let(_, e) => diverging_operand(e, out),
            Stmt::Expr(e) => diverging_expr(e, out),
            Stmt::While { cond, body, .. } => {
                diverging_operand(cond, out);
                diverging_block(body, out);
            }
            Stmt::For { start, end, body, .. } => {
                diverging_operand(start, out);
                diverging_operand(end, out);
                diverging_block(body, out);
            }
            Stmt::Loop { body, .. } | Stmt::Critical { body, .. } => diverging_block(body, out),
        }
    }
    if let Some(t) = &b.tail {
        diverging_expr(t, out);
    }
}

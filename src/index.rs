//! What the names in a program stand for, and the types of its expressions.
//! The checker records this for editors; the compiler itself does not need it.

use std::collections::{BTreeMap, HashMap};

use crate::ast;
use crate::check::Module;
use crate::diag::{SourceMap, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Module,
    Function,
    Method,
    Extern,
    Struct,
    Enum,
    Fsm,
    Trait,
    Const,
    Static,
    Field,
    Variant,
    State,
    Param,
    Local,
    TypeParam,
    UnitParam,
    SizeParam,
    /// These are only suggested: nothing declares them.
    BuiltinType,
    Unit,
}

/// A declaration. Its key is the place of the name in it.
#[derive(Clone, Debug)]
pub struct Def {
    pub kind: Kind,
    pub name: String,
    /// The part that describes it: all but the body.
    pub head: Span,
    /// All of it, with its attributes.
    pub full: Span,
    pub mutable: bool,
    /// A function that `tyc test` runs.
    pub test: bool,
    /// The type of a parameter or variable.
    pub ty: Option<String>,
    /// The type or trait that it belongs to.
    pub owner: Option<Span>,
}

/// A name that stands for a declaration.
#[derive(Clone, Debug)]
pub struct Use {
    pub def: Span,
    /// Its type at this place. That of a field of a generic struct depends on it.
    pub ty: Option<String>,
}

/// One suggestion for an unfinished name.
#[derive(Clone, Debug, PartialEq)]
pub struct Candidate {
    pub name: String,
    pub kind: Kind,
    /// Its type or signature.
    pub detail: String,
    /// What a call of it needs, such as `mut state`; for functions.
    pub args: Option<Vec<String>>,
    pub def: Option<Span>,
}

/// What an unfinished name can become.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// An expression, which can also begin with a keyword.
    Value,
    Type,
    Unit,
    /// After `.`, `::` or `->`, in a pattern or a struct literal.
    Member,
    /// The bound of a type parameter.
    Bound,
}

#[derive(Clone, Debug)]
pub struct Completion {
    pub place: Place,
    pub items: Vec<Candidate>,
}

/// This name stands for the one that is being typed.
pub const CURSOR: &str = "tyc_cursor_here";

#[derive(Clone, Default, Debug)]
pub struct Index {
    pub defs: BTreeMap<Span, Def>,
    pub uses: BTreeMap<Span, Use>,
    /// Names of units.
    pub units: BTreeMap<Span, String>,
    /// Expressions and their types.
    pub types: Vec<(Span, String)>,
    /// Variables without a written type.
    pub inferred: Vec<(Span, String)>,
    /// A function in an `impl` of a trait, and the one it implements.
    pub implements: BTreeMap<Span, Span>,
    /// The path in an `import`, and the module it loads.
    pub imports: Vec<(Span, usize)>,
    pub completion: Option<Completion>,
    /// Fields, variants and states: by the name of the type, and their own.
    members: HashMap<(Span, String), Span>,
    /// Names of imported modules, by the importing module.
    aliases: HashMap<(usize, String), Span>,
    /// Generic parameters: where they hold, their name and declaration.
    params: Vec<(Span, String, Span)>,
}

impl Index {
    /// All declarations outside function bodies.
    pub fn new(mods: &[Module]) -> Index {
        let mut ix = Index::default();
        for (mi, m) in mods.iter().enumerate() {
            for item in &m.ast.items {
                ix.item(mi, m, item);
            }
        }
        ix
    }

    pub fn define(&mut self, at: Span, def: Def) {
        self.defs.entry(at).or_insert(def);
    }

    fn simple(&mut self, name: &ast::Ident, kind: Kind, full: Span, owner: Option<Span>) {
        let def = Def { kind, name: name.name.clone(), head: full, full, mutable: false, test: false, ty: None, owner };
        self.define(name.span, def);
    }

    fn member(&mut self, owner: &ast::Ident, name: &ast::Ident, kind: Kind, full: Span) {
        self.members.entry((owner.span, name.name.clone())).or_insert(name.span);
        self.simple(name, kind, full, Some(owner.span));
    }

    fn generics(&mut self, within: Span, ps: &[ast::GenericParam], owner: &ast::Ident) {
        for p in ps {
            let kind = match p.kind {
                ast::GenericParamKind::Type { .. } => Kind::TypeParam,
                ast::GenericParamKind::Unit => Kind::UnitParam,
                ast::GenericParamKind::Const => Kind::SizeParam,
            };
            let mut full = p.name.span;
            if let ast::GenericParamKind::Type { bounds } = &p.kind {
                full = bounds.iter().fold(full, |sp, b| sp.to(b.span));
            }
            self.params.push((within, p.name.name.clone(), p.name.span));
            self.simple(&p.name, kind, full, Some(owner.span));
        }
    }

    fn function(&mut self, f: &ast::FnDecl, owner: Option<&ast::Ident>) {
        let full = with_attrs(&f.attrs, f.span);
        let end = f.body.as_ref().map_or(f.span.hi, |b| b.span.lo);
        let kind = if owner.is_some() { Kind::Method } else { Kind::Function };
        let def = Def {
            kind,
            name: f.name.name.clone(),
            head: Span { lo: full.lo, hi: end },
            full,
            mutable: false,
            test: owner.is_none() && f.is_test_case(),
            ty: None,
            owner: owner.map(|o| o.span),
        };
        self.define(f.name.span, def);
        self.generics(f.span, &f.generics, &f.name);
    }

    fn item(&mut self, mi: usize, m: &Module, item: &ast::Item) {
        match item {
            ast::Item::Fn(f) => self.function(f, None),
            ast::Item::Extern(f) => self.simple(&f.name, Kind::Extern, with_attrs(&f.attrs, f.span), None),
            ast::Item::Struct(s) => {
                self.simple(&s.name, Kind::Struct, with_attrs(&s.attrs, s.span), None);
                self.generics(s.span, &s.generics, &s.name);
                for f in &s.fields {
                    self.member(&s.name, &f.name, Kind::Field, f.name.span.to(f.ty.span));
                }
            }
            ast::Item::Enum(e) => {
                self.simple(&e.name, Kind::Enum, with_attrs(&e.attrs, e.span), None);
                for v in &e.variants {
                    self.member(&e.name, v, Kind::Variant, v.span);
                }
            }
            ast::Item::Fsm(f) => {
                self.simple(&f.name, Kind::Fsm, with_attrs(&f.attrs, f.span), None);
                for s in &f.states {
                    self.member(&f.name, &s.name, Kind::State, s.span);
                }
                for t in f.states.iter().flat_map(|s| &s.targets).chain([&f.initial]) {
                    if let Some(def) = self.member_of(f.name.span, &t.name) {
                        self.uses.insert(t.span, Use { def, ty: None });
                    }
                }
            }
            ast::Item::Const(c) => self.simple(&c.name, Kind::Const, with_attrs(&c.attrs, c.span), None),
            ast::Item::Static(s) => self.simple(&s.name, Kind::Static, with_attrs(&s.attrs, s.span), None),
            ast::Item::Import(d) => {
                let local = d.local_name();
                self.simple(local, Kind::Module, d.span, None);
                self.aliases.entry((mi, local.name.clone())).or_insert(local.span);
                if let (Some(first), Some(last)) = (d.path.first(), d.path.last()) {
                    if let Some((_, target)) = m.imports.iter().find(|(l, _)| l.span == local.span) {
                        self.imports.push((first.span.to(last.span), *target));
                    }
                }
            }
            ast::Item::Impl(i) => i.fns.iter().for_each(|f| self.function(f, Some(&i.target))),
            ast::Item::Trait(t) => {
                self.simple(&t.name, Kind::Trait, with_attrs(&t.attrs, t.span), None);
                self.generics(t.span, &t.generics, &t.name);
                t.fns.iter().for_each(|f| self.function(f, Some(&t.name)));
            }
        }
    }

    /// The field, variant or state `name` of the type declared at `owner`.
    pub fn member_of(&self, owner: Span, name: &str) -> Option<Span> {
        self.members.get(&(owner, name.to_string())).copied()
    }

    pub fn alias(&self, module: usize, name: &str) -> Option<Span> {
        self.aliases.get(&(module, name.to_string())).copied()
    }

    /// The parameters of a generic type hold in an `impl` block of it.
    pub fn extend_params(&mut self, within: Span, names: impl Iterator<Item = (String, Span)>) {
        self.params.extend(names.map(|(n, at)| (within, n, at)));
    }

    /// The declaration of the generic parameter `name`, as used at `at`.
    pub fn param(&self, name: &str, at: Span) -> Option<Span> {
        let holds = |p: &&(Span, String, Span)| p.1 == name && p.0.lo <= at.lo && at.hi <= p.0.hi;
        self.params.iter().filter(holds).min_by_key(|p| p.0.hi - p.0.lo).map(|p| p.2)
    }

    /// The name at `pos`, and its declaration.
    pub fn name_at(&self, pos: u32) -> Option<(Span, Span)> {
        let used = at(&self.uses, pos).map(|(sp, u)| (sp, u.def));
        used.or_else(|| at(&self.defs, pos).map(|(sp, _)| (sp, sp)))
    }

    pub fn use_at(&self, pos: u32) -> Option<(Span, &Use)> {
        at(&self.uses, pos)
    }

    pub fn unit_at(&self, pos: u32) -> Option<(Span, &String)> {
        at(&self.units, pos)
    }

    /// The smallest expression around `pos`, and its type.
    pub fn type_at(&self, pos: u32) -> Option<(Span, &str)> {
        let around = self.types.iter().filter(|(sp, _)| sp.lo <= pos && pos < sp.hi);
        around.min_by_key(|(sp, _)| sp.hi - sp.lo).map(|(sp, t)| (*sp, t.as_str()))
    }

    /// A unit as a generic argument includes its brackets: `Pid<f32, [m]>`.
    /// Keep the name alone.
    pub fn trim(&mut self, files: &SourceMap) {
        let name = |sp: Span| {
            let f = files.file_of(sp.lo);
            let text = f.text.get((sp.lo - f.base) as usize..(sp.hi - f.base) as usize).unwrap_or("");
            let start = text.trim_start_matches(|c: char| c == '[' || c.is_whitespace());
            let end = text.trim_end_matches(|c: char| c == ']' || c.is_whitespace());
            Span { lo: sp.hi - start.len() as u32, hi: sp.lo + end.len() as u32 }
        };
        self.uses = std::mem::take(&mut self.uses).into_iter().map(|(sp, u)| (name(sp), u)).collect();
        self.units = std::mem::take(&mut self.units).into_iter().map(|(sp, u)| (name(sp), u)).collect();
    }

    /// Every place of a name that stands for the same as `def`: a function of
    /// a trait and all that implement it have one name.
    pub fn family(&self, def: Span) -> Vec<Span> {
        let root = self.implements.get(&def).copied().unwrap_or(def);
        let mut out = vec![root];
        out.extend(self.implements.iter().filter(|(_, t)| **t == root).map(|(f, _)| *f));
        out
    }

    /// The declaration and all uses of each of these, by position.
    pub fn places(&self, defs: &[Span]) -> Vec<Span> {
        let mut out: Vec<Span> = defs.iter().filter(|d| self.defs.contains_key(d)).copied().collect();
        out.extend(self.uses.iter().filter(|(_, u)| defs.contains(&u.def)).map(|(sp, _)| *sp));
        out.sort();
        out.dedup();
        out
    }
}

fn with_attrs(attrs: &[ast::Attr], span: Span) -> Span {
    attrs.first().map_or(span, |a| a.span.to(span))
}

/// Names do not overlap, so the last one that starts before `pos` decides. The
/// place right after a name still counts: that is where a cursor stands.
fn at<T>(map: &BTreeMap<Span, T>, pos: u32) -> Option<(Span, &T)> {
    let upto = Span { lo: pos, hi: u32::MAX };
    map.range(..=upto).next_back().filter(|(sp, _)| pos <= sp.hi).map(|(sp, t)| (*sp, t))
}

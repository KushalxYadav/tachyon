//! What an editor asks about a place in a program.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

use super::docs;
use super::json::{obj, Json};
use super::project::{Checked, Project};
use super::to_uri;
use crate::ast::{self, Item};
use crate::diag::{Diagnostic, Diags, Severity, SourceFile, SourceMap, Span};
use crate::driver::Analysis;
use crate::index::{Candidate, Def, Index, Kind, Place, CURSOR};
use crate::lexer::{self, Tok, Token};
use crate::parser;

pub fn range_in(f: &SourceFile, sp: Span) -> Json {
    let point = |pos| {
        let (line, character) = f.utf16_position(pos);
        obj([("line", line.into()), ("character", character.into())])
    };
    obj([("start", point(sp.lo)), ("end", point(sp.hi.max(sp.lo)))])
}

pub fn slice(files: &SourceMap, sp: Span) -> &str {
    let f = files.file_of(sp.lo);
    f.text.get((sp.lo - f.base) as usize..(sp.hi.max(sp.lo) - f.base) as usize).unwrap_or("")
}

pub fn location(files: &SourceMap, sp: Span) -> Json {
    let f = files.file_of(sp.lo);
    obj([("uri", to_uri(Path::new(&f.name)).into()), ("range", range_in(f, sp))])
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn markdown(text: String) -> Json {
    obj([("kind", "markdown".into()), ("value", text.into())])
}

fn code(text: &str) -> String {
    format!("```tachyon\n{}\n```", text)
}

// ==================================================================== problems
/// Where the explanation of an error code is.
pub fn code_url(code: &str) -> Option<String> {
    let info = crate::errors::lookup(code)?;
    let anchor: String = format!("{} — {}", info.code, info.title)
        .to_lowercase()
        .chars()
        .filter_map(|c| match c {
            ' ' => Some('-'),
            c if c.is_alphanumeric() || c == '-' || c == '_' => Some(c),
            _ => None,
        })
        .collect();
    Some(format!("https://github.com/KushalxYadav/tachyon/blob/main/docs/ERRORS.md#{}", anchor))
}

pub fn problem(files: &SourceMap, d: &Diagnostic) -> Json {
    let mut text = d.message.clone();
    if let Some(l) = d.label.as_ref().filter(|l| !l.is_empty()) {
        text += &format!("\n{}", l);
    }
    for (what, lines) in [("note", &d.notes), ("help", &d.help)] {
        for l in lines {
            text += &format!("\n{}: {}", what, l);
        }
    }
    let also = d
        .secondary
        .iter()
        .map(|(sp, l)| obj([("location", location(files, *sp)), ("message", l.as_str().into())]))
        .collect::<Vec<_>>();
    let severity = if d.severity == Severity::Error { 1 } else { 2 };
    let mut out = vec![
        ("range", range_in(files.file_of(d.span.lo), d.span)),
        ("severity", severity.into()),
        ("code", d.code.into()),
        ("source", "tachyon".into()),
        ("message", text.into()),
        ("relatedInformation", also.into()),
    ];
    if let Some(url) = code_url(d.code) {
        out.push(("codeDescription", obj([("href", url.into())])));
    }
    Json::Obj(out.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

/// Ways to solve a problem: a title and the text to put in some place.
pub fn fixes(a: &Analysis, ix: &Index, d: &Diagnostic) -> Vec<(String, Span, String)> {
    let mut out = Vec::new();
    let quoted = |s: &str| s.split('`').nth(1).map(str::to_string);
    for h in &d.help {
        if let Some(new) = h.strip_prefix("did you mean ").and_then(quoted) {
            // the name may be the end of a path, in the program or in the hint
            let written = slice(&a.file, d.span);
            let last = |s: &str| s.rsplit("::").next().unwrap().to_string();
            let (sp, new) = match (written.rfind("::"), new.contains("::")) {
                (None, true) => (d.span, last(&new)),
                (Some(i), false) => (Span { lo: d.span.lo + i as u32 + 2, hi: d.span.hi }, new),
                _ => (d.span, new),
            };
            if slice(&a.file, sp).chars().all(|c| is_word(c) || c == ':') {
                out.push((format!("Change to `{}`", new), sp, new));
            }
        }
    }
    let first = d.secondary.first().map(|s| s.0);
    match (d.code, first) {
        ("E4002", Some(callee)) => {
            if let Some(def) = ix.defs.get(&callee).filter(|def| def.kind != Kind::Extern) {
                let line = line_start(&a.file, def.full.lo);
                let indent: String = line.chars().take_while(|c| c.is_whitespace()).collect();
                let at = Span { lo: def.full.lo, hi: def.full.lo };
                let text = if line.trim().is_empty() { format!("@realtime\n{}", indent) } else { "@realtime ".into() };
                out.push((format!("Mark `{}` with `@realtime`", def.name), at, text));
            }
        }
        ("E3003", _) if d.message.ends_with("the call site must say `mut`") => {
            out.push(("Add `mut`".into(), Span { lo: d.span.lo, hi: d.span.lo }, "mut ".into()));
        }
        _ => {}
    }
    out
}

/// The text between the start of the line and `pos`.
fn line_start(files: &SourceMap, pos: u32) -> &str {
    let f = files.file_of(pos);
    let upto = &f.text[..(pos - f.base) as usize];
    &upto[upto.rfind('\n').map_or(0, |i| i + 1)..]
}

// ==================================================================== hover
/// The comment above a declaration, or after it on its line.
fn comment(files: &SourceMap, def: &Def) -> String {
    let f = files.file_of(def.full.lo);
    let before = line_start(files, def.full.lo);
    if !before.trim().is_empty() || matches!(def.kind, Kind::Param | Kind::Local) {
        return String::new();
    }
    let start = (def.full.lo - f.base) as usize - before.len();
    let text = |l: &str| l.trim_start_matches('/').strip_prefix(' ').unwrap_or(l.trim_start_matches('/')).to_string();
    if matches!(def.kind, Kind::Field | Kind::Variant | Kind::State) {
        let rest = f.text[(def.full.hi - f.base) as usize..].lines().next().unwrap_or("");
        if let Some((between, c)) = rest.split_once("//") {
            if between.trim().trim_matches([',', ';']).is_empty() {
                return text(c).trim().to_string();
            }
        }
    }
    let mut lines: Vec<String> = Vec::new();
    for l in f.text[..start].lines().rev() {
        let l = l.trim();
        if !l.starts_with("//") {
            break;
        }
        // a line of dashes only divides
        if l.chars().any(char::is_alphanumeric) {
            lines.push(text(l));
        }
    }
    lines.reverse();
    lines.join("\n")
}

/// A piece of the program without the indentation of its place.
fn source(files: &SourceMap, sp: Span) -> String {
    let before = line_start(files, sp.lo);
    let indent = before.len() - before.trim_start().len();
    let text = slice(files, sp).trim_end();
    let mut lines: Vec<&str> = text
        .lines()
        .enumerate()
        .map(|(i, l)| if i == 0 { l } else { l.get(indent.min(l.len() - l.trim_start().len())..).unwrap_or(l) })
        .collect();
    if lines.len() > 24 {
        lines.truncate(23);
        lines.push("..");
    }
    lines.join("\n")
}

fn declaration(files: &SourceMap, ix: &Index, def: &Def, ty: Option<&str>) -> String {
    let ty = ty.or(def.ty.as_deref());
    let owner = def.owner.and_then(|o| ix.defs.get(&o)).map_or("", |o| o.name.as_str());
    match def.kind {
        Kind::Param | Kind::Local => {
            let word = match (def.kind, def.mutable) {
                (Kind::Param, true) => "mut ",
                (Kind::Param, false) => "",
                (_, true) => "let mut ",
                (_, false) => "let ",
            };
            format!("{}{}{}", word, def.name, ty.map(|t| format!(": {}", t)).unwrap_or_default())
        }
        Kind::Field => match ty {
            Some(t) => format!("{}: {}", def.name, t),
            None => source(files, def.head),
        },
        Kind::Variant => format!("{}::{}", owner, def.name),
        _ => source(files, def.head),
    }
}

fn describe(a: &Analysis, ix: &Index, at: Span, ty: Option<&str>) -> Option<String> {
    let def = ix.defs.get(&at)?;
    let mut out = code(&declaration(&a.file, ix, def, ty));
    let owner = def.owner.and_then(|o| ix.defs.get(&o)).map(|o| format!("`{}`", o.name));
    match (def.kind, owner) {
        (Kind::Field, Some(o)) => out += &format!("\nField of {}", o),
        (Kind::Method, Some(o)) => out += &format!("\nFunction of {}", o),
        (Kind::State, Some(o)) => out += &format!("\nState of {}", o),
        (Kind::TypeParam | Kind::UnitParam | Kind::SizeParam, Some(o)) => out += &format!("\nParameter of {}", o),
        _ => {}
    }
    let c = comment(&a.file, def);
    if !c.is_empty() {
        out += &format!("\n\n{}", c);
    }
    let costs = costs(a, at);
    let mhz = a.wcet.as_ref().and_then(|w| w.cpu_mhz);
    if let [c] = &costs[..] {
        out += &format!("\n\n---\nAt worst {}", c.1.show(mhz));
    } else if !costs.is_empty() {
        out += "\n\n---\nAt worst\n";
        for (name, c) in costs.iter().take(6) {
            out += &format!("\n- `{}`: {}", name, c.show(mhz));
        }
        if costs.len() > 6 {
            out += &format!("\n- and {} more", costs.len() - 6);
        }
    }
    Some(out)
}

/// The proven bounds of a real-time function.
#[derive(Clone, Copy, Default)]
struct Cost {
    stack: Option<u64>,
    cycles: Option<u64>,
}

impl Cost {
    fn show(&self, cpu_mhz: Option<f64>) -> String {
        let mut parts = Vec::new();
        parts.extend(self.stack.map(|b| format!("{} B of stack", b)));
        parts.extend(self.cycles.map(|c| format!("{} cycles", c)));
        parts.extend(self.cycles.zip(cpu_mhz).map(|(c, mhz)| format!("{:.2} µs", c as f64 / mhz)));
        parts.join(", ")
    }

    fn max(self, o: Cost) -> Cost {
        Cost { stack: self.stack.max(o.stack), cycles: self.cycles.max(o.cycles) }
    }
}

/// The costs of the function declared at `at`, for each of its instances.
fn costs(a: &Analysis, at: Span) -> Vec<(String, Cost)> {
    let (Some(p), Some(rt), Some(w)) = (&a.program, &a.rt, &a.wcet) else { return Vec::new() };
    let mut out = Vec::new();
    for (i, f) in p.fns.iter().enumerate() {
        if f.name_span != at || f.is_extern || !f.attrs.realtime {
            continue;
        }
        let stack = rt.stack.iter().find(|e| e.func == i).and_then(|e| e.worst);
        let cost = Cost { stack, cycles: w.fns.get(i).and_then(|e| e.cycles) };
        if cost.stack.or(cost.cycles).is_some() {
            out.push((f.name.clone(), cost));
        }
    }
    out
}

/// The word around `pos`.
fn word_at(f: &SourceFile, pos: u32) -> Option<(Span, &str)> {
    let i = (pos - f.base) as usize;
    let lo = f.text[..i].rfind(|c| !is_word(c)).map_or(0, |k| k + f.text[k..].chars().next().unwrap().len_utf8());
    let hi = f.text[i..].find(|c| !is_word(c)).map_or(f.text.len(), |k| i + k);
    (lo < hi).then(|| (Span { lo: f.base + lo as u32, hi: f.base + hi as u32 }, &f.text[lo..hi]))
}

pub fn hover(c: &Checked, file: usize, pos: u32) -> Json {
    let (a, ix) = (&c.analysis, &c.index);
    let f = &a.file.files[file];
    let show = |sp: Span, text: String| obj([("contents", markdown(text)), ("range", range_in(f, sp))]);
    if let Some((path, m)) = ix.imports.iter().find(|(sp, _)| sp.lo <= pos && pos <= sp.hi) {
        if let Some(target) = a.file.files.get(*m) {
            return show(*path, format!("`{}`", target.name));
        }
    }
    if let Some((sp, def)) = ix.name_at(pos) {
        let ty = ix.use_at(pos).and_then(|u| u.1.ty.as_deref());
        if let Some(text) = describe(a, ix, def, ty) {
            return show(sp, text);
        }
    }
    if let Some((sp, text)) = ix.unit_at(pos).and_then(|(sp, u)| Some((sp, docs::unit(u)?))) {
        return show(sp, text);
    }
    if inside_text(&f.text, (pos - f.base) as usize) {
        return Json::Null;
    }
    if let Some((sp, word)) = word_at(f, pos) {
        let before = f.text[..(sp.lo - f.base) as usize].trim_end();
        let lists: &[&[docs::Entry]] = match () {
            _ if before.ends_with('.') && !before.ends_with("..") || before.ends_with("::") => &[docs::METHODS],
            _ if before.ends_with('@') => &[docs::ATTRIBUTES],
            _ => &[docs::TYPES, docs::FUNCTIONS, docs::KEYWORDS],
        };
        if let Some(e) = lists.iter().find_map(|l| docs::find(l, word)) {
            return show(sp, format!("{}\n{}", code(e.1), e.2));
        }
    }
    match ix.type_at(pos) {
        Some((sp, t)) => show(sp, code(t)),
        None => Json::Null,
    }
}

// ==================================================================== names
/// The places of the declaration of the name at `pos`.
pub fn definition(c: &Checked, pos: u32) -> Json {
    let (files, ix) = (&c.analysis.file, &c.index);
    if let Some((_, m)) = ix.imports.iter().find(|(sp, _)| sp.lo <= pos && pos <= sp.hi) {
        if let Some(f) = files.files.get(*m) {
            return location(files, Span { lo: f.base, hi: f.base });
        }
    }
    match ix.name_at(pos) {
        // on the declaration itself: what implements it
        Some((sp, def)) if sp == def && ix.family(def).len() > 1 => {
            ix.family(def).into_iter().filter(|d| *d != def).map(|d| location(files, d)).collect::<Vec<_>>().into()
        }
        Some((_, def)) if ix.defs.contains_key(&def) => location(files, def),
        _ => Json::Null,
    }
}

/// Everything that has the name at `pos`, with or without its declarations.
pub fn places(ix: &Index, pos: u32, declared: bool) -> Vec<Span> {
    let Some((_, def)) = ix.name_at(pos) else { return Vec::new() };
    let family = ix.family(def);
    ix.places(&family).into_iter().filter(|p| declared || !family.contains(p)).collect()
}

fn valid_name(name: &str) -> Result<(), String> {
    let mut diags = Diags::new();
    let toks = lexer::lex(name, &mut diags);
    let ok = matches!(&toks[..], [Token { tok: Tok::Ident(n), .. }, _] if n == name) && !diags.has_errors();
    if !ok || name == "Self" || name == "self" {
        return Err(format!("`{}` is not a name", name));
    }
    if name.contains("__") {
        return Err("names with `__` are reserved for the compiler".into());
    }
    Ok(())
}

/// Whether the name at `pos` can be changed, and where it stands.
pub fn renamable(files: &SourceMap, ix: &Index, pos: u32) -> Result<(Span, String), String> {
    let found = ix.name_at(pos).and_then(|(sp, def)| Some((sp, ix.defs.get(&def)?)));
    let Some((sp, def)) = found else { return Err("there is no name to change here".into()) };
    let why = match def.kind {
        _ if slice(files, sp) != def.name || def.name == "self" => "this word is fixed".to_string(),
        Kind::Extern => "this is the name of a C function".into(),
        Kind::Module => "this is the name of a file".into(),
        Kind::Function if def.name == "main" => "the program starts at `main`".into(),
        _ => return Ok((sp, def.name.clone())),
    };
    Err(why)
}

/// The new texts of all files after a change of the name at `pos` in `path`.
/// Refused if the program would not be the same.
pub fn rename(p: &mut Project, path: &Path, pos: (usize, usize), new: &str) -> Result<Json, String> {
    valid_name(new)?;
    let mut edits: BTreeMap<PathBuf, BTreeMap<(usize, usize), Json>> = BTreeMap::new();
    let mut texts: HashMap<PathBuf, String> = HashMap::new();
    let mains = p.roots(path);
    for main in &mains {
        let Some(c) = p.check(main) else { continue };
        let Some(f) = c.file(path).map(|i| &c.analysis.file.files[i]) else { continue };
        let at = f.utf16_offset(pos.0, pos.1);
        let files = &c.analysis.file;
        let (_, old) = renamable(files, &c.index, at)?;
        if old == new {
            return Ok(Json::Null);
        }
        for sp in places(&c.index, at, true).into_iter().filter(|sp| slice(files, *sp) == old) {
            let f = files.file_of(sp.lo);
            let edit = obj([("range", range_in(f, sp)), ("newText", new.into())]);
            let place = ((sp.lo - f.base) as usize, (sp.hi - f.base) as usize);
            edits.entry(PathBuf::from(&f.name)).or_default().insert(place, edit);
            texts.entry(PathBuf::from(&f.name)).or_insert_with(|| f.text.clone());
        }
    }
    for (file, places) in &edits {
        let text = texts.get_mut(file).unwrap();
        for (lo, hi) in places.keys().rev() {
            text.replace_range(*lo..*hi, new);
        }
    }
    // the compiler knows whether the new name means the same everywhere
    for main in &mains {
        let Some((after, ix)) = p.check_changed(main, &texts) else { continue };
        let Some(before) = p.check(main) else { continue };
        let more = after.diags.error_count() > before.analysis.diags.error_count();
        if meanings(&before.index) != meanings(&ix) {
            return Err(format!("`{}` already stands for something else here", new));
        }
        if more {
            let named = after.diags.items.iter().find(|d| d.message.contains(&format!("`{}", new)));
            let why = named.or(after.diags.items.first());
            return Err(why.map_or("this gives an error".into(), |d| d.message.clone()));
        }
    }
    let changes = edits.into_iter().map(|(f, e)| (to_uri(&f), Json::Arr(e.into_values().collect()))).collect();
    Ok(obj([("changes", Json::Obj(changes))]))
}

/// Which declaration each name stands for, all counted in order.
fn meanings(ix: &Index) -> Vec<(usize, bool)> {
    let order: HashMap<Span, usize> = ix.defs.keys().enumerate().map(|(i, sp)| (*sp, i)).collect();
    ix.uses.values().map(|u| (order.get(&u.def).copied().unwrap_or(0), order.contains_key(&u.def))).collect()
}

// ==================================================================== outline
fn symbol(f: &SourceFile, name: &str, detail: String, kind: usize, full: Span, at: Span, inner: Vec<Json>) -> Json {
    obj([
        ("name", name.into()),
        ("detail", detail.into()),
        ("kind", kind.into()),
        ("range", range_in(f, full.to(at))),
        ("selectionRange", range_in(f, at)),
        ("children", inner.into()),
    ])
}

pub fn outline(text: &str) -> Json {
    let f = SourceFile::new("", text);
    let mut diags = Diags::new();
    let prog = parser::parse(lexer::lex(text, &mut diags), &mut diags);
    let part = |sp: Span| text.get(sp.lo as usize..sp.hi as usize).unwrap_or("").to_string();
    let function = |d: &ast::FnDecl, kind: usize| {
        let ret = d.ret.as_ref().map(|t| format!(" -> {}", part(t.span))).unwrap_or_default();
        let ps: Vec<String> = d.params.iter().map(|p| part(p.span)).collect();
        symbol(&f, &d.name.name, format!("({}){}", ps.join(", "), ret), kind, d.span, d.name.span, vec![])
    };
    let mut out = Vec::new();
    for item in &prog.items {
        out.push(match item {
            Item::Fn(d) => function(d, 12),
            Item::Extern(d) => symbol(&f, &d.name.name, "extern".into(), 12, d.span, d.name.span, vec![]),
            Item::Struct(d) => {
                let fields = d.fields.iter();
                let inner = fields.map(|x| {
                    let full = x.name.span.to(x.ty.span);
                    symbol(&f, &x.name.name, part(x.ty.span), 8, full, x.name.span, vec![])
                });
                symbol(&f, &d.name.name, "struct".into(), 23, d.span, d.name.span, inner.collect())
            }
            Item::Enum(d) => {
                let inner = d.variants.iter().map(|v| symbol(&f, &v.name, String::new(), 22, v.span, v.span, vec![]));
                symbol(&f, &d.name.name, "enum".into(), 10, d.span, d.name.span, inner.collect())
            }
            Item::Fsm(d) => {
                let inner = d.states.iter().map(|s| {
                    let next: Vec<&str> = s.targets.iter().map(|t| t.name.as_str()).collect();
                    let detail = if next.is_empty() { String::new() } else { format!("-> {}", next.join(" | ")) };
                    symbol(&f, &s.name.name, detail, 22, s.span, s.name.span, vec![])
                });
                symbol(&f, &d.name.name, "fsm".into(), 10, d.span, d.name.span, inner.collect())
            }
            Item::Const(d) => symbol(&f, &d.name.name, part(d.ty.span), 14, d.span, d.name.span, vec![]),
            Item::Static(d) => symbol(&f, &d.name.name, part(d.ty.span), 13, d.span, d.name.span, vec![]),
            Item::Trait(d) => {
                let inner = d.fns.iter().map(|x| function(x, 6));
                symbol(&f, &d.name.name, "trait".into(), 11, d.span, d.name.span, inner.collect())
            }
            Item::Impl(d) => {
                let inner = d.fns.iter().map(|x| function(x, 6)).collect();
                let name = match &d.of {
                    Some(t) => format!("impl {} for {}", t.name.name, d.target.name),
                    None => format!("impl {}", d.target.name),
                };
                symbol(&f, &name, String::new(), 19, d.span, d.target.span, inner)
            }
            Item::Import(_) => continue,
        });
    }
    out.into()
}

/// Items with a name like `query`, in the whole program.
pub fn find_items(c: &Checked, query: &str, out: &mut BTreeMap<String, Json>) {
    let q = query.to_lowercase();
    for (at, d) in &c.index.defs {
        let kind = match d.kind {
            Kind::Function | Kind::Extern => 12,
            Kind::Method => 6,
            Kind::Struct => 23,
            Kind::Enum | Kind::Fsm => 10,
            Kind::Trait => 11,
            Kind::Const => 14,
            Kind::Static => 13,
            _ => continue,
        };
        if d.name.to_lowercase().contains(&q) {
            let place = location(&c.analysis.file, *at);
            let owner = d.owner.and_then(|o| c.index.defs.get(&o)).map_or(String::new(), |o| o.name.clone());
            let item = obj([
                ("name", d.name.as_str().into()),
                ("kind", kind.into()),
                ("containerName", owner.into()),
                ("location", place.clone()),
            ]);
            out.insert(place.to_string(), item);
        }
    }
}

// ==================================================================== colours
pub const TOKEN_TYPES: &[&str] = &[
    "namespace",
    "function",
    "method",
    "struct",
    "enum",
    "interface",
    "variable",
    "property",
    "enumMember",
    "parameter",
    "typeParameter",
    "type",
];
pub const TOKEN_MODIFIERS: &[&str] = &["declaration", "readonly", "static"];

/// What the names in a file are, for its colours.
pub fn tokens(c: &Checked, file: usize) -> Json {
    let f = &c.analysis.file.files[file];
    let ix = &c.index;
    let mut found: BTreeMap<Span, (usize, usize)> = BTreeMap::new();
    let uses = ix.uses.iter().map(|(sp, u)| (*sp, u.def));
    for (sp, def) in ix.defs.keys().map(|d| (*d, *d)).chain(uses) {
        let Some(d) = ix.defs.get(&def).filter(|d| f.contains(sp.lo) && d.name != "self" && d.name != "Self") else {
            continue;
        };
        let fixed = matches!(d.kind, Kind::Const | Kind::SizeParam) || d.kind == Kind::Local && !d.mutable;
        let kind = match d.kind {
            Kind::Module => 0,
            Kind::Function | Kind::Extern => 1,
            Kind::Method => 2,
            Kind::Struct => 3,
            Kind::Enum | Kind::Fsm => 4,
            Kind::Trait => 5,
            Kind::Const | Kind::Static | Kind::Local => 6,
            Kind::Field => 7,
            Kind::Variant | Kind::State => 8,
            Kind::Param => 9,
            Kind::TypeParam | Kind::UnitParam | Kind::SizeParam => 10,
            Kind::BuiltinType | Kind::Unit => 11,
        };
        // `Self` is a keyword
        if slice(&c.analysis.file, sp) == d.name {
            let bits = usize::from(sp == def) | usize::from(fixed) << 1 | usize::from(d.kind == Kind::Static) << 2;
            found.insert(sp, (kind, bits));
        }
    }
    found.extend(ix.units.keys().filter(|sp| f.contains(sp.lo)).map(|sp| (*sp, (11, 0))));
    let (mut line, mut col) = (0, 0);
    let mut out: Vec<Json> = Vec::new();
    for (sp, (kind, bits)) in found {
        let (l, start) = f.utf16_position(sp.lo);
        let end = f.utf16_position(sp.hi).1;
        let from = if l == line { col } else { 0 };
        out.extend([l - line, start - from, end - start, kind, bits].map(Json::from));
        (line, col) = (l, start);
    }
    obj([("data", out.into())])
}

// ==================================================================== hints
/// Types that are not written, after the names in `within`.
pub fn hints(c: &Checked, file: usize, within: Span) -> Json {
    let f = &c.analysis.file.files[file];
    let shown = c.index.inferred.iter().filter(|(sp, _)| within.lo <= sp.lo && sp.hi <= within.hi);
    let hints = shown.map(|(sp, t)| {
        let end = range_in(f, *sp).get("end").clone();
        obj([("position", end), ("label", format!(": {}", t).into()), ("kind", 1.into())])
    });
    hints.collect::<Vec<_>>().into()
}

/// Above `main` and tests a way to run them, above real-time functions what they cost. While
/// there are errors that is not known; `last` is what it was before, so that
/// the text does not jump.
pub fn lenses(c: &Checked, file: usize, is_main: bool, last: &mut HashMap<String, String>) -> Json {
    let (a, f) = (&c.analysis, &c.analysis.file.files[file]);
    let uri: Json = to_uri(Path::new(&f.name)).into();
    let with = |sp: Span, title: String, command: &str, args: Vec<Json>| {
        let command = obj([("title", title.into()), ("command", command.into()), ("arguments", args.into())]);
        obj([("range", range_in(f, sp)), ("command", command)])
    };
    let lens = |sp: Span, title: String, command: &str| with(sp, title, command, vec![uri.clone()]);
    let mut out = Vec::new();
    for (at, d) in c.index.defs.iter().filter(|(at, _)| f.contains(at.lo)) {
        if !matches!(d.kind, Kind::Function | Kind::Method) {
            continue;
        }
        if d.name == "main" && d.kind == Kind::Function && is_main && file == 0 {
            out.push(lens(*at, "▶ Run".into(), "tachyon.run"));
            continue;
        }
        if d.test {
            let args = vec![uri.clone(), d.name.as_str().into()];
            out.push(with(*at, "▶ Run Test".into(), "tachyon.test", args));
            continue;
        }
        let owner = d.owner.and_then(|o| c.index.defs.get(&o)).map_or("", |o| o.name.as_str());
        let key = format!("{} {}::{}", f.name, owner, d.name);
        if a.program.is_none() {
            if let Some(old) = last.get(&key) {
                out.push(lens(*at, format!("{} · before the error", old), "tachyon.report"));
            }
            continue;
        }
        let costs = costs(a, *at);
        let worst = costs.iter().fold(Cost::default(), |w, c| w.max(c.1));
        let mut title = worst.show(a.wcet.as_ref().and_then(|w| w.cpu_mhz));
        match costs.len() {
            0 => {
                last.remove(&key);
                continue;
            }
            1 => {}
            n => title += &format!(" at most, for {} types", n),
        }
        last.insert(key, title.clone());
        out.push(lens(*at, title, "tachyon.report"));
    }
    out.into()
}

// ==================================================================== unfinished text
/// Whether offset `i` is in a comment, or in or after an unfinished string.
fn inside_text(text: &str, i: usize) -> bool {
    let mut toks = lexer::lex(text, &mut Diags::new());
    toks.retain(|t| t.tok != Tok::Eof);
    // up to its closing quote, or everything after it if there is none
    let in_string = |t: &Token| {
        let (lo, hi) = (t.span.lo as usize, t.span.hi as usize);
        let body = text[lo + 1..hi].strip_suffix('"');
        let closed = body.is_some_and(|b| (b.len() - b.trim_end_matches('\\').len()) % 2 == 0);
        lo < i && (i < hi || i == hi && !closed)
    };
    if toks.iter().any(|t| matches!(t.tok, Tok::Str(_)) && in_string(t)) {
        return true;
    }
    let from = toks.iter().map(|t| t.span.hi as usize).take_while(|hi| *hi <= i).last().unwrap_or(0);
    let mut rest = &text[from..i];
    loop {
        let Some(k) = rest.find(['/', '"']) else { return false };
        rest = &rest[k..];
        if rest.starts_with("//") {
            match rest.find('\n') {
                Some(n) => rest = &rest[n..],
                None => return true,
            }
        } else if rest.starts_with("/*") {
            let mut depth = 0;
            let mut n = 0;
            while n < rest.len() {
                match rest.as_bytes().get(n..n + 2) {
                    Some(b"/*") => (depth, n) = (depth + 1, n + 2),
                    Some(b"*/") => (depth, n) = (depth - 1, n + 2),
                    _ => n += 1,
                }
                if depth == 0 {
                    break;
                }
            }
            if depth > 0 {
                return true;
            }
            rest = &rest[n..];
        } else if rest.starts_with('"') {
            return true;
        } else {
            rest = &rest[1..];
        }
    }
}

/// The unfinished name at `i`: where it begins and ends.
fn unfinished(text: &str, i: usize) -> (usize, usize) {
    let lo = text[..i].rfind(|c| !is_word(c)).map_or(0, |k| k + text[k..].chars().next().unwrap().len_utf8());
    let hi = text[i..].find(|c| !is_word(c)).map_or(text.len(), |k| i + k);
    (lo, hi)
}

/// What closes the brackets that are open at `lo` and began on its line, the
/// innermost first. `<` is a bracket if it follows a name without a space.
fn closers(text: &str, before: &[Token], lo: usize) -> Vec<&'static str> {
    let line = text[..lo].rfind('\n').map_or(0, |k| k + 1);
    let mut open: Vec<&str> = Vec::new();
    for (i, t) in before.iter().enumerate().filter(|(_, t)| t.span.lo as usize >= line) {
        let name = i.checked_sub(1).map(|k| &before[k]).filter(|p| p.span.hi == t.span.lo);
        let close = match t.tok {
            Tok::LParen => ")",
            Tok::LBracket => "]",
            Tok::LBrace => " }",
            Tok::Lt if name.is_some_and(|p| matches!(p.tok, Tok::Ident(_) | Tok::ColonColon)) => ">",
            Tok::Gt if open.last() != Some(&">") => continue,
            Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::Gt => {
                open.pop();
                continue;
            }
            _ => continue,
        };
        open.push(close);
    }
    open.reverse();
    open
}

/// The text with a name in place of what is being typed, and what could follow
/// so that it can be parsed. The best guesses come first.
fn guesses(text: &str, before: &[Token], lo: usize, hi: usize) -> Vec<String> {
    // brackets that an editor has already closed stay
    let rest = &text[hi..];
    let closed = rest.len() - rest.trim_start_matches([')', ']', '>']).len();
    let (closed, rest) = rest.split_at(closed);
    let close = if closed.is_empty() { closers(text, before, lo) } else { vec![] };
    let mut out: Vec<(usize, String)> = Vec::new();
    // parsing is fast, but not for a very long text
    let most = if text.len() < 100_000 { 160 } else { 20 };
    'all: for inner in ["", ": 0", " => {}", " in _ -> X"] {
        for k in 0..=close.len() {
            for outer in ["", ";", ",", " {}", " {};", " = 0;", "() {}", " for X {}", " { x: i32 }"] {
                let end = close[..k].concat();
                let t = [&text[..lo], CURSOR, inner, &end, closed, outer, rest].concat();
                let mut diags = Diags::new();
                parser::parse(lexer::lex(&t, &mut diags), &mut diags);
                let n = diags.error_count();
                out.push((n, t));
                if n == 0 || out.len() == most {
                    break 'all;
                }
            }
        }
    }
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}

/// What stands around an unfinished name.
struct Around {
    /// The word that began each open block: `fn`, `impl`, `fsm`, ..
    blocks: Vec<Option<Tok>>,
    /// The tokens since the last `;`, `{` or `}`.
    since: Vec<Token>,
    /// All tokens before it.
    before: Vec<Token>,
}

fn around(text: &str, lo: usize) -> Around {
    let toks = lexer::lex(text, &mut Diags::new());
    let before: Vec<Token> = toks.into_iter().take_while(|t| t.span.hi as usize <= lo && t.tok != Tok::Eof).collect();
    let (mut blocks, mut since) = (Vec::new(), Vec::new());
    for t in &before {
        match t.tok {
            Tok::LBrace => {
                let word = |t: &&Token| {
                    matches!(t.tok, Tok::Fn | Tok::Impl | Tok::Fsm | Tok::Struct | Tok::Enum)
                        || t.tok == Tok::Ident("trait".into())
                };
                blocks.push(since.iter().copied().find(word).map(|t: &Token| t.tok.clone()));
                since.clear();
            }
            Tok::RBrace => {
                blocks.pop();
                since.clear();
            }
            Tok::Semi => since.clear(),
            _ => since.push(t),
        }
    }
    let since = since.into_iter().cloned().collect();
    Around { blocks, since, before }
}

struct Entry {
    label: String,
    kind: usize,
    detail: String,
    docs: String,
    /// With `$1` for what to fill in.
    snippet: Option<String>,
    rank: usize,
}

fn word(e: &docs::Entry, kind: usize, rank: usize) -> Entry {
    let docs = format!("{}\n{}", code(e.1), e.2);
    Entry { label: e.0.into(), kind, detail: String::new(), docs, snippet: None, rank }
}

fn snippet(label: &str, text: &str, rank: usize) -> Entry {
    let docs = docs::find(docs::KEYWORDS, label.split(' ').next().unwrap()).map_or("", |e| e.2).to_string();
    Entry { label: label.into(), kind: 14, detail: String::new(), docs, snippet: Some(text.into()), rank }
}

const ITEMS: &[(&str, &str)] = &[
    ("fn", "fn ${1:name}($2) {\n\t$0\n}"),
    ("struct", "struct ${1:Name} {\n\t$0\n}"),
    ("enum", "enum ${1:Name} { $0 }"),
    (
        "fsm",
        "fsm ${1:Name} initial(${2:Idle}) {\n\tstate ${2:Idle} -> ${3:Running};\n\tstate ${3:Running} -> ${2:Idle};\n}",
    ),
    ("impl", "impl ${1:Type} {\n\t$0\n}"),
    ("trait", "trait ${1:Name} {\n\t$0\n}"),
    ("const", "const ${1:NAME}: ${2:f32} = $0;"),
    ("static", "static mut ${1:NAME}: ${2:i32} = $0;"),
    ("import", "import $0;"),
    ("extern", "extern \"C\" fn ${1:name}($2);"),
    ("pub", "pub $0"),
];

const STATEMENTS: &[(&str, &str)] = &[
    ("let", "let ${1:x} = $0;"),
    ("let mut", "let mut ${1:x} = $0;"),
    ("if", "if ${1:condition} {\n\t$0\n}"),
    ("for", "for ${1:i} in ${2:0}..${3:n} {\n\t$0\n}"),
    ("while", "while ${1:condition} {\n\t$0\n}"),
    ("loop", "loop(max = ${1:100}) {\n\t$0\n}"),
    ("match", "match ${1:value} {\n\t$0\n}"),
    ("critical", "critical {\n\t$0\n}"),
    ("return", "return $0;"),
    ("break", "break;"),
    ("continue", "continue;"),
];

fn entry(a: &Analysis, ix: &Index, c: Candidate, called: bool) -> Entry {
    let kind = match c.kind {
        Kind::Method => 2,
        Kind::Function | Kind::Extern => 3,
        Kind::Field => 5,
        Kind::Param | Kind::Local | Kind::Static => 6,
        Kind::Trait => 8,
        Kind::Module => 9,
        Kind::Unit | Kind::UnitParam => 11,
        Kind::Enum | Kind::Fsm => 13,
        Kind::Variant | Kind::State => 20,
        Kind::Const | Kind::SizeParam => 21,
        Kind::Struct => 22,
        Kind::BuiltinType | Kind::TypeParam => 25,
    };
    let builtin = |l: &'static [docs::Entry]| docs::find(l, &c.name).filter(|_| c.def.is_none());
    let known = match c.kind {
        Kind::Method => builtin(docs::METHODS),
        Kind::Function => builtin(docs::FUNCTIONS),
        Kind::BuiltinType => builtin(docs::TYPES),
        _ => None,
    };
    let mut docs = c.def.and_then(|d| ix.defs.get(&d)).map(|d| comment(&a.file, d)).unwrap_or_default();
    let mut detail = c.detail;
    if let Some(e) = known {
        docs = format!("{}\n{}", code(e.1), e.2);
        if detail.is_empty() {
            detail = e.1.into();
        }
    } else if c.kind == Kind::Unit {
        docs = docs::unit(&c.name).unwrap_or_default();
    }
    let args = |names: &[String]| {
        let slots: Vec<String> = names.iter().enumerate().map(|(i, n)| format!("${{{}:{}}}", i + 1, n)).collect();
        slots.join(", ")
    };
    let snippet = match (&c.args, known) {
        _ if called => None,
        (Some(names), _) => Some(format!("{}({})", c.name, args(names))),
        (None, Some(_)) if c.name == "to" => Some("to[${1:unit}]()".into()),
        (None, Some(e)) => e.1.rfind('(').filter(|_| e.1.ends_with(')')).map(|i| {
            let inner = &e.1[i + 1..e.1.len() - 1];
            let names: Vec<String> = inner.split(", ").filter(|s| !s.is_empty()).map(str::to_string).collect();
            match names.first() {
                Some(n) if n.starts_with('"') => format!("{}(\"$1\"$2)", c.name),
                _ => format!("{}({})", c.name, args(&names)),
            }
        }),
        _ => None,
    };
    let rank = match c.kind {
        Kind::Param | Kind::Local | Kind::Field | Kind::Variant | Kind::State => 0,
        Kind::SizeParam | Kind::TypeParam | Kind::UnitParam => 1,
        _ if known.is_some() => 4,
        Kind::Unit => 4,
        Kind::Module => 3,
        _ => 2,
    };
    Entry { label: c.name, kind, detail, docs, snippet, rank }
}

/// Modules that can be imported after `path`.
fn modules(p: &mut Project, file: &Path, path: &[String]) -> Vec<Entry> {
    let main = p.roots(file).into_iter().next().unwrap_or(file.to_path_buf());
    let packages = p.packages(&main);
    let own = packages.list.iter().position(|p| file.starts_with(&p.dir) && !p.name.is_empty()).unwrap_or(0);
    let mut out = Vec::new();
    let dir = match path.first().and_then(|n| packages.list[own].deps.get(n)) {
        Some(&d) => packages.list[d].dir.join(path[1..].iter().collect::<PathBuf>()),
        None => packages.list[own].dir.join(path.iter().collect::<PathBuf>()),
    };
    for (name, &d) in packages.list[own].deps.iter().filter(|_| path.is_empty()) {
        let detail = format!("package, {}", packages.list[d].origin);
        out.push(Entry { label: name.clone(), kind: 9, detail, docs: String::new(), snippet: None, rank: 0 });
    }
    for e in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
        let at = e.path();
        let is_dir = at.is_dir();
        let name = if is_dir { at.file_name() } else { at.file_stem() }.and_then(|n| n.to_str()).unwrap_or("");
        let is_module = !is_dir && at.extension().is_some_and(|x| x == "ty") && at != main && at != file;
        let has_modules = || {
            std::fs::read_dir(&at)
                .into_iter()
                .flatten()
                .flatten()
                .any(|e| e.path().extension().is_some_and(|x| x == "ty"))
        };
        if valid_name(name).is_ok() && (is_module || is_dir && has_modules()) {
            let (detail, kind) = if is_dir { ("directory", 19) } else { ("module", 9) };
            let label = name.to_string();
            out.push(Entry { label, kind, detail: detail.into(), docs: String::new(), snippet: None, rank: 0 });
        }
    }
    out
}

pub fn complete(p: &mut Project, path: &Path, at: (usize, usize), snippets: bool) -> Json {
    let Some(text) = p.text(path) else { return Json::Null };
    let f = SourceFile::new("", text.as_str());
    let pos = f.utf16_offset(at.0, at.1) as usize;
    let (lo, hi) = unfinished(&text, pos);
    if text[lo..].starts_with(|c: char| c.is_ascii_digit()) || inside_text(&text, lo) {
        return Json::Null;
    }
    let ctx = around(&text, lo);
    let last = |n: usize| ctx.before.len().checked_sub(n).map(|i| &ctx.before[i].tok);
    let start = ctx.since.is_empty();
    let block = ctx.blocks.last().cloned().flatten();
    let header = |t: Tok| ctx.since.iter().any(|x| x.tok == t);
    let is = |s: &str| Tok::Ident(s.into());
    let mut out: Vec<Entry> = Vec::new();
    match (last(1), last(2)) {
        (Some(Tok::At), _) => {
            for e in docs::ATTRIBUTES {
                let text = match e.1.split_once('(') {
                    Some((_, args)) => match args.trim_end_matches(')').rsplit_once("= ") {
                        Some((key, v)) => format!("{}({}= ${{1:{}}})", e.0, key, v),
                        None => format!("{}(${{1:{}}})", e.0, args.trim_end_matches(')')),
                    },
                    None => e.0.to_string(),
                };
                out.push(Entry { snippet: Some(text), ..word(e, 14, 0) });
            }
        }
        _ if header(Tok::Import) => {
            let names =
                ctx.since.iter().filter_map(|t| if let Tok::Ident(n) = &t.tok { Some(n.clone()) } else { None });
            out = modules(p, path, &names.collect::<Vec<_>>());
        }
        // the name of something new
        (Some(Tok::Let | Tok::Fn | Tok::Struct | Tok::Enum | Tok::Fsm | Tok::Const | Tok::Static), _)
        | (Some(Tok::Mut), Some(Tok::Let | Tok::Static)) => {}
        (Some(Tok::For), _) if !header(Tok::Impl) => {}
        (Some(t), _) if *t == is("trait") && ctx.since.len() == 1 => {}
        _ if start && ctx.blocks.is_empty() => out.extend(ITEMS.iter().map(|(l, t)| snippet(l, t, 0))),
        (Some(Tok::Pub), _) if ctx.blocks.is_empty() => {
            out.extend(
                ITEMS[..ITEMS.len() - 1]
                    .iter()
                    .filter(|i| i.0 != "impl" && i.0 != "import")
                    .map(|(l, t)| snippet(l, t, 0)),
            );
        }
        _ if start && (block == Some(Tok::Impl) || block == Some(is("trait"))) => {
            out.push(snippet("fn", "fn ${1:name}(${2:self}) {\n\t$0\n}", 0));
            out.push(snippet("pub fn", "pub fn ${1:name}(${2:self}) {\n\t$0\n}", 0));
        }
        (prev, _) if block == Some(Tok::Fsm) || header(Tok::Fsm) => {
            let header = header(Tok::Fsm);
            if start {
                out.push(snippet("state", "state ${1:Name} -> $0;", 0));
                out.push(snippet("terminal state", "terminal state ${1:Name};", 0));
            } else if matches!(prev, Some(Tok::Arrow | Tok::Pipe)) || header && prev == Some(&Tok::LParen) {
                let toks = lexer::lex(&text, &mut Diags::new());
                let from = ctx.before.iter().rposition(|t| t.tok == Tok::LBrace).filter(|_| !header);
                let from = from.unwrap_or(ctx.before.len());
                let block = toks[from..].iter().take_while(|t| t.tok != Tok::RBrace).collect::<Vec<_>>();
                for w in block.windows(2) {
                    if let (true, Tok::Ident(n)) = (w[0].tok == is("state"), &w[1].tok) {
                        let label = n.clone();
                        let docs = String::new();
                        out.push(Entry { label, kind: 20, detail: "state".into(), docs, snippet: None, rank: 0 });
                    }
                }
            }
        }
        _ => {
            let called = text[hi..].trim_start().starts_with(['(', ':']);
            let main = p.roots(path).into_iter().next().unwrap_or(path.to_path_buf());
            for guess in guesses(&text, &ctx.before, lo, hi).into_iter().take(3) {
                let Some((a, mut ix)) = p.check_with(&main, path, &guess) else { continue };
                let Some(c) = ix.completion.take() else { continue };
                let called = called || matches!(c.place, Place::Type | Place::Bound | Place::Unit);
                out.extend(c.items.into_iter().filter(|c| c.name != CURSOR).map(|c| entry(&a, &ix, c, called)));
                if c.place == Place::Value {
                    if start {
                        out.extend(STATEMENTS.iter().map(|(l, t)| snippet(l, t, 5)));
                    } else {
                        let words = ["if", "match", "true", "false"].map(|w| docs::find(docs::KEYWORDS, w).unwrap());
                        out.extend(words.map(|e| word(e, 14, 5)));
                    }
                }
                break;
            }
        }
    }
    out.sort_by(|a, b| (a.rank, &a.label).cmp(&(b.rank, &b.label)));
    out.dedup_by(|a, b| a.label == b.label);
    let range = range_in(&f, Span { lo: lo as u32, hi: pos as u32 });
    let items = out.into_iter().map(|e| {
        let (text, format) = match &e.snippet {
            Some(s) if snippets => (s.clone(), 2),
            _ => (e.label.clone(), 1),
        };
        let mut o = vec![
            ("label", e.label.as_str().into()),
            ("kind", e.kind.into()),
            ("sortText", format!("{}{}", e.rank, e.label).into()),
            ("insertTextFormat", format.into()),
            ("textEdit", obj([("range", range.clone()), ("newText", text.into())])),
        ];
        if !e.detail.is_empty() {
            o.push(("detail", e.detail.as_str().into()));
            o.push(("labelDetails", obj([("description", e.detail.into())])));
        }
        if !e.docs.is_empty() {
            o.push(("documentation", markdown(e.docs)));
        }
        Json::Obj(o.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    });
    items.collect::<Vec<_>>().into()
}

/// The call around `at`: its signature, and which argument this is.
pub fn signature(p: &mut Project, path: &Path, at: (usize, usize)) -> Json {
    let Some(text) = p.text(path) else { return Json::Null };
    let pos = SourceFile::new("", text.as_str()).utf16_offset(at.0, at.1) as usize;
    if inside_text(&text, pos) {
        return Json::Null;
    }
    let ctx = around(&text, pos);
    let toks = &ctx.before;
    let (mut depth, mut commas, mut open) = (0, 0, None);
    for (i, t) in toks.iter().enumerate().rev() {
        match t.tok {
            Tok::RParen | Tok::RBracket | Tok::RBrace => depth += 1,
            Tok::LParen if depth == 0 => {
                open = Some(i);
                break;
            }
            Tok::LBrace | Tok::Semi if depth == 0 => break,
            Tok::LParen | Tok::LBracket | Tok::LBrace => depth -= 1,
            Tok::Comma if depth == 0 => commas += 1,
            _ => {}
        }
        if depth < 0 {
            // an index or a struct literal: its commas are not ours
            (depth, commas) = (0, 0);
        }
    }
    let Some(name) = open.and_then(|i| i.checked_sub(1)).map(|i| &toks[i]) else { return Json::Null };
    let Tok::Ident(callee) = &name.tok else { return Json::Null };
    let k = open.unwrap() - 1;
    let prev = k.checked_sub(1).map(|i| &toks[i].tok);
    if prev == Some(&Tok::Fn) {
        return Json::Null;
    }
    let on_value = prev == Some(&Tok::Dot);
    let (lo, hi) = unfinished(&text, pos);
    let main = p.roots(path).into_iter().next().unwrap_or(path.to_path_buf());
    let mut found: Option<(String, String)> = None;
    for guess in guesses(&text, &ctx.before, lo, hi).into_iter().take(2) {
        let Some((a, ix)) = p.check_with(&main, path, &guess) else { continue };
        let Some(f) = a.file.files.iter().find(|f| Path::new(&f.name) == path) else { continue };
        if let Some(def) = ix.use_at(f.base + name.span.lo).and_then(|u| ix.defs.get(&u.1.def)) {
            let head: String = slice(&a.file, def.head).split_whitespace().collect::<Vec<_>>().join(" ");
            let head = head.trim_end_matches(';').trim().to_string();
            // without the attributes
            let from = lexer::lex(&head, &mut Diags::new()).iter().find(|t| t.tok == Tok::Fn).map(|t| t.span.lo);
            if let Some(from) = from {
                found = Some((head[from as usize..].to_string(), comment(&a.file, def)));
                break;
            }
        }
    }
    let builtin = if on_value { docs::METHODS } else { docs::FUNCTIONS };
    let found = found.or_else(|| docs::find(builtin, callee).map(|e| (e.1.to_string(), e.2.to_string())));
    let Some((label, about)) = found else { return Json::Null };
    let params = parameters(&label);
    let active = commas + usize::from(on_value && params.first().is_some_and(|(_, _, own)| *own));
    let units = |i: usize| label[..i].encode_utf16().count();
    let list = params.iter().map(|(a, b, _)| obj([("label", vec![units(*a).into(), units(*b).into()].into())]));
    let sig = obj([
        ("label", label.as_str().into()),
        ("documentation", markdown(about)),
        ("parameters", list.collect::<Vec<_>>().into()),
    ]);
    obj([("signatures", vec![sig].into()), ("activeSignature", 0.into()), ("activeParameter", active.into())])
}

/// Where the parameters in a signature are, and whether they are `self`.
fn parameters(label: &str) -> Vec<(usize, usize, bool)> {
    let toks = lexer::lex(label, &mut Diags::new());
    let mut out = Vec::new();
    let Some(open) = toks.iter().position(|t| t.tok == Tok::LParen) else { return out };
    let (mut depth, mut from) = (0, open + 1);
    for i in open + 1..toks.len() {
        match toks[i].tok {
            Tok::LParen | Tok::LBracket | Tok::Lt => depth += 1,
            Tok::RBracket | Tok::Gt => depth -= 1,
            Tok::Comma | Tok::RParen if depth == 0 => {
                if from < i {
                    let own = toks[from..i].iter().any(|t| t.tok == Tok::Ident("self".into()));
                    out.push((toks[from].span.lo as usize, toks[i - 1].span.hi as usize, own));
                }
                from = i + 1;
                if toks[i].tok == Tok::RParen {
                    break;
                }
            }
            Tok::RParen => depth -= 1,
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_and_strings() {
        for (t, inside) in [
            ("a // b", true),
            ("a // b\nc", false),
            ("a /* b", true),
            ("a /* b */ c", false),
            ("a /* /* b */ c", true),
            ("println(\"a", true),
            ("println(\"a\\\"", true),
            ("println(\"a\\\\\"", false),
            ("println(\"a\", ", false),
            ("a / b", false),
            ("", false),
        ] {
            assert_eq!(inside_text(t, t.len()), inside, "{}", t);
        }
        assert!(inside_text("f(\"abc\")", 4));
        assert!(!inside_text("f(\"abc\")", 7));
    }

    #[test]
    fn parameters_of_signatures() {
        let show = |s: &'static str| parameters(s).iter().map(|(a, b, _)| &s[*a..*b]).collect::<Vec<_>>();
        assert_eq!(
            show("fn f<T, [U]>(mut self, x: Array<T, 3>, y: f32[m]) -> T"),
            ["mut self", "x: Array<T, 3>", "y: f32[m]"]
        );
        assert_eq!(show("clamp(x, lo, hi)"), ["x", "lo", "hi"]);
        assert!(show("fn f()").is_empty());
    }

    #[test]
    fn links_to_explanations() {
        let all = crate::errors::markdown();
        assert!(all.contains("### E2003 — "));
        let url = code_url("E2021").unwrap();
        assert!(url.ends_with("ERRORS.md#e2021--implementation-does-not-match-the-trait"), "{}", url);
        assert_eq!(code_url("none"), None);
    }
}

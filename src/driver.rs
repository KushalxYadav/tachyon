//! Compiler pipeline orchestration.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::ast;
use crate::diag::{Diagnostic, Diags, SourceMap};
use crate::hir::{self, Target};
use crate::index::Index;
use crate::package::{self, Mode, Packages, Place};
use crate::{bounds, check, concurrency, exclusive, fsm, lexer, parser, realtime, recursion, wcet};

#[derive(Clone, Debug)]
pub struct Options {
    pub target: Target,
    /// CPU clock in MHz; enables the task schedulability check (E4302).
    pub cpu_mhz: Option<f64>,
    /// Bytes of stack that the whole program shares; enables E4007.
    pub stack_size: Option<u64>,
    /// Leave out `@test` functions, as in a program that is built. Otherwise
    /// only the tests of other packages are left out, but not their helpers.
    pub drop_tests: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options { target: Target::CORTEX_M, cpu_mhz: None, stack_size: None, drop_tests: false }
    }
}

impl Options {
    /// The clock of a board, unless another one is given.
    pub fn on(&self, packages: &Packages) -> Options {
        let mut o = self.clone();
        if let (Some(c), true) = (&packages.board, o.target.interrupt_entry.is_some()) {
            o.cpu_mhz = o.cpu_mhz.or(Some(c.board().mhz as f64));
        }
        o
    }
}

/// Result of running the front end and all static verifiers.
pub struct Analysis {
    /// Every loaded source file (the root first).
    pub file: SourceMap,
    pub diags: Diags,
    pub program: Option<hir::Program>,
    pub rt: Option<realtime::RtAnalysis>,
    pub wcet: Option<wcet::WcetAnalysis>,
}

impl Analysis {
    pub fn ok(&self) -> bool {
        !self.diags.has_errors() && self.program.is_some()
    }
}

/// Stack size for compiler work: recursion depth is bounded by
/// `parser::MAX_DEPTH`, and this keeps every pass far below the limit even in
/// unoptimised builds, independently of the caller's thread.
pub const COMPILER_STACK: usize = 64 << 20;

/// Run `f` on a thread with a large, fixed stack.
pub fn with_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .name("tyc".into())
        .stack_size(COMPILER_STACK)
        .spawn(f)
        .expect("cannot spawn compiler thread")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}

/// Where `import a::b;` finds `a/b.ty`.
#[derive(Clone, Debug)]
pub enum Loader {
    /// No file system: any import is an error (single-file programs).
    None,
    /// Relative to this directory (the root file's directory).
    Dir(PathBuf),
    /// In-memory files keyed by relative path (`a/b.ty`), for tests and tools.
    Map(HashMap<String, String>),
    /// A directory of which some files are open in an editor, which has a newer
    /// version of them.
    Open(PathBuf, HashMap<PathBuf, String>),
    /// The same for a program with packages.
    Packages(Packages, HashMap<PathBuf, String>),
}

impl Loader {
    fn packages(&self) -> Packages {
        match self {
            Loader::None | Loader::Map(_) => Packages::single(PathBuf::new()),
            Loader::Dir(dir) | Loader::Open(dir, _) => Packages::single(dir.clone()),
            Loader::Packages(p, _) => p.clone(),
        }
    }

    fn load(&self, packages: &Packages, at: &Place) -> Result<(String, String), String> {
        let read = |open: Option<&HashMap<PathBuf, String>>| {
            let p = packages.file(at);
            let text = match open.and_then(|o| o.get(&p)) {
                Some(t) => Ok(t.clone()),
                None => std::fs::read_to_string(&p).map_err(|e| e.to_string()),
            };
            text.map(|t| (p.display().to_string(), t))
        };
        match self {
            Loader::None => Err("imports are not available for an in-memory source".into()),
            Loader::Dir(_) => read(None),
            Loader::Open(_, open) | Loader::Packages(_, open) => read(Some(open)),
            Loader::Map(m) => {
                let rel = slashes(&at.rel);
                m.get(&rel).map(|t| (rel, t.clone())).ok_or_else(|| "not found".to_string())
            }
        }
    }
}

fn slashes(p: &Path) -> String {
    p.display().to_string().replace('\\', "/")
}

/// Lex, parse, type-check and verify a single in-memory source `text`.
pub fn analyze(name: &str, text: &str, opts: &Options) -> Analysis {
    analyze_with(name, text, Loader::None, opts)
}

/// Analyze the program rooted at `path`; imports resolve relative to its
/// directory, or to that of its `tachyon.toml`. The network is not used.
pub fn analyze_path(path: &Path, opts: &Options) -> Result<Analysis, String> {
    analyze_package(path, package::for_file(path, Mode::Look), opts)
}

/// Analyze the program rooted at `path`, which has these packages.
pub fn analyze_package(path: &Path, mut packages: Packages, opts: &Options) -> Result<Analysis, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read `{}`: {}", path.display(), e))?;
    if let Some(p) = &packages.problem {
        return Err(p.to_string());
    }
    let opts = &opts.on(&packages);
    shorten(&mut packages);
    Ok(analyze_with(&path.display().to_string(), &text, Loader::Packages(packages, HashMap::new()), opts))
}

/// Names in messages are relative to where the user is.
fn shorten(packages: &mut Packages) {
    if let Ok(here) = std::env::current_dir() {
        for p in &mut packages.list {
            if let Ok(short) = p.dir.strip_prefix(&here) {
                p.dir = short.to_path_buf();
            }
        }
    }
}

/// Analyze modules of a program, given relative to its directory, without a
/// main file. The result also has their names in the source map.
pub fn analyze_modules(
    files: &[PathBuf],
    mut packages: Packages,
    opts: &Options,
) -> Result<(Analysis, Vec<PathBuf>), String> {
    if let Some(p) = &packages.problem {
        return Err(p.to_string());
    }
    shorten(&mut packages);
    let mut places = Vec::new();
    for f in files {
        let path = f.with_extension("");
        let names: Vec<String> = path.iter().map(|c| c.to_string_lossy().into_owned()).collect();
        places.push(Place { package: 0, rel: f.clone(), name: names.join("::") });
    }
    let names = places.iter().map(|p| packages.file(p)).collect();
    let opts = opts.clone();
    let a = with_stack(move || {
        let mut diags = Diags::new();
        let loader = Loader::Packages(packages, HashMap::new());
        let (file, mut mods) = load_with("tests", "", &places, &loader, &mut diags);
        select(&mut mods, &opts);
        verify(file, &mods, diags, &opts, None).0
    });
    Ok((a, names))
}

/// Leaves out the tests that are not wanted.
fn select(mods: &mut [check::Module], opts: &Options) {
    for m in mods {
        let other = m.package != 0;
        m.ast.items.retain(|i| match i {
            ast::Item::Fn(f) if opts.drop_tests => !f.is_test(),
            ast::Item::Fn(f) if other => !f.is_test_case(),
            _ => true,
        });
    }
}

/// Analyze `text` as the root module, loading imports through `loader`.
pub fn analyze_with(name: &str, text: &str, loader: Loader, opts: &Options) -> Analysis {
    let (name, text, opts) = (name.to_string(), text.to_string(), opts.clone());
    with_stack(move || analyze_here(&name, &text, &loader, &opts))
}

fn parse_file(map: &mut SourceMap, name: &str, text: &str, diags: &mut Diags) -> ast::Program {
    let idx = map.add(name, text);
    let base = map.files[idx].base;
    let toks = lexer::lex_at(&map.files[idx].text, base, diags);
    parser::parse(toks, diags)
}

/// Load the root module and, transitively, every module it imports. Each
/// module is loaded once, so import cycles are fine.
pub fn load_modules(name: &str, text: &str, loader: &Loader, diags: &mut Diags) -> (SourceMap, Vec<check::Module>) {
    load_with(name, text, &[], loader, diags)
}

/// The same with more modules that need not be imported.
fn load_with(
    name: &str,
    text: &str,
    more: &[Place],
    loader: &Loader,
    diags: &mut Diags,
) -> (SourceMap, Vec<check::Module>) {
    let mut map = SourceMap::new(name);
    let root = parse_file(&mut map, name, text, diags);
    let mut mods = vec![check::Module { name: String::new(), ast: root, package: 0, imports: Vec::new() }];
    let packages = loader.packages();
    let mut index: HashMap<String, usize> = HashMap::new();
    for place in more {
        match loader.load(&packages, place) {
            Ok((display, src)) => {
                let ast = parse_file(&mut map, &display, &src, diags);
                index.insert(place.name.clone(), mods.len());
                mods.push(check::Module { name: place.name.clone(), ast, package: place.package, imports: vec![] });
            }
            Err(why) => {
                let msg = format!("cannot read `{}`: {}", packages.file(place).display(), why);
                diags.push(Diagnostic::error("E1009", crate::diag::Span::DUMMY, msg));
            }
        }
    }
    let mut i = 0;
    while i < mods.len() {
        let imports: Vec<ast::ImportDecl> = mods[i]
            .ast
            .items
            .iter()
            .filter_map(|it| if let ast::Item::Import(d) = it { Some(d.clone()) } else { None })
            .collect();
        for imp in imports {
            let path: Vec<&str> = imp.path.iter().map(|s| s.name.as_str()).collect();
            let place = packages.locate(mods[i].package, &path);
            let target = match index.get(&place.name) {
                Some(&t) => Some(t),
                None => match loader.load(&packages, &place) {
                    Ok((display, src)) => {
                        let ast = parse_file(&mut map, &display, &src, diags);
                        let t = mods.len();
                        let (name, package) = (place.name.clone(), place.package);
                        mods.push(check::Module { name, ast, package, imports: Vec::new() });
                        index.insert(place.name.clone(), t);
                        Some(t)
                    }
                    Err(why) => {
                        let rel = slashes(&place.rel);
                        let base = match (place.package, packages.files.is_empty()) {
                            (0, true) => "relative to the root file".to_string(),
                            (0, false) => format!("next to `{}`", package::manifest::MANIFEST),
                            (p, _) => format!("in package `{}`", packages.list[p].name),
                        };
                        let msg = format!("cannot find module `{}`", path.join("::"));
                        let mut d = Diagnostic::error("E1009", imp.span, msg)
                            .note(format!("looked for `{}` {} ({})", rel, base, why));
                        if let Some(p) = &packages.problem {
                            d = d.note(format!("the packages of this program are not known: {}", p));
                        }
                        diags.push(d);
                        None
                    }
                },
            };
            if let Some(t) = target {
                mods[i].imports.push((imp.local_name().clone(), t));
            }
        }
        i += 1;
    }
    (map, mods)
}

/// Like [`analyze_with`], but on the current thread.
pub fn analyze_here(name: &str, text: &str, loader: &Loader, opts: &Options) -> Analysis {
    let mut diags = Diags::new();
    let (file, mut mods) = load_modules(name, text, loader, &mut diags);
    select(&mut mods, opts);
    verify(file, &mods, diags, opts, None).0
}

/// The same, with an index of the names in the program. What the parser can
/// make sense of is indexed even if there are errors in the syntax.
pub fn analyze_and_index(name: &str, text: &str, loader: &Loader, opts: &Options) -> (Analysis, Index) {
    let mut diags = Diags::new();
    let (file, mut mods) = load_modules(name, text, loader, &mut diags);
    select(&mut mods, opts);
    let index = Index::new(&mods);
    let (a, index) = verify(file, &mods, diags, opts, Some(index));
    let mut index = index.unwrap_or_default();
    index.trim(&a.file);
    (a, index)
}

fn verify(
    file: SourceMap,
    mods: &[check::Module],
    mut diags: Diags,
    opts: &Options,
    index: Option<Index>,
) -> (Analysis, Option<Index>) {
    if diags.has_errors() {
        diags.sort();
        let index = index.and_then(|ix| check::check_and_index(mods, &mut Diags::new(), Some(ix)).1);
        return (Analysis { file, diags, program: None, rt: None, wcet: None }, index);
    }
    let (program, index) = check::check_and_index(mods, &mut diags, index);
    exclusive::verify(&program, &mut diags);
    bounds::verify(&program, &mut diags);
    let mut rt = None;
    let mut wcet = None;
    if !diags.has_errors() {
        rt = Some(realtime::verify(&program, &opts.target, opts.stack_size, &mut diags));
        let calls = &rt.as_ref().unwrap().calls;
        recursion::verify(&program, calls, &mut diags);
        wcet = Some(wcet::analyze(&program, &opts.target, calls, opts.cpu_mhz, &mut diags));
        fsm::verify(&program, &mut diags);
        concurrency::verify(&program, &mut diags);
    }
    diags.sort();
    let program = if diags.has_errors() { None } else { Some(program) };
    (Analysis { file, diags, program, rt, wcet }, index)
}

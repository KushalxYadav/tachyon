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
}

impl Default for Options {
    fn default() -> Self {
        Options { target: Target::CORTEX_M, cpu_mhz: None, stack_size: None }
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
    // names in messages are relative to where the user is
    if let Ok(here) = std::env::current_dir() {
        for p in &mut packages.list {
            if let Ok(short) = p.dir.strip_prefix(&here) {
                p.dir = short.to_path_buf();
            }
        }
    }
    Ok(analyze_with(&path.display().to_string(), &text, Loader::Packages(packages, HashMap::new()), opts))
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
    let mut map = SourceMap::new(name);
    let root = parse_file(&mut map, name, text, diags);
    let mut mods = vec![check::Module { name: String::new(), ast: root, imports: Vec::new() }];
    let packages = loader.packages();
    // the package of each module
    let mut owner = vec![0];
    let mut index: HashMap<String, usize> = HashMap::new();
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
            let place = packages.locate(owner[i], &path);
            let target = match index.get(&place.name) {
                Some(&t) => Some(t),
                None => match loader.load(&packages, &place) {
                    Ok((display, src)) => {
                        let ast = parse_file(&mut map, &display, &src, diags);
                        let t = mods.len();
                        mods.push(check::Module { name: place.name.clone(), ast, imports: Vec::new() });
                        owner.push(place.package);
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
    let (file, mods) = load_modules(name, text, loader, &mut diags);
    verify(file, &mods, diags, opts, None).0
}

/// The same, with an index of the names in the program. What the parser can
/// make sense of is indexed even if there are errors in the syntax.
pub fn analyze_and_index(name: &str, text: &str, loader: &Loader, opts: &Options) -> (Analysis, Index) {
    let mut diags = Diags::new();
    let (file, mods) = load_modules(name, text, loader, &mut diags);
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

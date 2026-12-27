//! Packages: programs that use modules of other projects.
//!
//! `tachyon.toml` names the dependencies of a package. Each is a directory or a
//! release in a git repository. A dependency on release 1.2.0 means that one or
//! a later compatible one, and the program gets the lowest release that is
//! enough for everybody who asks. So nothing changes until a manifest does, and
//! there is only one version of each package in a program.

use std::collections::{BTreeMap, HashSet, VecDeque};
use std::path::{Component, Path, PathBuf};

use crate::board::Config;
use git::{Fetch, Git};
use manifest::{Dep, Lock, Locked, Manifest, Problem, Source, Version, Want, LOCK, MANIFEST};

pub mod commands;
pub mod git;
pub mod manifest;
pub(crate) mod toml;

/// A package in a program. `import name::a::b;` is `a/b.ty` in its directory,
/// and `import name;` is `lib.ty`.
#[derive(Clone, Debug)]
pub struct Package {
    /// Empty for the program itself.
    pub name: String,
    pub dir: PathBuf,
    /// What it can import, by name.
    pub deps: BTreeMap<String, usize>,
    /// C files that belong to it.
    pub c: Vec<PathBuf>,
    /// The release, commit or path, to show.
    pub origin: String,
}

/// All packages of a program; the first one is the program itself.
#[derive(Clone, Debug, Default)]
pub struct Packages {
    pub list: Vec<Package>,
    /// The manifests and the lock file that this follows from, there or not.
    pub files: Vec<PathBuf>,
    /// Why some of them are missing.
    pub problem: Option<Problem>,
    /// The program is firmware for this board.
    pub board: Option<Config>,
}

/// Where a module is.
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub package: usize,
    /// Relative to the directory of the package.
    pub rel: PathBuf,
    /// Its full name, as in messages.
    pub name: String,
}

impl Packages {
    /// Only the modules in this directory.
    pub fn single(dir: PathBuf) -> Packages {
        let own = Package { name: String::new(), dir, deps: BTreeMap::new(), c: vec![], origin: String::new() };
        Packages { list: vec![own], files: vec![], problem: None, board: None }
    }

    /// The module that `import path;` in a file of package `from` is.
    pub fn locate(&self, from: usize, path: &[&str]) -> Place {
        let dep = self.list.get(from).and_then(|p| p.deps.get(path[0]));
        let (package, rest) = match dep {
            Some(&d) if path.len() == 1 => (d, &["lib"][..]),
            Some(&d) => (d, &path[1..]),
            None => (from, path),
        };
        // the same module by any way: `lib` in the package, its name outside
        let whole = package != 0 && rest == ["lib"];
        let mut name = self.list.get(package).map_or(String::new(), |p| p.name.clone());
        if !whole {
            if !name.is_empty() {
                name += "::";
            }
            name += &rest.join("::");
        }
        Place { package, rel: rest.iter().collect::<PathBuf>().with_extension("ty"), name }
    }

    pub fn file(&self, p: &Place) -> PathBuf {
        self.list[p.package].dir.join(&p.rel)
    }
}

/// `a/./b/../c` as `a/c`.
fn normal(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir if matches!(out.components().next_back(), Some(Component::Normal(_))) => {
                out.pop();
            }
            Component::ParentDir if out.has_root() => {}
            c => out.push(c),
        }
    }
    out
}

/// `file` relative to the package in `dir`.
pub fn inside(dir: &Path, file: &Path) -> Option<PathBuf> {
    let here = std::env::current_dir().ok()?;
    let full = normal(&here.join(file));
    full.strip_prefix(normal(&here.join(dir))).ok().map(Path::to_path_buf)
}

/// The directory of the package that a file or directory belongs to.
pub fn find(at: &Path) -> Option<PathBuf> {
    let at = normal(&std::path::absolute(at).ok()?);
    at.ancestors().find(|d| d.join(MANIFEST).is_file()).map(Path::to_path_buf)
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    /// Download what is missing and update the lock file.
    Online,
    /// Do not use the network.
    Offline,
    /// Like `Offline`, but do not write anything either: for editors.
    Look,
    /// Download what is missing, but refuse to change the lock file.
    Locked,
}

/// The packages of the program in `dir`, which has a manifest. If they cannot
/// be found, `problem` says why, and there is only the program itself.
pub fn load(dir: &Path, mode: Mode) -> Packages {
    let mut files = vec![dir.join(MANIFEST), dir.join(LOCK)];
    let mut board = None;
    let done = (|| {
        let whole = |file: &str, text| Problem { file: dir.join(file), line: 0, text };
        let root = Manifest::read(dir)?;
        board = root.board.clone();
        let lock = Lock::read(dir)?;
        let home = git::home().map_err(|e| whole(MANIFEST, e))?;
        let mut git = Git { home, offline: matches!(mode, Mode::Offline | Mode::Look) };
        let (list, new) = resolve(dir, &root, &lock, &mut git, &mut files)?;
        if new != lock && mode != Mode::Look {
            if mode == Mode::Locked {
                return Err(whole(
                    LOCK,
                    "does not fit the manifest any more; run `tyc fetch` without `--locked`".into(),
                ));
            }
            let file = dir.join(LOCK);
            let written =
                if new.0.is_empty() { std::fs::remove_file(&file) } else { std::fs::write(&file, new.show()) };
            written.map_err(|e| whole(LOCK, format!("cannot be written: {}", e)))?;
        }
        Ok(list)
    })();
    match done {
        Ok(list) => Packages { list, files, problem: None, board },
        Err(p) => Packages { files, problem: Some(p), ..Packages::single(dir.to_path_buf()) },
    }
}

/// Where a chosen package comes from.
#[derive(Clone, Debug, PartialEq)]
enum Origin {
    Dir(PathBuf),
    Git(String, Want),
}

impl Origin {
    fn show(&self) -> String {
        match self {
            Origin::Dir(d) => d.display().to_string(),
            Origin::Git(url, w) => format!("{} from {}", w, url),
        }
    }

    fn same(&self, o: &Origin) -> bool {
        match (self, o) {
            (Origin::Git(a, v), Origin::Git(b, w)) => plain_url(a) == plain_url(b) && v == w,
            (a, b) => a == b,
        }
    }
}

/// The same repository can be written with or without `.git`.
fn plain_url(s: &str) -> &str {
    s.trim_end_matches('/').trim_end_matches(".git")
}

/// A package as somebody asks for it.
#[derive(Clone)]
struct Node {
    dir: PathBuf,
    manifest: Manifest,
    /// The repository that it may not leave.
    within: Option<PathBuf>,
}

struct Resolver<'x> {
    root: Vec<(String, Origin)>,
    lock: &'x Lock,
    fetch: &'x mut dyn Fetch,
    files: &'x mut Vec<PathBuf>,
    nodes: BTreeMap<(String, String), Node>,
    used: Vec<Locked>,
    /// The latest release that anybody asks for, among compatible ones.
    highest: BTreeMap<(String, String, Version), Version>,
}

impl Resolver<'_> {
    /// Where a dependency really comes from: the program has the last word.
    fn settle(&self, name: &str, asked: Origin) -> Origin {
        match (self.root.iter().find(|r| r.0 == name).map(|r| &r.1), asked) {
            (Some(Origin::Git(url, Want::Version(_))), Origin::Git(_, Want::Version(v))) => {
                Origin::Git(url.clone(), Want::Version(v))
            }
            (Some(o), _) => o.clone(),
            (None, o) => o,
        }
    }

    fn node(&mut self, name: &str, origin: &Origin, within: Option<&PathBuf>) -> Result<Node, String> {
        let key = (name.to_string(), origin.show());
        if let Some(n) = self.nodes.get(&key) {
            return Ok(n.clone());
        }
        let (dir, within) = match origin {
            Origin::Dir(p) => (p.clone(), within.filter(|w| p.starts_with(w)).cloned()),
            Origin::Git(url, want) => {
                let what = |e: String| format!("`{}`: {}", name, e);
                let commit = match self.lock.find(name, url, want) {
                    Some(c) => c.to_string(),
                    None => want.commit(url, self.fetch).map_err(what)?,
                };
                let dir = self.fetch.files(name, url, &commit).map_err(what)?;
                self.used.push(Locked { name: name.into(), git: url.clone(), want: want.clone(), commit });
                (dir.clone(), Some(dir))
            }
        };
        let file = dir.join(MANIFEST);
        if !self.files.contains(&file) {
            self.files.push(file.clone());
        }
        if !file.is_file() {
            return Err(format!("`{}` is no package: there is no `{}` in {}", name, MANIFEST, dir.display()));
        }
        let manifest = Manifest::read(&dir).map_err(|e| e.to_string())?;
        if manifest.name != name {
            return Err(format!("this package is called `{}`, not `{}`", manifest.name, name));
        }
        let n = Node { dir, manifest, within };
        self.nodes.insert(key, n.clone());
        Ok(n)
    }
}

/// Finds all packages that a program needs, and the commits that they are.
///
/// First it goes through every release that somebody asks for, and all that
/// those ask for. The program gets the latest of these. Which one that is does
/// not depend on the order in which they are found.
pub fn resolve(
    dir: &Path,
    root: &Manifest,
    lock: &Lock,
    fetch: &mut dyn Fetch,
    files: &mut Vec<PathBuf>,
) -> Result<(Vec<Package>, Lock), Problem> {
    let fail = |at: &Path, line, text| Problem { file: at.join(MANIFEST), line, text };
    let mut r = Resolver {
        root: Vec::new(),
        lock,
        fetch,
        files,
        nodes: BTreeMap::new(),
        used: Vec::new(),
        highest: BTreeMap::new(),
    };
    for d in &root.deps {
        let o = origin_of(d, dir, None).map_err(|e| fail(dir, d.line, e))?;
        r.root.push((d.name.clone(), o));
    }
    let top = Node { dir: dir.to_path_buf(), manifest: root.clone(), within: None };
    let group = |name: &str, url: &str, v: Version| (name.to_string(), plain_url(url).to_string(), v.first());

    let mut queue = VecDeque::from([top.clone()]);
    let mut seen: HashSet<(String, String)> = HashSet::new();
    while let Some(n) = queue.pop_front() {
        for d in &n.manifest.deps {
            let fail = |text| fail(&n.dir, d.line, text);
            if d.name == root.name {
                return Err(fail(format!("`{}` is the program itself and cannot be a dependency", d.name)));
            }
            let asked = origin_of(d, &n.dir, n.within.as_deref()).map_err(fail)?;
            let o = r.settle(&d.name, asked);
            if let Origin::Git(url, Want::Version(v)) = &o {
                let top = r.highest.entry(group(&d.name, url, *v)).or_insert(*v);
                *top = (*top).max(*v);
            }
            if seen.insert((d.name.clone(), o.show())) {
                queue.push_back(r.node(&d.name, &o, n.within.as_ref()).map_err(fail)?);
            }
        }
    }

    // now only what is chosen
    let mut chosen: BTreeMap<String, (Origin, String, usize)> = BTreeMap::new();
    let package = |n: &Node, name: String, origin: String| Package {
        name,
        dir: n.dir.clone(),
        deps: BTreeMap::new(),
        c: n.manifest.c.iter().map(|c| n.dir.join(c)).collect(),
        origin,
    };
    let mut list = vec![package(&top, String::new(), String::new())];
    let mut nodes = vec![top];
    let mut i = 0;
    while i < nodes.len() {
        let n = nodes[i].clone();
        let by = if i == 0 { "the program".to_string() } else { format!("`{}`", n.manifest.name) };
        for d in &n.manifest.deps {
            let fail = |text| fail(&n.dir, d.line, text);
            let asked = origin_of(d, &n.dir, n.within.as_deref()).map_err(fail)?;
            let o = match r.settle(&d.name, asked) {
                Origin::Git(url, Want::Version(v)) => {
                    let v = r.highest[&group(&d.name, &url, v)];
                    Origin::Git(url, Want::Version(v))
                }
                o => o,
            };
            let at = match chosen.get(&d.name) {
                Some((old, _, at)) if old.same(&o) => *at,
                Some((old, first, _)) => {
                    let hint = match (old, &o) {
                        (Origin::Git(a, Want::Version(_)), Origin::Git(b, Want::Version(_)))
                            if plain_url(a) == plain_url(b) =>
                        {
                            "these releases are not compatible"
                        }
                        _ => "choose one in the `[dependencies]` of the program",
                    };
                    let (a, b) = (old.show(), o.show());
                    let text = format!("`{}` is needed in two ways: {} by {}, but {} by {}", d.name, a, first, b, by);
                    return Err(fail(format!("{}; {}", text, hint)));
                }
                None => {
                    let new = r.node(&d.name, &o, n.within.as_ref()).map_err(fail)?;
                    list.push(package(&new, d.name.clone(), o.show()));
                    nodes.push(new);
                    chosen.insert(d.name.clone(), (o, by.clone(), nodes.len() - 1));
                    nodes.len() - 1
                }
            };
            list[i].deps.insert(d.name.clone(), at);
        }
        i += 1;
    }
    no_double_names(&list).map_err(|e| fail(dir, 0, e))?;
    let key = |l: &Locked| (l.name.clone(), l.git.clone(), l.want.to_string());
    r.used.sort_by_key(key);
    r.used.dedup();
    Ok((list, Lock(r.used)))
}

fn origin_of(d: &Dep, at: &Path, within: Option<&Path>) -> Result<Origin, String> {
    Ok(match &d.source {
        Source::Git(url, want) => Origin::Git(url.clone(), want.clone()),
        Source::Path(p) => {
            let dir = normal(&at.join(p));
            // what is downloaded may not reach into the rest of the disk
            if within.is_some_and(|w| !dir.starts_with(w)) {
                return Err(format!("`{}` is outside of the repository of this package", p));
            }
            Origin::Dir(dir)
        }
    })
}

/// A module of the program and one of a package could have the same full name.
fn no_double_names(list: &[Package]) -> Result<(), String> {
    fn has_modules(dir: &Path, depth: usize) -> bool {
        std::fs::read_dir(dir).into_iter().flatten().flatten().any(|e| {
            let p = e.path();
            p.extension().is_some_and(|x| x == "ty") || depth < 4 && p.is_dir() && has_modules(&p, depth + 1)
        })
    }
    let own = &list[0];
    for p in &list[1..] {
        let at = own.dir.join(&p.name);
        let direct = own.deps.contains_key(&p.name);
        let here = at == p.dir && direct;
        if at.with_extension("ty").is_file() || !here && has_modules(&at, 0) {
            return Err(format!("the program has modules in `{0}`, and `{0}` is also a package; rename one", p.name));
        }
    }
    Ok(())
}

/// The packages for a program with this main file; without a manifest only the
/// modules next to it.
pub fn for_file(main: &Path, mode: Mode) -> Packages {
    match find(main) {
        Some(dir) => load(&dir, mode),
        None => Packages::single(main.parent().unwrap_or(Path::new("")).to_path_buf()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths() {
        for (a, b) in
            [("/a/./b/../c", "/a/c"), ("/../a", "/a"), ("../a/..", ".."), ("/a/b/../../..", "/"), ("a/..", "")]
        {
            assert_eq!(normal(Path::new(a)), PathBuf::from(b), "{}", a);
        }
    }

    #[test]
    fn modules_of_packages() {
        let mut p = Packages::single("/w".into());
        p.list[0].deps.insert("f".into(), 1);
        p.list.push(Package { name: "f".into(), dir: "/f".into(), ..p.list[0].clone() });
        p.list[1].deps.clear();
        let at = |from: usize, path: &str| {
            let l = p.locate(from, &path.split("::").collect::<Vec<_>>());
            format!("{} {}", p.file(&l).display(), l.name)
        };
        assert_eq!(at(0, "a::b"), "/w/a/b.ty a::b");
        assert_eq!(at(0, "f"), "/f/lib.ty f");
        assert_eq!(at(0, "f::x::y"), "/f/x/y.ty f::x::y");
        assert_eq!(at(1, "x"), "/f/x.ty f::x");
        assert_eq!(at(1, "f"), "/f/f.ty f::f");
        assert_eq!(at(1, "lib"), "/f/lib.ty f");
        assert_eq!(at(0, "f::lib"), "/f/lib.ty f");
        assert_eq!(at(0, "lib"), "/w/lib.ty lib");
    }
}

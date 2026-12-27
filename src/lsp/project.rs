//! Which files belong together. An editor opens single files, but a module is
//! only checked as a part of the programs that import it.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use crate::diag::Diags;
use crate::driver::{analyze_and_index, with_stack, Analysis, Loader, Options};
use crate::index::{Index, Kind};
use crate::lexer::{self, Tok};
use crate::package::{self, Mode, Packages};

/// Directories hold programs, not archives: do not read more than this.
const MAX_FILES: usize = 400;
/// A module is checked in this many programs at most.
const MAX_ROOTS: usize = 4;
/// How far up a program may be when no folder is open.
const MAX_UP: usize = 4;

/// The version of a file.
#[derive(Clone, PartialEq, Debug)]
pub enum Stamp {
    Missing,
    Disk(Option<SystemTime>, u64),
    /// Open in the editor; counts all changes.
    Open(u64),
}

pub struct Checked {
    pub analysis: Analysis,
    pub index: Index,
    /// The files it depends on, also those that could not be found.
    files: Vec<(PathBuf, Stamp)>,
}

impl Checked {
    /// Whether the main file has the function where a program starts.
    pub fn has_main(&self) -> bool {
        let f = &self.analysis.file.files[0];
        self.index.defs.iter().any(|(at, d)| f.contains(at.lo) && d.kind == Kind::Function && d.name == "main")
    }

    /// The number of the file in the source map.
    pub fn file(&self, path: &Path) -> Option<usize> {
        self.analysis.file.files.iter().position(|f| Path::new(&f.name) == path)
    }
}

#[derive(Default)]
pub struct Project {
    pub folders: Vec<PathBuf>,
    pub options: Options,
    /// Files open in the editor, with their text.
    open: HashMap<PathBuf, (u64, String)>,
    changes: u64,
    imports: HashMap<PathBuf, (Stamp, Vec<Vec<String>>)>,
    /// By the directory of the manifest, with the files that they depend on.
    packages: HashMap<PathBuf, (Vec<(PathBuf, Stamp)>, Packages)>,
    checked: HashMap<PathBuf, Checked>,
}

impl Project {
    pub fn set(&mut self, path: PathBuf, text: String) {
        self.changes += 1;
        self.open.insert(path, (self.changes, text));
    }

    pub fn close(&mut self, path: &Path) {
        self.open.remove(path);
    }

    pub fn is_open(&self, path: &Path) -> bool {
        self.open.contains_key(path)
    }

    pub fn open_files(&self) -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = self.open.keys().cloned().collect();
        out.sort();
        out
    }

    pub fn text(&self, path: &Path) -> Option<String> {
        match self.open.get(path) {
            Some((_, t)) => Some(t.clone()),
            None => std::fs::read_to_string(path).ok(),
        }
    }

    fn stamp(&self, path: &Path) -> Stamp {
        if let Some((v, _)) = self.open.get(path) {
            return Stamp::Open(*v);
        }
        match std::fs::metadata(path) {
            Ok(m) if m.is_file() => Stamp::Disk(m.modified().ok(), m.len()),
            _ => Stamp::Missing,
        }
    }

    /// The packages of the program with this main file.
    pub fn packages(&mut self, main: &Path) -> Packages {
        let Some(dir) = package::find(main).filter(|_| main.is_absolute()) else {
            return Packages::single(main.parent().unwrap_or(Path::new("")).to_path_buf());
        };
        if let Some((files, p)) = self.packages.get(&dir) {
            if files.iter().all(|(f, s)| self.stamp(f) == *s) {
                return p.clone();
            }
        }
        let p = package::load(&dir, Mode::Look);
        let files = p.files.iter().map(|f| (f.clone(), self.stamp(f))).collect();
        self.packages.insert(dir, (files, p.clone()));
        p
    }

    /// The paths that a file imports.
    fn imports(&mut self, path: &Path) -> Vec<Vec<String>> {
        let stamp = self.stamp(path);
        if let Some((s, found)) = self.imports.get(path) {
            if *s == stamp {
                return found.clone();
            }
        }
        let found = self.text(path).map(|t| imports_in(&t)).unwrap_or_default();
        self.imports.insert(path.to_path_buf(), (stamp, found.clone()));
        found
    }

    /// Every file that a program with this main file consists of.
    fn program(&mut self, main: &Path) -> Vec<PathBuf> {
        let packages = self.packages(main);
        let mut out = vec![main.to_path_buf()];
        let mut owner = vec![0];
        let mut i = 0;
        while i < out.len() && out.len() < MAX_FILES {
            for path in self.imports(&out[i].clone()) {
                let place = packages.locate(owner[i], &path.iter().map(String::as_str).collect::<Vec<_>>());
                let p = packages.file(&place);
                if !out.contains(&p) {
                    out.push(p);
                    owner.push(place.package);
                }
            }
            i += 1;
        }
        out
    }

    /// The Tachyon files in a directory, on disk or only in the editor.
    fn files_in(&self, dir: &Path) -> BTreeSet<PathBuf> {
        let is_ty = |p: &PathBuf| p.extension().is_some_and(|e| e == "ty");
        let listed = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path());
        let open = self.open.keys().filter(|p| p.parent() == Some(dir)).cloned();
        listed.filter(is_ty).take(MAX_FILES).chain(open).collect()
    }

    /// The main files of the programs that `path` is a part of; itself if no
    /// other file imports it.
    pub fn roots(&mut self, path: &Path) -> Vec<PathBuf> {
        let known = self.checked.iter().filter(|(m, c)| *m != path && c.files.iter().any(|(f, _)| f == path));
        let mut known: Vec<PathBuf> = known.map(|(m, _)| m.clone()).collect();
        let folder = self.folders.iter().filter(|f| path.starts_with(f)).max_by_key(|f| f.as_os_str().len()).cloned();
        let mut dirs: Vec<PathBuf> = Vec::new();
        for d in path.ancestors().skip(1) {
            match &folder {
                Some(f) if !d.starts_with(f) => break,
                None if dirs.len() == MAX_UP => break,
                _ => dirs.push(d.to_path_buf()),
            }
        }
        let mut out = Vec::new();
        for d in dirs {
            // main files are next to the directories that they import from
            let users: Vec<(PathBuf, Vec<PathBuf>)> = self
                .files_in(&d)
                .into_iter()
                .filter(|f| f != path)
                .map(|f| (f.clone(), self.program(&f)))
                .filter(|(_, p)| p.iter().any(|x| x == path))
                .collect();
            for (f, own) in &users {
                // not one that is itself a part of a larger one; of those that
                // import each other the first
                let part = users.iter().any(|(g, p)| g != f && p.contains(f) && (!own.contains(g) || g < f));
                if !part {
                    out.push(f.clone());
                }
            }
        }
        if out.is_empty() && folder.is_none() {
            // a file of a downloaded package belongs to the program that led here
            known.sort();
            out = known;
        }
        out.truncate(MAX_ROOTS);
        if out.is_empty() {
            out.push(path.to_path_buf());
        }
        out
    }

    fn analyze(&self, main: &Path, packages: Packages, changed: Option<(&Path, &str)>) -> Option<(Analysis, Index)> {
        let mut open: HashMap<PathBuf, String> = self.open.iter().map(|(p, (_, t))| (p.clone(), t.clone())).collect();
        if let Some((p, t)) = changed {
            open.insert(p.to_path_buf(), t.to_string());
        }
        let text = match open.get(main) {
            Some(t) => t.clone(),
            None => std::fs::read_to_string(main).ok()?,
        };
        let (name, opts) = (main.display().to_string(), self.options.on(&packages));
        // an editor should survive what the compiler does not
        let job = move || with_stack(move || analyze_and_index(&name, &text, &Loader::Packages(packages, open), &opts));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(job)).ok()
    }

    /// The program with this main file, checked in its present state.
    pub fn check(&mut self, main: &Path) -> Option<&Checked> {
        let packages = self.packages(main);
        let program = self.program(main).into_iter().chain(packages.files.iter().cloned());
        let files: Vec<(PathBuf, Stamp)> = program.map(|p| (p.clone(), self.stamp(&p))).collect();
        if self.checked.get(main).is_none_or(|c| c.files != files) {
            let Some((analysis, index)) = self.analyze(main, packages, None) else {
                self.checked.remove(main);
                return None;
            };
            self.checked.insert(main.to_path_buf(), Checked { analysis, index, files });
        }
        self.checked.get(main)
    }

    /// The same as if `path` had another text.
    pub fn check_with(&mut self, main: &Path, path: &Path, text: &str) -> Option<(Analysis, Index)> {
        let packages = self.packages(main);
        self.analyze(main, packages, Some((path, text)))
    }

    /// The same with several files changed.
    pub fn check_changed(&self, main: &Path, texts: &HashMap<PathBuf, String>) -> Option<(Analysis, Index)> {
        let mut other = Project { options: self.options.clone(), open: self.open.clone(), ..Project::default() };
        other.open.extend(texts.iter().map(|(p, t)| (p.clone(), (0, t.clone()))));
        let packages = other.packages(main);
        other.analyze(main, packages, None)
    }

    /// Forget the options and results; the files stay open.
    pub fn reset(&mut self, options: Options) {
        self.options = options;
        self.checked.clear();
    }

    /// Forget programs that no open file needs.
    pub fn keep(&mut self, mains: &BTreeSet<PathBuf>) {
        self.checked.retain(|m, _| mains.contains(m));
    }
}

/// The paths of the imports in `text`, whether it can be parsed or not.
fn imports_in(text: &str) -> Vec<Vec<String>> {
    let toks = lexer::lex(text, &mut Diags::new());
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if toks[i].tok == Tok::Import {
            let mut path = Vec::new();
            while let Some(Tok::Ident(name)) = toks.get(i + 1).map(|t| &t.tok) {
                path.push(name.clone());
                i += 2;
                if toks.get(i).map(|t| &t.tok) != Some(&Tok::ColonColon) {
                    break;
                }
            }
            if path.is_empty() {
                i += 1;
                continue;
            }
            out.push(path);
        } else {
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_of_unfinished_files() {
        let find = |t: &str| imports_in(t).iter().map(|p| p.join("/")).collect::<Vec<_>>().join(" ");
        assert_eq!(find("import a::b as c; import d; fn f( { import e::f;"), "a/b d e/f");
        assert_eq!(find("import ; import a:: import b"), "a b");
        assert_eq!(find("import"), "");
        assert_eq!(find("// import a;\n"), "");
    }

    #[test]
    fn a_module_belongs_to_the_programs_that_import_it() {
        let mut p = Project { folders: vec!["/w".into()], ..Project::default() };
        for (f, t) in [
            ("/w/main.ty", "import ctl::pid; import app;"),
            ("/w/app.ty", "import ctl::pid;"),
            ("/w/test.ty", "import ctl::pid;"),
            ("/w/other.ty", "import pid;"),
            ("/w/ctl/pid.ty", "import ctl::math;"),
            ("/w/ctl/math.ty", ""),
            ("/w/x.ty", "import y;"),
            ("/w/y.ty", "import x;"),
        ] {
            p.set(f.into(), t.into());
        }
        let mut roots = |f: &str| p.roots(Path::new(f)).iter().map(|r| r.display().to_string()).collect::<Vec<_>>();
        assert_eq!(roots("/w/ctl/pid.ty"), ["/w/main.ty", "/w/test.ty"]);
        assert_eq!(roots("/w/ctl/math.ty"), ["/w/main.ty", "/w/test.ty"]);
        assert_eq!(roots("/w/main.ty"), ["/w/main.ty"]);
        assert_eq!(roots("/w/app.ty"), ["/w/main.ty"]);
        assert_eq!(roots("/w/other.ty"), ["/w/other.ty"]);
        assert_eq!(roots("/w/x.ty"), ["/w/y.ty"]);
        assert_eq!(roots("/w/y.ty"), ["/w/x.ty"]);
    }
}

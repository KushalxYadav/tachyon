//! `tyc new`, `add`, `remove`, `update`, `fetch` and `tree`.

use std::path::{Path, PathBuf};

use super::manifest::{edit, is_commit, name_ok, url_ok, Manifest, Source, Version, Want, LOCK, MANIFEST};
use super::toml::quote;
use super::{find, git, load, Fetch, Git, Mode, Packages};
use crate::board;

/// The package of the current directory.
fn here() -> Result<PathBuf, String> {
    let none = format!("there is no `{}` here or in a directory above; `tyc new` makes one", MANIFEST);
    find(Path::new(".")).ok_or(none)
}

/// Its packages, or why they cannot be found.
fn all(dir: &Path, mode: Mode) -> Result<Packages, String> {
    let p = load(dir, mode);
    match &p.problem {
        Some(e) => Err(e.to_string()),
        None => Ok(p),
    }
}

/// The file that a command is for if none is given.
pub fn main_file(or_lib: bool) -> Result<PathBuf, String> {
    let dir = here()?;
    let names = if or_lib { &["main.ty", "lib.ty"][..] } else { &["main.ty"] };
    let found = names.iter().map(|n| dir.join(n)).find(|f| f.is_file());
    let file = found.ok_or(format!("there is no `{}` in {}", names.join("` or `"), dir.display()))?;
    let short = std::env::current_dir().ok().and_then(|h| file.strip_prefix(h).ok().map(Path::to_path_buf));
    Ok(short.unwrap_or(file))
}

const PROGRAM: &str = "fn main() {\n    let height = 12.0[m] as f32;\n    let time = 1.5[s] as f32;\n    println(\"climbing at {}\", height / time);\n}\n";
const LIBRARY: &str = "/// The mean of two values, in any unit.\n@realtime\npub fn mean<[U]>(a: f32[U], b: f32[U]) -> f32[U] {\n    return (a + b) / 2.0;\n}\n\n@test\nfn mean_of_two() {\n    assert(mean(1.0[m], 2.0[m]) == 1.5[m]);\n}\n";

pub fn new(at: &str, lib: bool, on: Option<&str>) -> Result<String, String> {
    let dir = Path::new(at);
    let full = super::normal(&std::path::absolute(dir).map_err(|e| e.to_string())?);
    let name = full.file_name().and_then(|n| n.to_str()).unwrap_or("").replace(['-', '.', ' '], "_");
    name_ok(&name)?;
    if let Some(b) = on {
        let b = board::find(b).ok_or_else(|| format!("there is no board `{}`; known are {}", b, board::names()))?;
        let files = board::template(b, &name);
        if let Some(f) = files.iter().find(|f| dir.join(f.0).exists()) {
            return Err(format!("`{}` is there already", dir.join(f.0).display()));
        }
        for (f, text) in files {
            let to = dir.join(f);
            let made = std::fs::create_dir_all(to.parent().unwrap()).and_then(|_| std::fs::write(&to, text));
            made.map_err(|e| format!("cannot write `{}`: {}", to.display(), e))?;
        }
        let next = "tyc run, which uses an emulator, or tyc flash";
        return Ok(format!(
            "made `{}` for {} ({}) in {}\nnext: cd {}, then {}",
            name,
            b.name,
            b.about,
            dir.display(),
            at,
            next
        ));
    }
    let (file, text) = if lib { ("lib.ty", LIBRARY) } else { ("main.ty", PROGRAM) };
    for f in [MANIFEST, file] {
        if dir.join(f).exists() {
            return Err(format!("`{}` is there already", dir.join(f).display()));
        }
    }
    let write = |f: &str, t: &str| {
        std::fs::write(dir.join(f), t).map_err(|e| format!("cannot write `{}`: {}", dir.join(f).display(), e))
    };
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot make `{}`: {}", dir.display(), e))?;
    write(MANIFEST, &format!("[package]\nname = \"{}\"\nversion = \"0.1.0\"\n\n[dependencies]\n", name))?;
    write(file, text)?;
    let next = if lib { "tyc test" } else { "tyc run" };
    Ok(format!("made package `{}` in {}\nnext: cd {} && {}", name, dir.display(), at, next))
}

/// Writes a changed manifest, and takes it back if its packages cannot be found.
fn change(dir: &Path, new: &str) -> Result<Packages, String> {
    let file = dir.join(MANIFEST);
    let old = std::fs::read(&file).map_err(|e| format!("cannot read `{}`: {}", file.display(), e))?;
    std::fs::write(&file, new).map_err(|e| format!("cannot write `{}`: {}", file.display(), e))?;
    all(dir, Mode::Online).map_err(|e| {
        let back = std::fs::write(&file, &old).is_ok();
        format!("{}\n{} {}", e, MANIFEST, if back { "is as it was before" } else { "could not be restored" })
    })
}

fn text_of(dir: &Path) -> Result<String, String> {
    std::fs::read_to_string(dir.join(MANIFEST)).map_err(|e| format!("cannot read `{}`: {}", MANIFEST, e))
}

fn git_line(url: &str, want: &Want) -> String {
    match want {
        Want::Version(v) => format!("{{ git = {}, version = \"{}\" }}", quote(url), v),
        Want::Rev(r) => format!("{{ git = {}, rev = \"{}\" }}", quote(url), r),
    }
}

pub fn add(what: &str, version: Option<&str>, rev: Option<&str>) -> Result<String, String> {
    let dir = here()?;
    let text = text_of(&dir)?;
    let local = Path::new(what);
    let (name, line, shown) = if local.join(MANIFEST).is_file() {
        if version.or(rev).is_some() {
            return Err("a directory is used as it is; `--version` and `--rev` are for git repositories".into());
        }
        let m = Manifest::read(local).map_err(|e| e.to_string())?;
        let to = super::normal(&std::path::absolute(local).map_err(|e| e.to_string())?);
        let path = relative(&dir, &to);
        (m.name, format!("{{ path = {} }}", quote(&path)), path)
    } else {
        if local.is_dir() {
            return Err(format!("`{}` has no `{}`", what, MANIFEST));
        }
        // `github.com/user/repo`, as in the address bar
        let host = what.split('/').next().unwrap();
        let bare = !what.contains(':') && !what.starts_with('.') && host.contains('.') && what.contains('/');
        let url = if bare { format!("https://{}", what) } else { what.to_string() };
        url_ok(&url)?;
        let mut git = Git { home: git::home()?, offline: false };
        let (want, commit) = match (version, rev) {
            (Some(_), Some(_)) => return Err("give `--version` or `--rev`, not both".into()),
            (None, Some(r)) => {
                let c = git::commit_of(&url, r)?;
                (Want::Rev(c.clone()), c)
            }
            (Some(v), None) => {
                let v = Version::parse(v).ok_or(format!("`{}` is not a version such as `1.2.0`", v))?;
                (Want::Version(v), git.commit(&url, v)?)
            }
            (None, None) => {
                let all = git::releases(&url)?;
                let none = format!("`{}` has no releases, which are tags such as `v1.0.0`; use `--rev main`", url);
                let (v, c) = all.into_iter().next_back().ok_or(none)?;
                (Want::Version(v), c)
            }
        };
        debug_assert!(is_commit(&commit));
        // the name is in its manifest; until then use that of the repository
        let guess = url.trim_end_matches('/').trim_end_matches(".git").rsplit(['/', ':']).next().unwrap();
        let guess = guess.replace(['-', '.'], "_");
        let guess = if name_ok(&guess).is_ok() { guess } else { "package".into() };
        let files = git.files(&guess, &url, &commit)?;
        if !files.join(MANIFEST).is_file() {
            return Err(format!("`{}` has no `{}`, so it is no Tachyon package", url, MANIFEST));
        }
        let name = Manifest::read(&files).map_err(|e| e.to_string())?.name;
        (name, git_line(&url, &want), want.to_string())
    };
    if Manifest::parse(&text).map_err(|(l, e)| format!("{}:{}: {}", MANIFEST, l, e))?.name == name {
        return Err(format!("`{}` is this package itself", name));
    }
    let p = change(&dir, &edit(&text, &name, Some(&line))?)?;
    let dep = p.list.iter().find(|p| p.name == name);
    let mut out = format!("added `{}` {}", name, shown);
    if dep.is_some_and(|d| d.dir.join("lib.ty").is_file()) {
        out += &format!("\nuse it with `import {};`", name);
    } else if let Some(m) = dep.and_then(|d| first_module(&d.dir)) {
        out += &format!("\nuse its modules with, for example, `import {}::{};`", name, m);
    }
    Ok(out)
}

fn first_module(dir: &Path) -> Option<String> {
    let files = std::fs::read_dir(dir).ok()?.flatten().map(|e| e.path());
    let names = files.filter(|p| p.extension().is_some_and(|x| x == "ty"));
    let mut names: Vec<String> = names.filter_map(|p| Some(p.file_stem()?.to_str()?.to_string())).collect();
    names.retain(|n| n != "main" && name_ok(n).is_ok());
    names.sort();
    names.into_iter().next()
}

/// `to` as seen from `from`; both are absolute.
fn relative(from: &Path, to: &Path) -> String {
    let same = from.components().zip(to.components()).take_while(|(a, b)| a == b).count();
    if same == 0 {
        return to.display().to_string(); // another drive
    }
    let mut out = PathBuf::new();
    from.components().skip(same).for_each(|_| out.push(".."));
    to.components().skip(same).for_each(|c| out.push(c));
    out.display().to_string().replace('\\', "/")
}

pub fn remove(name: &str) -> Result<String, String> {
    let dir = here()?;
    change(&dir, &edit(&text_of(&dir)?, name, None)?)?;
    Ok(format!("removed `{}`", name))
}

/// Raises the releases in the manifest to the latest compatible ones.
pub fn update(only: Option<&str>) -> Result<String, String> {
    let dir = here()?;
    let mut text = text_of(&dir)?;
    let m = Manifest::parse(&text).map_err(|(l, e)| format!("{}:{}: {}", MANIFEST, l, e))?;
    if let Some(n) = only.filter(|n| !m.deps.iter().any(|d| d.name == *n)) {
        return Err(format!("`{}` is not in `[dependencies]`", n));
    }
    let mut out = Vec::new();
    for d in m.deps.iter().filter(|d| only.is_none_or(|n| d.name == n)) {
        let Source::Git(url, Want::Version(v)) = &d.source else { continue };
        let all = git::releases(url)?;
        let new = all.keys().rev().find(|x| v.compatible(**x)).copied().unwrap_or(*v).max(*v);
        let mut line = match new > *v {
            true => {
                text = edit(&text, &d.name, Some(&git_line(url, &Want::Version(new))))?;
                format!("`{}` {} -> {}", d.name, v, new)
            }
            false => format!("`{}` {} is up to date", d.name, v),
        };
        if let Some(l) = all.keys().next_back().filter(|l| **l > new) {
            line += &format!(" ({} is out, but not compatible)", l);
        }
        out.push(line);
    }
    change(&dir, &text)?;
    if out.is_empty() {
        out.push("no dependency has a version to update".into());
    }
    Ok(out.join("\n"))
}

pub fn fetch(mode: Mode) -> Result<String, String> {
    let dir = here()?;
    let n = all(&dir, mode)?.list.len() - 1;
    let lock = if dir.join(LOCK).is_file() { format!("; the commits are in `{}`", LOCK) } else { String::new() };
    Ok(match n {
        0 => "no dependencies".into(),
        1 => format!("1 package is ready{}", lock),
        n => format!("{} packages are ready{}", n, lock),
    })
}

pub fn tree(mode: Mode) -> Result<String, String> {
    let dir = here()?;
    let p = all(&dir, mode)?;
    let mut out = Manifest::read(&dir).map_err(|e| e.to_string())?.name;
    let mut seen = vec![false; p.list.len()];
    fn walk(p: &Packages, i: usize, indent: &str, seen: &mut Vec<bool>, out: &mut String) {
        let deps: Vec<usize> = p.list[i].deps.values().copied().collect();
        for (n, &d) in deps.iter().enumerate() {
            let last = n + 1 == deps.len();
            let q = &p.list[d];
            let again = std::mem::replace(&mut seen[d], true) && !q.deps.is_empty();
            let (branch, more) = if last { ("└─ ", "   ") } else { ("├─ ", "│  ") };
            *out +=
                &format!("\n{}{}{} {}{}", indent, branch, q.name, q.origin, if again { " (see above)" } else { "" });
            if !again {
                walk(p, d, &format!("{}{}", indent, more), seen, out);
            }
        }
    }
    walk(&p, 0, "", &mut seen, &mut out);
    Ok(out)
}

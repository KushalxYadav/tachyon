//! `tachyon.toml`, which describes a package, and `tachyon.lock`, which says
//! which commits its dependencies are.

use std::fmt;
use std::path::{Path, PathBuf};

use super::toml::{self, get, quote, Item, Table, Value};
use crate::board::Config;
use crate::diag::Diags;
use crate::lexer::{self, Tok, Token};

pub const MANIFEST: &str = "tachyon.toml";
pub const LOCK: &str = "tachyon.lock";

/// What is wrong with a package, and where; line 0 is the whole file.
#[derive(Clone, Debug, PartialEq)]
pub struct Problem {
    pub file: PathBuf,
    pub line: usize,
    pub text: String,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self.line {
            0 => write!(f, "{}: {}", self.file.display(), self.text),
            n => write!(f, "{}:{}: {}", self.file.display(), n, self.text),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Version(pub u32, pub u32, pub u32);

impl Version {
    /// `1.2.3`, `1.2` or `1`.
    pub fn parse(s: &str) -> Option<Version> {
        let mut parts = [0; 3];
        for (n, p) in s.split('.').enumerate() {
            let plain = !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()) && (p == "0" || !p.starts_with('0'));
            *parts.get_mut(n)? = p.parse().ok().filter(|_| plain)?;
        }
        Some(Version(parts[0], parts[1], parts[2]))
    }

    /// `v1.2.3` or `1.2.3`, the names of releases in a repository.
    pub fn from_tag(tag: &str) -> Option<Version> {
        let s = tag.strip_prefix('v').unwrap_or(tag);
        Version::parse(s).filter(|_| s.split('.').count() == 3)
    }

    /// The first number that is not 0; later releases with the same one still do
    /// what this one does.
    pub fn first(self) -> Version {
        match self {
            Version(0, 0, _) => self,
            Version(0, b, _) => Version(0, b, 0),
            Version(a, ..) => Version(a, 0, 0),
        }
    }

    pub fn compatible(self, o: Version) -> bool {
        self.first() == o.first()
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}

/// Which state of a repository.
#[derive(Clone, Debug, PartialEq)]
pub enum Want {
    /// This release, or a later compatible one.
    Version(Version),
    /// Exactly this commit.
    Rev(String),
}

impl fmt::Display for Want {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Want::Version(v) => write!(f, "{}", v),
            Want::Rev(r) => write!(f, "{}", &r[..10]),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Source {
    /// As it is written, relative to the manifest.
    Path(String),
    Git(String, Want),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Dep {
    pub name: String,
    pub source: Source,
    pub line: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Manifest {
    pub name: String,
    pub version: Version,
    /// C files that implement its `extern "C"` functions.
    pub c: Vec<String>,
    pub deps: Vec<Dep>,
    /// The program is firmware for a board.
    pub board: Option<Config>,
}

/// A package is named in `import`, so its name is one of a module.
pub fn name_ok(name: &str) -> Result<(), String> {
    let toks = lexer::lex(name, &mut Diags::new());
    if !matches!(&toks[..], [Token { tok: Tok::Ident(n), .. }, _] if n == name) || name == "self" || name == "Self" {
        let hint = name.replace(['-', '.', ' '], "_");
        let hint = if hint != name { format!("; try `{}`", hint) } else { String::new() };
        return Err(format!("`{}` cannot be the name of a package: `import` needs a plain name{}", name, hint));
    }
    if name.contains("__") {
        return Err(format!("the name `{}` contains `__`, which is reserved for the compiler", name));
    }
    Ok(())
}

pub fn is_commit(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Only addresses that git reads over a network or from a disk. Others can make
/// it run commands.
pub fn url_ok(url: &str) -> Result<(), String> {
    let known = ["https://", "http://", "ssh://", "git://", "file://"].iter().any(|s| url.starts_with(s));
    // `git@host:path`
    let short = url.split_once(':').is_some_and(|(host, path)| {
        let word = |s: &str| {
            !s.is_empty() && !s.starts_with('-') && s.chars().all(|c| c.is_ascii_alphanumeric() || "._-".contains(c))
        };
        host.split_once('@').is_some_and(|(user, host)| word(user) && word(host)) && !path.starts_with([':', '-'])
    });
    let odd = url.chars().any(|c| c.is_whitespace() || c.is_control());
    match (known || short) && !odd && !url.contains("://-") {
        true => Ok(()),
        false => Err(format!("`{}` is not the address of a git repository, such as `https://..`", url)),
    }
}

/// A path that stays inside of its package.
fn inside(p: &str) -> bool {
    let normal = |c| matches!(c, std::path::Component::Normal(_) | std::path::Component::CurDir);
    !p.is_empty() && !p.contains('\\') && Path::new(p).components().all(normal)
}

type Res<T> = Result<T, toml::Error>;

fn string(i: &Item, what: &str) -> Res<String> {
    match &i.value {
        Value::Str(s) => Ok(s.clone()),
        _ => Err((i.line, format!("`{}` must be text in quotes", what))),
    }
}

fn table<'t>(i: &'t Item, what: &str) -> Res<&'t Table> {
    match &i.value {
        Value::Table(t) => Ok(t),
        _ => Err((i.line, format!("`{}` must be a table", what))),
    }
}

/// A misspelled key would be silently ignored otherwise.
fn only(t: &Table, keys: &[&str], place: &str) -> Res<()> {
    match t.iter().find(|(k, _)| !keys.contains(&k.as_str())) {
        Some((k, i)) => {
            let known = keys.iter().map(|k| format!("`{}`", k)).collect::<Vec<_>>().join(", ");
            Err((i.line, format!("unknown key `{}` {}; known are {}", k, place, known)))
        }
        None => Ok(()),
    }
}

fn version(i: &Item) -> Res<Version> {
    let s = string(i, "version")?;
    Version::parse(&s).ok_or((i.line, format!("`{}` is not a version such as `1.2.0`", s)))
}

fn dep(name: &str, item: &Item) -> Res<Dep> {
    let line = item.line;
    name_ok(name).map_err(|e| (line, e))?;
    let form = "write `{ git = \"https://..\", version = \"1.0.0\" }` or `{ path = \"..\" }`";
    let Value::Table(t) = &item.value else { return Err((line, format!("`{}`: {}", name, form))) };
    only(t, &["git", "version", "rev", "path"], &format!("in dependency `{}`", name))?;
    let source = match (get(t, "path"), get(t, "git"), get(t, "version"), get(t, "rev")) {
        (Some(p), None, None, None) => Source::Path(string(p, "path")?),
        (None, Some(g), v, r) => {
            let url = string(g, "git")?;
            url_ok(&url).map_err(|e| (g.line, e))?;
            let want = match (v, r) {
                (Some(v), None) => Want::Version(version(v)?),
                (None, Some(r)) => {
                    let rev = string(r, "rev")?;
                    if !is_commit(&rev) {
                        let text = format!("`{}` is not a commit in full, 40 digits and letters", rev);
                        return Err((r.line, format!("{}; `tyc add --rev` finds it", text)));
                    }
                    Want::Rev(rev)
                }
                _ => return Err((line, format!("`{}` needs either `version` or `rev`", name))),
            };
            Source::Git(url, want)
        }
        _ => return Err((line, format!("`{}`: {}", name, form))),
    };
    Ok(Dep { name: name.into(), source, line })
}

impl Manifest {
    pub fn parse(text: &str) -> Res<Manifest> {
        let t = toml::parse(text)?;
        only(&t, &["package", "dependencies", "board"], "")?;
        let p = get(&t, "package").ok_or((0, "there is no `[package]` with a `name`".to_string()))?;
        let pt = table(p, "package")?;
        only(pt, &["name", "version", "c"], "in `[package]`")?;
        let n = get(pt, "name").ok_or((p.line, "the package has no `name`".to_string()))?;
        let name = string(n, "name")?;
        name_ok(&name).map_err(|e| (n.line, e))?;
        let version = get(pt, "version").map(version).transpose()?.unwrap_or(Version(0, 0, 0));
        let mut c = Vec::new();
        if let Some(list) = get(pt, "c") {
            let Value::Arr(xs) = &list.value else {
                return Err((list.line, "`c` must be a list of files, such as `[\"hal.c\"]`".into()));
            };
            for x in xs {
                let f = string(x, "c")?;
                if !inside(&f) || !f.ends_with(".c") {
                    return Err((x.line, format!("`{}` is not a C file inside of the package", f)));
                }
                c.push(f);
            }
        }
        let mut deps = Vec::new();
        if let Some(d) = get(&t, "dependencies") {
            for (k, v) in table(d, "dependencies")? {
                if *k == name {
                    return Err((v.line, format!("package `{}` cannot depend on itself", name)));
                }
                deps.push(dep(k, v)?);
            }
        }
        let board = match get(&t, "board") {
            Some(b) => Some(Config::parse(table(b, "board")?).map_err(|(l, e)| (if l == 0 { b.line } else { l }, e))?),
            None => None,
        };
        Ok(Manifest { name, version, c, deps, board })
    }

    pub fn read(dir: &Path) -> Result<Manifest, Problem> {
        let file = dir.join(MANIFEST);
        let text = std::fs::read_to_string(&file).map_err(|e| Problem {
            file: file.clone(),
            line: 0,
            text: format!("cannot be read: {}", e),
        })?;
        Manifest::parse(&text).map_err(|(line, text)| Problem { file, line, text })
    }
}

/// The commit of one release or revision.
#[derive(Clone, Debug, PartialEq)]
pub struct Locked {
    pub name: String,
    pub git: String,
    pub want: Want,
    pub commit: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Lock(pub Vec<Locked>);

impl Lock {
    pub fn parse(text: &str) -> Res<Lock> {
        let t = toml::parse(text)?;
        only(&t, &["package"], "")?;
        let mut out = Vec::new();
        let Some(list) = get(&t, "package") else { return Ok(Lock(out)) };
        let Value::Arr(xs) = &list.value else { return Err((list.line, "expected `[[package]]`".into())) };
        for x in xs {
            let t = table(x, "package")?;
            only(t, &["name", "git", "version", "rev", "commit"], "")?;
            let field = |k: &str| {
                get(t, k).ok_or((x.line, format!("`{}` is missing", k))).and_then(|i| Ok((string(i, k)?, i.line)))
            };
            let (name, git, commit) = (field("name")?, field("git")?, field("commit")?);
            name_ok(&name.0).map_err(|e| (name.1, e))?;
            url_ok(&git.0).map_err(|e| (git.1, e))?;
            if !is_commit(&commit.0) {
                return Err((commit.1, format!("`{}` is not a commit", commit.0)));
            }
            let want = match get(t, "version") {
                Some(v) => Want::Version(version(v)?),
                None => Want::Rev(commit.0.clone()),
            };
            out.push(Locked { name: name.0, git: git.0, want, commit: commit.0 });
        }
        Ok(Lock(out))
    }

    pub fn read(dir: &Path) -> Result<Lock, Problem> {
        let file = dir.join(LOCK);
        match std::fs::read_to_string(&file) {
            Ok(text) => Lock::parse(&text).map_err(|(line, text)| Problem { file, line, text }),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Lock::default()),
            Err(e) => Err(Problem { file, line: 0, text: format!("cannot be read: {}", e) }),
        }
    }

    pub fn find(&self, name: &str, git: &str, want: &Want) -> Option<&str> {
        self.0.iter().find(|l| l.name == name && l.git == git && l.want == *want).map(|l| l.commit.as_str())
    }

    pub fn show(&self) -> String {
        let mut out = String::from("# Written by `tyc`: the commits of all dependencies. Keep it with the program.\n");
        for l in &self.0 {
            out += &format!("\n[[package]]\nname = {}\ngit = {}\n", quote(&l.name), quote(&l.git));
            if let Want::Version(v) = &l.want {
                out += &format!("version = \"{}\"\n", v);
            }
            out += &format!("commit = \"{}\"\n", l.commit);
        }
        out
    }
}

/// The text of a manifest with another dependency, or without one if `value` is
/// `None`. Everything else, comments included, stays.
pub fn edit(text: &str, name: &str, value: Option<&str>) -> Result<String, String> {
    let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let head = |l: &str| l.trim_start().starts_with('[');
    let title = |l: &str| l.split('#').next().unwrap().replace([' ', '\t', '"'], "");
    let own = |l: &str| {
        let key = l.split('=').next().unwrap().trim().trim_matches('"');
        l.contains('=') && key == name
    };
    let line = value.map(|v| format!("{} = {}", name, v));
    let start = lines.iter().position(|l| title(l) == "[dependencies]");
    let end = start.map(|s| lines[s + 1..].iter().position(|l| head(l)).map_or(lines.len(), |n| s + 1 + n));
    let at = start.zip(end).and_then(|(s, e)| lines[s + 1..e].iter().position(|l| own(l)).map(|n| s + 1 + n));
    match (at, line, start.zip(end)) {
        (Some(i), Some(l), _) => lines[i] = l,
        (Some(i), None, _) => drop(lines.remove(i)),
        (None, None, _) => return Err(format!("no line `{} = ..` below `[dependencies]` in {}", name, MANIFEST)),
        (None, Some(l), Some((s, e))) => {
            let last = lines[s..e].iter().rposition(|l| !l.trim().is_empty()).unwrap_or(0);
            lines.insert(s + last + 1, l);
        }
        (None, Some(l), None) => {
            if lines.last().is_some_and(|l| !l.trim().is_empty()) {
                lines.push(String::new());
            }
            lines.extend(["[dependencies]".to_string(), l]);
        }
    }
    let new = lines.join(nl) + nl;
    // the dependency can be written in ways that this does not change
    let m = Manifest::parse(&new).map_err(|(_, e)| format!("cannot change {}: {}", MANIFEST, e))?;
    match m.deps.iter().any(|d| d.name == name) == value.is_some() {
        true => Ok(new),
        false => Err(format!("cannot change `{}` in {}: please do it by hand", name, MANIFEST)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions() {
        let v = |s: &str| Version::parse(s).unwrap();
        assert_eq!(v("1.2"), Version(1, 2, 0));
        assert!(v("1.10.0") > v("1.9.9"));
        for bad in ["", "1.", "a", "1.2.3.4", "01.2", "1.2-x", "-1", "+1", "99999999999"] {
            assert_eq!(Version::parse(bad), None, "{}", bad);
        }
        assert_eq!(Version::from_tag("v1.2.3"), Some(v("1.2.3")));
        assert_eq!(Version::from_tag("1.2"), None);
        for (a, b, yes) in [
            ("1.0", "1.9", true),
            ("1.0", "2.0", false),
            ("0.1", "0.1.5", true),
            ("0.1", "0.2", false),
            ("0.0.1", "0.0.2", false),
            ("0.9", "1.0", false),
        ] {
            assert_eq!(v(a).compatible(v(b)), yes, "{} {}", a, b);
        }
    }

    #[test]
    fn manifests() {
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let m = Manifest::parse(&format!(
            "[package]\nname = \"drone\"\nversion = \"1.2\"\nc = [\"src/hal.c\"]\n[dependencies]\n\
             a = {{ git = \"https://h/a\", version = \"0.3\" }}\nb = {{ path = \"../b\" }}\n\
             c = {{ git = \"git@h.org:x/c.git\", rev = \"{}\" }}\n",
            rev
        ))
        .unwrap();
        assert_eq!((m.name.as_str(), m.version, m.c.len(), m.deps.len()), ("drone", Version(1, 2, 0), 1, 3));
        assert_eq!(m.deps[2].source, Source::Git("git@h.org:x/c.git".into(), Want::Rev(rev.into())));
        let bad = |t: &str, line: usize, what: &str| {
            let e = Manifest::parse(t).unwrap_err();
            assert!(e.0 == line && e.1.contains(what), "{}\n{:?}", t, e);
        };
        bad("", 0, "[package]");
        bad("[package]", 1, "no `name`");
        bad("[package]\nname = \"my-lib\"", 2, "try `my_lib`");
        bad("[package]\nname = \"a__b\"", 2, "reserved");
        bad("[package]\nname = \"match\"", 2, "plain name");
        bad("[package]\nname = \"a\"\nverison = \"1\"", 3, "unknown key `verison`");
        bad("[package]\nname = \"a\"\nc = [\"../x.c\"]", 3, "inside");
        bad("[package]\nname = \"a\"\nc = [\"/x.c\"]", 3, "inside");
        let dep = |d: &str| format!("[package]\nname = \"a\"\n[dependencies]\n{}", d);
        bad(&dep("b = \"1.0\""), 4, "write `{ git");
        bad(&dep("a = { path = \"x\" }"), 4, "itself");
        bad(&dep("b = { git = \"https://x\" }"), 4, "either `version` or `rev`");
        bad(&dep("b = { git = \"https://x\", version = \"1\", path = \"x\" }"), 4, "write `{ git");
        bad(&dep("b = { git = \"https://x\", rev = \"main\" }"), 4, "commit in full");
        bad(&dep("b = { git = \"https://x\", version = \"^1\" }"), 4, "not a version");
        for url in [
            "ext::sh -c x",
            "--upload-pack=x",
            "../x",
            "ssh://-oProxyCommand=x/y",
            "-a@b:c",
            "a@-b:c",
            "https://a b",
            "a@b::c",
        ] {
            assert!(url_ok(url).is_err(), "{}", url);
        }
    }

    #[test]
    fn any_text_has_an_answer() {
        let good = "[package]\nname = \"a\"\nversion = \"1.2\"\nc = [\"x.c\"]\n[dependencies]\n\
                    b = { git = \"https://h/b\", version = \"1.0\" }\n[[package]]\ncommit = 'ä'\n";
        let bits = ["", "[", "]", "{", "}", "\"", "'", "\n", "=", ".", ",", "\\u12", "#", "[[", "é", "1", " "];
        let mut seed = 5u64;
        let mut below = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 33) % n as u64) as usize
        };
        for _ in 0..20_000 {
            let mut t: Vec<char> = good.chars().collect();
            for _ in 0..1 + below(3) {
                let i = below(t.len());
                let end = (i + below(4)).min(t.len());
                t.splice(i..end, bits[below(bits.len())].chars());
            }
            let t: String = t.into_iter().collect();
            let lines = t.lines().count() + 1;
            for e in [Manifest::parse(&t).err(), Lock::parse(&t).err()].into_iter().flatten() {
                assert!(e.0 <= lines, "{:?}\n{}", e, t);
            }
            if let Ok(new) = edit(&t, "b", Some("{ path = \"b\" }")) {
                assert!(Manifest::parse(&new).is_ok(), "{}", new);
            }
        }
    }

    #[test]
    fn locks_come_back() {
        let c = "0123456789abcdef0123456789abcdef01234567".to_string();
        let one = |name: &str, want| Locked { name: name.into(), git: "https://h/x".into(), want, commit: c.clone() };
        let lock = Lock(vec![one("a", Want::Version(Version(1, 2, 3))), one("b", Want::Rev(c.clone()))]);
        assert_eq!(Lock::parse(&lock.show()), Ok(lock.clone()));
        assert_eq!(Lock::parse(&Lock::default().show()), Ok(Lock::default()));
        assert!(Lock::parse(&lock.show().replace(&c, "../../x")).is_err());
        assert_eq!(lock.find("a", "https://h/x", &Want::Version(Version(1, 2, 4))), None);
    }

    #[test]
    fn edits_keep_the_rest() {
        let t = "[package]\nname = \"a\" # me\n\n[dependencies]\n# filters\nf = { path = \"f\" }\n\n# end\n";
        let new = edit(t, "g", Some("{ path = \"g\" }")).unwrap();
        assert_eq!(new, t.replace("# end\n", "# end\ng = { path = \"g\" }\n"));
        assert_eq!(edit(&new, "g", None).unwrap(), t);
        assert_eq!(edit(t, "f", Some("{ path = \"h\" }")).unwrap(), t.replace("\"f\" }", "\"h\" }"));
        let bare = "[package]\nname = \"a\"";
        let new = edit(bare, "f", Some("{ path = \"f\" }")).unwrap();
        assert_eq!(new, "[package]\nname = \"a\"\n\n[dependencies]\nf = { path = \"f\" }\n");
        assert!(edit(t, "x", None).is_err());
        let sub = "[package]\nname = \"a\"\n[dependencies.f]\npath = \"f\"\n";
        assert!(edit(sub, "f", None).is_err() && edit(sub, "f", Some("{ path = \"g\" }")).is_err());
    }
}

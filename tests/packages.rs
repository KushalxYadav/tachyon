//! Packages: which releases are chosen, how they are fetched, and how a program
//! uses them.
//!
//! `PACKAGES_CASES=N` sets the number of random dependency graphs.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use tachyon::lsp::json::{obj, Json};
use tachyon::lsp::{position, to_uri, Server};
use tachyon::package::git::Fetch;
use tachyon::package::manifest::{Lock, Manifest, Version};
use tachyon::package::resolve;

struct Lcg(u64);
impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
}

/// A directory that is gone after the test.
struct Temp(PathBuf);
impl Temp {
    fn new() -> Temp {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("tachyon-packages-{}-{}", std::process::id(), n));
        std::fs::create_dir_all(&dir).unwrap();
        Temp(dir.canonicalize().unwrap())
    }
    fn at(&self, p: &str) -> PathBuf {
        self.0.join(p)
    }
    fn write(&self, p: &str, text: &str) {
        let f = self.at(p);
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, text).unwrap();
    }
    fn read(&self, p: &str) -> String {
        std::fs::read_to_string(self.at(p)).unwrap()
    }
    fn git(&self, repo: &str, args: &[&str]) -> String {
        let id = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "init.defaultBranch=main"];
        let out = Command::new("git").args(id).args(args).current_dir(self.at(repo)).output().unwrap();
        assert!(out.status.success(), "git {:?}: {}", args, String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }
    /// Commits everything in `repo`, as a release if there is a tag.
    fn release(&self, repo: &str, tag: &str) -> String {
        if !self.at(repo).join(".git").exists() {
            self.git(repo, &["init", "-q"]);
        }
        self.git(repo, &["add", "-A"]);
        self.git(repo, &["commit", "-q", "--allow-empty", "-m", "x"]);
        if !tag.is_empty() {
            self.git(repo, &["tag", "-f", tag]);
        }
        self.git(repo, &["rev-parse", "HEAD"])
    }
    fn url(&self, repo: &str) -> String {
        format!("file://{}", self.at(repo).display())
    }
    fn tyc(&self, dir: &str, args: &[&str]) -> Result<String, String> {
        let mut c = Command::new(env!("CARGO_BIN_EXE_tyc"));
        let out = c.args(args).current_dir(self.at(dir)).env("TACHYON_HOME", self.at("home")).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        if out.status.success() {
            Ok(text)
        } else {
            Err(text + &err)
        }
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn package(name: &str, deps: &str) -> String {
    format!("[package]\nname = \"{}\"\n\n[dependencies]\n{}", name, deps)
}

#[track_caller]
fn fails(r: Result<String, String>, what: &str) {
    match r {
        Err(e) if e.contains(what) => {}
        r => panic!("expected `{}`, got {:?}", what, r),
    }
}

// ==================================================================== choice of releases
type Graph = BTreeMap<(usize, Version), Vec<(usize, Version)>>;

/// Repositories that exist only as directories with manifests.
struct Shelf<'a> {
    dir: &'a Temp,
}
impl Fetch for Shelf<'_> {
    fn commit(&mut self, url: &str, v: Version) -> Result<String, String> {
        let p = url.rsplit('p').next().unwrap();
        Ok(format!("{:040x}", p.parse::<u32>().unwrap() * 1_000_000 + v.0 * 10_000 + v.1 * 100 + v.2))
    }
    fn files(&mut self, _: &str, _: &str, commit: &str) -> Result<PathBuf, String> {
        Ok(self.dir.at(commit))
    }
}

fn wants(deps: &[(usize, Version)]) -> String {
    deps.iter().map(|(p, v)| format!("p{} = {{ git = \"https://h/p{}\", version = \"{}\" }}\n", p, p, v)).collect()
}

/// Everybody gets what they ask for, nothing more is there, and it does not
/// depend on the order in which dependencies are written.
#[test]
fn the_lowest_releases_that_are_enough_for_all() {
    let cases: usize = std::env::var("PACKAGES_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(150);
    let mut r = Lcg(11);
    let (mut good, mut raised, mut clashes) = (0, 0, 0);
    for case in 0..cases {
        let dir = Temp::new();
        let n = 3 + r.below(4);
        let version = |r: &mut Lcg| Version(1 + u32::from(r.below(12) == 0), r.below(4) as u32, 0);
        let mut graph = Graph::new();
        let some = |r: &mut Lcg, not: usize| {
            let mut out: Vec<(usize, Version)> = Vec::new();
            for p in 0..n {
                if p != not && r.below(100) < 40 {
                    out.push((p, version(r)));
                }
            }
            out
        };
        for p in 0..n {
            for major in 1..=2 {
                for minor in 0..4 {
                    graph.insert((p, Version(major, minor, 0)), some(&mut r, p));
                }
            }
        }
        let top = some(&mut r, usize::MAX);
        let mut shelf = Shelf { dir: &dir };
        for ((p, v), deps) in &graph {
            let c = shelf.commit(&format!("https://h/p{}", p), *v).unwrap();
            dir.write(&format!("{}/tachyon.toml", c), &package(&format!("p{}", p), &wants(deps)));
        }
        let mut ask = |top: &[(usize, Version)], lock: &Lock| {
            let m = Manifest::parse(&package("app", &wants(top))).unwrap();
            resolve(&dir.at("app"), &m, lock, &mut shelf, &mut Vec::new())
        };
        let first = ask(&top, &Lock::default());
        // in another order, and with the result as the lock file
        let mut turned = top.clone();
        turned.reverse();
        let second = ask(&turned, &Lock::default());
        let Ok((list, lock)) = first else {
            let e = first.unwrap_err().text;
            assert!(e.contains("not compatible") && second.is_err(), "case {}: {}", case, e);
            clashes += 1;
            continue;
        };
        assert_eq!(second.unwrap().1, lock, "case {}: the order matters", case);
        assert_eq!(ask(&top, &lock).unwrap().1, lock);
        let chosen: BTreeMap<usize, Version> = list[1..]
            .iter()
            .map(|p| (p.name[1..].parse().unwrap(), Version::parse(p.origin.split(' ').next().unwrap()).unwrap()))
            .collect();
        assert_eq!(list.len(), chosen.len() + 1);
        // who is asked for by those that are there
        let mut asked: BTreeMap<usize, Vec<Version>> = BTreeMap::new();
        for (p, v) in top.iter().chain(chosen.iter().flat_map(|(p, v)| &graph[&(*p, *v)])) {
            asked.entry(*p).or_default().push(*v);
        }
        assert_eq!(asked.keys().collect::<Vec<_>>(), chosen.keys().collect::<Vec<_>>(), "case {}", case);
        for (p, vs) in &asked {
            let max = *vs.iter().max().unwrap();
            assert!(chosen[p] >= max && vs.iter().all(|v| v.compatible(chosen[p])), "case {}: p{}", case, p);
            raised += usize::from(vs.iter().any(|v| *v < chosen[p]));
        }
        good += 1;
    }
    println!("{} graphs, {} raised releases, {} clashes", good, raised, clashes);
    assert!(good > cases / 3 && raised > cases / 4 && clashes > 0);
}

// ==================================================================== with git
/// `filters` with two releases, and `control`, which needs the first.
fn libraries() -> Temp {
    let t = Temp::new();
    t.write("filters/tachyon.toml", &package("filters", ""));
    t.write("filters/lib.ty", "pub fn which() -> i32 { return 1; }\n");
    t.write(
        "filters/dsp/low.ty",
        "import lib;\npub struct Low { y: f32[m] }\npub fn number() -> i32 { return lib::which() * 10; }\n",
    );
    t.release("filters", "v1.0.0");
    t.write("filters/lib.ty", "pub fn which() -> i32 { return 2; }\n");
    t.release("filters", "v1.1.0");
    t.write("filters/lib.ty", "pub fn which() -> i32 { return 3; }\n");
    t.release("filters", "v2.0.0");
    let dep = format!("filters = {{ git = \"{}\", version = \"1.0\" }}\n", t.url("filters"));
    t.write("control/tachyon.toml", &package("control", &dep));
    t.write("control/pid.ty", "import filters;\nimport filters::dsp::low;\npub fn both() -> i32 { return filters::which() + low::number(); }\n");
    t.release("control", "v0.1.0");
    t
}

#[test]
fn a_program_uses_packages() {
    let t = libraries();
    let url = t.url("filters");
    t.tyc(".", &["new", "app"]).unwrap();
    assert!(t.tyc("app", &["run"]).unwrap().contains("8 m/s"));
    fails(t.tyc(".", &["new", "app"]), "there already");
    // the latest release, unless another one is asked for
    assert!(t.tyc("app", &["add", &url]).unwrap().contains("2.0.0"));
    t.tyc("app", &["add", &url, "--version", "1.0"]).unwrap();
    assert!(t.read("app/tachyon.toml").contains("version = \"1.0.0\""));
    t.tyc("app", &["add", &t.url("control")]).unwrap();
    t.write(
        "app/main.ty",
        "import filters;\nimport control::pid;\nfn main() { println(\"{} {}\", filters::which(), pid::both()); }\n",
    );
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "1 11\n");
    let tree = t.tyc("app", &["tree"]).unwrap();
    assert!(tree.starts_with("app\n├─ control 0.1.0") && tree.contains("│  └─ filters 1.0.0"), "{}", tree);
    // there is one `filters` for all
    let up = t.tyc("app", &["update"]).unwrap();
    assert!(up.contains("`filters` 1.0.0 -> 1.1.0 (2.0.0 is out, but not compatible)"), "{}", up);
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "2 22\n");
    let before = (t.read("app/tachyon.toml"), t.read("app/tachyon.lock"));
    fails(t.tyc("app", &["add", &url]), "not compatible");
    assert_eq!((t.read("app/tachyon.toml"), t.read("app/tachyon.lock")), before);
    // errors name the module by its package
    t.write("app/main.ty", "import filters::none;\nimport filters::dsp::low;\nfn main() { low::numbr(); }\n");
    fails(t.tyc("app", &["check"]), "looked for `none.ty` in package `filters`");
    t.tyc("app", &["remove", "control"]).unwrap();
    assert!(!t.read("app/tachyon.lock").contains("control"));
    // from a directory inside, and what git leaves out
    t.write("app/main.ty", "import filters;\nfn main() { println(\"{}\", filters::which()); }\n");
    t.write("app/sub/x.ty", "");
    assert_eq!(t.tyc("app/sub", &["run"]).unwrap(), "2\n");
    let kept = t.tyc("app/sub", &["emit-c"]).unwrap();
    assert!(kept.contains("ty_filters__which"));
}

#[test]
fn the_lock_file_keeps_the_commits() {
    let t = libraries();
    t.write(
        "app/tachyon.toml",
        &package("app", &format!("filters = {{ git = \"{}\", version = \"1.0\" }}\n", t.url("filters"))),
    );
    t.write("app/main.ty", "import filters;\nfn main() { println(\"{}\", filters::which()); }\n");
    fails(t.tyc("app", &["run", "--offline"]), "run `tyc fetch`");
    fails(t.tyc("app", &["run", "--locked"]), "does not fit the manifest");
    t.tyc("app", &["fetch"]).unwrap();
    let lock = t.read("app/tachyon.lock");
    // somebody moves the tag
    t.write("filters/lib.ty", "pub fn which() -> i32 { return 9; }\n");
    t.release("filters", "v1.0.0");
    std::fs::remove_dir_all(t.at("home")).unwrap();
    fails(t.tyc("app", &["run", "--offline"]), "not downloaded yet");
    assert_eq!(t.tyc("app", &["run", "--locked"]).unwrap(), "1\n");
    assert_eq!(t.tyc("app", &["run", "--offline"]).unwrap(), "1\n");
    assert_eq!(t.read("app/tachyon.lock"), lock);
    // without a network it still works
    std::fs::rename(t.at("filters"), t.at("away")).unwrap();
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "1\n");
    t.write("app/tachyon.lock", &lock.replace("commit = \"", "commit = \"../"));
    fails(t.tyc("app", &["run"]), "is not a commit");
}

#[test]
fn commits_and_directories() {
    let t = libraries();
    let c = t.release("filters", "");
    t.write("app/tachyon.toml", &package("app", ""));
    t.write("app/main.ty", "import filters;\nfn main() { println(\"{}\", filters::which()); }\n");
    fails(t.tyc("app", &["add", &t.url("filters"), "--rev", "none"]), "has no `none`");
    t.tyc("app", &["add", &t.url("filters"), "--rev", "main"]).unwrap();
    assert!(t.read("app/tachyon.toml").contains(&format!("rev = \"{}\"", c)));
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "3\n");
    // a commit that no branch has any more
    t.write("filters/lib.ty", "pub fn which() -> i32 { return 4; }\n");
    t.git("filters", &["commit", "-qam", "x", "--amend"]);
    std::fs::remove_dir_all(t.at("home")).unwrap();
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "3\n");
    // a directory is used as it is now, also for those who ask for a release
    t.tyc("app", &["add", "../filters"]).unwrap();
    assert!(t.read("app/tachyon.toml").contains("filters = { path = \"../filters\" }"));
    assert!(!t.at("app/tachyon.lock").exists());
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "4\n");
    t.tyc("app", &["add", &t.url("control")]).unwrap();
    t.write("app/main.ty", "import control::pid;\nfn main() { println(\"{}\", pid::both()); }\n");
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "44\n");
}

#[test]
fn what_cannot_be_a_dependency() {
    let t = libraries();
    let url = t.url("filters");
    t.write("app/tachyon.toml", &package("app", ""));
    t.write("app/main.ty", "fn main() {}\n");
    let old = t.read("app/tachyon.toml");
    t.write("plain/x.ty", "");
    t.release("plain", "v1.0.0");
    fails(t.tyc("app", &["add", &t.url("plain")]), "no Tachyon package");
    fails(t.tyc("app", &["add", "../plain"]), "has no `tachyon.toml`");
    fails(t.tyc("app", &["add", "ext::sh -c touch% x"]), "not the address");
    fails(t.tyc("app", &["add", "."]), "this package itself");
    fails(t.tyc("app", &["add", &url, "--version", "7"]), "the latest are 2.0.0, 1.1.0, 1.0.0");
    // modules and a package with one name
    t.write("app/filters/x.ty", "");
    fails(t.tyc("app", &["add", &url]), "rename one");
    std::fs::remove_dir_all(t.at("app/filters")).unwrap();
    assert_eq!(t.read("app/tachyon.toml"), old);
    let with = |deps: &str| {
        t.write("app/tachyon.toml", &package("app", deps));
        t.tyc("app", &["check"])
    };
    fails(with(&format!("other = {{ git = \"{}\", version = \"1.0\" }}\n", url)), "called `filters`, not `other`");
    fails(with("x = { path = \"nowhere\" }\n"), "is no package");
    fails(with("x = { path = 1 }\n"), "tachyon.toml:5: `path` must be text");
    // two packages want `filters` from different places
    t.write("a/tachyon.toml", &package("a", "filters = { path = \"../filters\" }\n"));
    fails(
        with(&format!(
            "a = {{ path = \"../a\" }}\ncontrol = {{ git = \"{}\", version = \"0.1\" }}\n",
            t.url("control")
        )),
        "needed in two ways",
    );
    // the program needs itself
    t.write("a/tachyon.toml", &package("a", "app = { path = \"../app\" }\n"));
    fails(with("a = { path = \"../a\" }\n"), "the program itself");
    // what is downloaded stays in its place
    t.write("bad/tachyon.toml", &package("bad", "a = { path = \"../../../../a\" }\n"));
    t.release("bad", "v1.0.0");
    fails(with(&format!("bad = {{ git = \"{}\", version = \"1.0\" }}\n", t.url("bad"))), "outside of the repository");
    #[cfg(unix)]
    {
        t.write("secret.ty", "pub fn s() {}\n");
        std::fs::remove_file(t.at("bad/tachyon.toml")).unwrap();
        t.write("bad/tachyon.toml", &package("bad", ""));
        std::os::unix::fs::symlink(t.at("secret.ty"), t.at("bad/link.ty")).unwrap();
        t.release("bad", "v1.0.1");
        t.write("app/main.ty", "import bad::link;\nfn main() { link::s(); }\n");
        fails(with(&format!("bad = {{ git = \"{}\", version = \"1.0.1\" }}\n", t.url("bad"))), "E0101");
    }
}

/// A driver brings its C code along.
#[test]
fn packages_with_c_code() {
    let t = Temp::new();
    t.write("hal/tachyon.toml", "[package]\nname = \"hal\"\nc = [\"src/hal.c\"]\n");
    t.write("hal/lib.ty", "extern \"C\" fn hal_read() -> i32;\npub fn read() -> i32 { return hal_read(); }\n");
    t.write("hal/src/hal.c", "#include <stdint.h>\nint32_t hal_read(void);\nint32_t hal_read(void) { return 42; }\n");
    t.write("app/tachyon.toml", &package("app", "hal = { path = \"../hal\" }\n"));
    t.write("app/main.ty", "import hal;\nfn main() { println(\"{}\", hal::read()); }\n");
    assert_eq!(t.tyc("app", &["run"]).unwrap(), "42\n");
    assert_eq!(t.tyc("app", &["run", "--link", "../hal/src/hal.c"]).unwrap(), "42\n");
}

/// The files of a package are relative to its manifest, from any main file.
#[test]
fn examples_of_a_library() {
    let t = Temp::new();
    t.write("lib1/tachyon.toml", &package("lib1", ""));
    t.write("lib1/dsp/low.ty", "import dsp::math;\npub fn f() -> i32 { return math::g(); }\n");
    t.write("lib1/dsp/math.ty", "pub fn g() -> i32 { return 5; }\n");
    t.write("lib1/examples/demo.ty", "import dsp::low;\nfn main() { println(\"{}\", low::f()); }\n");
    assert_eq!(t.tyc("lib1", &["run", "examples/demo.ty"]).unwrap(), "5\n");
    t.tyc("lib1/dsp", &["check", "low.ty"]).unwrap();
    fails(t.tyc("lib1", &["run"]), "no `main.ty`");
    fails(t.tyc(".", &["check"]), "there is no `tachyon.toml`");
}

// ==================================================================== in an editor
#[test]
fn an_editor_knows_the_packages() {
    let t = Temp::new();
    t.write("low/tachyon.toml", &package("low", ""));
    t.write("low/pass.ty", "/// Half of it.\npub fn half(x: i32) -> i32 { return x / 2; }\n");
    t.write("app/tachyon.toml", &package("app", "low = { path = \"../low\" }\n"));
    let text = "import low::pass;\nfn main() { println(\"{}\", pass::half(4)); }\n";
    let main = to_uri(&t.at("app/main.ty"));
    let mut s = Server::default();
    let mut send = |id: Option<usize>, method: &str, params: Json| {
        let mut m = vec![("method", method.into()), ("params", params)];
        m.extend(id.map(|i| ("id", i.into())));
        let m = Json::Obj(m.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
        let a = s.handle(&m);
        let problems: BTreeMap<String, String> = s
            .publish()
            .iter()
            .map(|p| (p.at("params.uri").str().unwrap().into(), p.at("params.diagnostics").to_string()))
            .collect();
        (a.first().map(|a| a.get("result").clone()).unwrap_or(Json::Null), problems)
    };
    let folder = obj([("uri", to_uri(&t.at("app")).into())]);
    send(Some(1), "initialize", obj([("workspaceFolders", vec![folder].into())]));
    let doc = |uri: &str, text: &str| obj([("textDocument", obj([("uri", uri.into()), ("text", text.into())]))]);
    let (_, p) = send(None, "textDocument/didOpen", doc(&main, text));
    assert_eq!(p[&main], "[]");
    let place = |uri: &str, text: &str, what: &str| {
        let (l, c) = position(text, text.find(what).unwrap());
        let at = obj([("line", l.into()), ("character", c.into())]);
        obj([("textDocument", obj([("uri", uri.into())])), ("position", at)])
    };
    let (v, _) = send(Some(2), "textDocument/definition", place(&main, text, "half"));
    let there = to_uri(&t.at("low/pass.ty"));
    assert_eq!(v.get("uri").str(), Some(there.as_str()));
    // the file of the package, opened from here
    let lib = t.read("low/pass.ty");
    let (_, p) = send(None, "textDocument/didOpen", doc(&there, &lib));
    assert_eq!(p[&there], "[]");
    let (v, _) = send(Some(3), "textDocument/hover", place(&there, &lib, "half"));
    assert!(v.to_string().contains("Half of it."));
    // suggestions after `import`
    let change = |uri: &str, text: &str| {
        obj([
            ("textDocument", obj([("uri", uri.into())])),
            ("contentChanges", vec![obj([("text", text.into())])].into()),
        ])
    };
    for (typed, want) in [("import ;", "low"), ("import low::;", "pass")] {
        send(None, "textDocument/didChange", change(&main, typed));
        let (v, _) = send(Some(4), "textDocument/completion", place(&main, typed, ";"));
        let labels: Vec<&str> = v.items().iter().map(|i| i.get("label").str().unwrap()).collect();
        assert_eq!(labels, [want]);
    }
    // a mistake in the manifest is shown there, and goes away again
    let toml = to_uri(&t.at("app/tachyon.toml"));
    let good = t.read("app/tachyon.toml");
    t.write("app/tachyon.toml", &good.replace("../low", "../none"));
    let watched = || obj([("changes", vec![].into())]);
    let (_, p) = send(None, "textDocument/didChange", change(&main, text));
    assert!(p[&toml].contains("is no package") && p[&toml].contains("\"line\":4"), "{:?}", p);
    assert!(p[&main].contains("the packages of this program are not known"), "{:?}", p);
    t.write("app/tachyon.toml", &good);
    let (_, p) = send(None, "workspace/didChangeWatchedFiles", watched());
    assert_eq!((p[&toml].as_str(), p[&main].as_str()), ("[]", "[]"));
}

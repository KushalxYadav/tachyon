//! Packages in git repositories. The `git` command does the work, so that it
//! uses the keys and proxies that its owner has set up.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use super::manifest::{is_commit, Version, Want};

/// Where a package comes from. Tests have one without a network.
pub trait Fetch {
    /// The commit of a release.
    fn commit(&mut self, url: &str, version: Version) -> Result<String, String>;
    /// A directory with the files of a commit.
    fn files(&mut self, name: &str, url: &str, commit: &str) -> Result<PathBuf, String>;
}

pub struct Git {
    /// Everything is kept here, shared by all projects of a user.
    pub home: PathBuf,
    /// Use only what is there already.
    pub offline: bool,
}

pub fn home() -> Result<PathBuf, String> {
    if let Some(h) = std::env::var_os("TACHYON_HOME").filter(|h| !h.is_empty()) {
        return std::path::absolute(h).map_err(|e| e.to_string());
    }
    let user = std::env::var_os("HOME").or(std::env::var_os("USERPROFILE")).filter(|h| !h.is_empty());
    user.map(|h| Path::new(&h).join(".tachyon")).ok_or("cannot find your home directory; set `TACHYON_HOME`".into())
}

fn git(dir: Option<&Path>, args: &[&str]) -> Result<String, String> {
    let mut c = Command::new("git");
    if let Some(d) = dir {
        c.current_dir(d);
    }
    // a package is only text to read: nothing in it may run or point elsewhere
    for o in ["core.symlinks=false", "core.autocrlf=false", "advice.detachedHead=false", "protocol.ext.allow=never"] {
        c.args(["-c", o]);
    }
    // the repository of a hook that runs `tyc` is not ours
    for v in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_PREFIX"] {
        c.env_remove(v);
    }
    c.env("GIT_TERMINAL_PROMPT", "0").env("LC_ALL", "C").stdin(Stdio::null()).args(args);
    let out = c.output().map_err(|e| format!("cannot run `git`: {}", e))?;
    if out.status.success() {
        return Ok(String::from_utf8_lossy(&out.stdout).into_owned());
    }
    let err = String::from_utf8_lossy(&out.stderr).trim().to_string();
    Err(if err.is_empty() { format!("`git {}` failed", args[0]) } else { err })
}

/// All releases in a repository, with their commits.
pub fn releases(url: &str) -> Result<BTreeMap<Version, String>, String> {
    let list = git(None, &["ls-remote", "--tags", "--", url]).map_err(|e| format!("cannot read `{}`: {}", url, e))?;
    let mut out = BTreeMap::new();
    for l in list.lines() {
        let Some((commit, tag)) = l.split_once("\trefs/tags/") else { continue };
        // a signed tag is followed by the commit that it is for
        let v = Version::from_tag(tag.strip_suffix("^{}").unwrap_or(tag));
        if let Some(v) = v.filter(|_| is_commit(commit)) {
            out.insert(v, commit.to_string());
        }
    }
    Ok(out)
}

/// The commit that a branch, tag or commit is now.
pub fn commit_of(url: &str, rev: &str) -> Result<String, String> {
    if is_commit(rev) {
        return Ok(rev.to_string());
    }
    let list = git(None, &["ls-remote", "--", url]).map_err(|e| format!("cannot read `{}`: {}", url, e))?;
    let names = [format!("refs/tags/{}^{{}}", rev), format!("refs/tags/{}", rev), format!("refs/heads/{}", rev)];
    let find = |n: &String| list.lines().find_map(|l| l.split_once('\t').filter(|(_, r)| r == n).map(|x| x.0));
    let found = names.iter().find_map(find).filter(|c| is_commit(c));
    let hint = "; give a branch, a tag or a commit in full";
    found.map(str::to_string).ok_or(format!("`{}` has no `{}`{}", url, rev, hint))
}

impl Git {
    fn download(&self, url: &str, commit: &str, tmp: &Path) -> Result<(), String> {
        git(None, &["init", "--quiet", "--template=", "--", &tmp.display().to_string()])?;
        let one = git(Some(tmp), &["fetch", "--quiet", "--depth=1", "--no-tags", "--", url, commit]);
        if one.is_err() {
            // some servers only give away branches and tags
            git(Some(tmp), &["fetch", "--quiet", "--tags", "--", url, "+refs/heads/*:refs/remotes/o/*"])?;
        }
        git(Some(tmp), &["checkout", "--quiet", "--detach", commit])?;
        std::fs::remove_dir_all(tmp.join(".git")).map_err(|e| e.to_string())
    }
}

impl Fetch for Git {
    fn commit(&mut self, url: &str, version: Version) -> Result<String, String> {
        if self.offline {
            return Err(format!("version {} is not in `tachyon.lock`; run `tyc fetch`", version));
        }
        let all = releases(url)?;
        if let Some(c) = all.get(&version) {
            return Ok(c.clone());
        }
        let known: Vec<String> = all.keys().rev().take(5).map(Version::to_string).collect();
        Err(match known.is_empty() {
            true => format!("`{}` has no releases, which are tags such as `v{}`; use `rev`", url, version),
            false => format!("`{}` has no release {}; the latest are {}", url, version, known.join(", ")),
        })
    }

    fn files(&mut self, name: &str, url: &str, commit: &str) -> Result<PathBuf, String> {
        static COUNT: AtomicUsize = AtomicUsize::new(0);
        let dir = self.home.join("packages").join(name).join(commit);
        if dir.is_dir() {
            return Ok(dir);
        }
        if self.offline {
            return Err("it is not downloaded yet; run `tyc fetch`".into());
        }
        eprintln!("fetching {} from {}", name, url);
        let n = COUNT.fetch_add(1, Ordering::Relaxed);
        let tmp = self.home.join("tmp").join(format!("{}-{}", std::process::id(), n));
        let _ = std::fs::remove_dir_all(&tmp);
        let made = std::fs::create_dir_all(&tmp).and_then(|_| std::fs::create_dir_all(dir.parent().unwrap()));
        let done = made.map_err(|e| format!("cannot write to `{}`: {}", self.home.display(), e)).and_then(|_| {
            self.download(url, commit, &tmp).map_err(|e| format!("cannot fetch {} of `{}`: {}", commit, url, e))?;
            // complete or not there at all, also if two of us do this
            match std::fs::rename(&tmp, &dir) {
                Err(e) if !dir.is_dir() => Err(format!("cannot write `{}`: {}", dir.display(), e)),
                _ => Ok(()),
            }
        });
        let _ = std::fs::remove_dir_all(&tmp);
        done.map(|_| dir)
    }
}

impl Want {
    pub fn commit(&self, url: &str, fetch: &mut dyn Fetch) -> Result<String, String> {
        match self {
            Want::Version(v) => fetch.commit(url, *v),
            Want::Rev(r) => Ok(r.clone()),
        }
    }
}

//! `tyc test`: which files have tests, running them, and what they report.
//!
//! Each test runs in a process of its own, so shared state starts afresh and a
//! crash in C code ends only that test. Reports of failed assertions are mixed
//! with what the test prints, and are told apart by control characters.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::diag::{Diags, SourceMap, Span};
use crate::hir::Program;
use crate::lexer::{self, Tok};
use crate::package::manifest::MANIFEST;

/// Begins the report of a failed `assert`: its place, then lines of details.
pub const FAILED: char = '\u{1}';
pub const DETAIL: char = '\u{2}';
/// How a number is written, with all its digits; `exact` makes it readable.
pub const EXACT_F32: &str = "\u{3}%.9g\u{3}";
pub const EXACT_F64: &str = "\u{4}%.17g\u{4}";
/// More are only counted: a loop can fail very often.
pub const MAX_REPORTS: usize = 10;
/// Exit codes of a test that came to its end.
pub const GOOD: i32 = 87;
pub const BAD: i32 = 86;
/// A test that prints without end must not fill the memory.
const MAX_OUTPUT: usize = 1 << 20;

/// Whether a file contains `@test`, also if it cannot be parsed.
fn has_tests(text: &str) -> bool {
    let toks = lexer::lex(text, &mut Diags::new());
    toks.windows(2).any(|w| w[0].tok == Tok::At && w[1].tok == Tok::Ident("test".into()))
}

/// The files of the package in `dir` that have tests, relative to it.
pub fn files_in(dir: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, rel: &Path, depth: usize, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(dir.join(rel)).into_iter().flatten().flatten() {
            let (name, kind) = (e.file_name(), e.file_type());
            let rel = rel.join(&name);
            let hidden = name.to_string_lossy().starts_with('.') || name == "target" || name == "node_modules";
            match kind {
                // a package inside of this one has its own tests
                Ok(k) if k.is_dir() && !hidden && depth < 16 && !dir.join(&rel).join(MANIFEST).exists() => {
                    walk(dir, &rel, depth + 1, out)
                }
                Ok(k) if k.is_file() && rel.extension().is_some_and(|x| x == "ty") => {
                    if std::fs::read_to_string(dir.join(&rel)).is_ok_and(|t| has_tests(&t)) {
                        out.push(rel);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, Path::new(""), 0, &mut out);
    out.sort();
    out
}

/// The tests in these files: the functions `@test fn name()`. With `only`,
/// those with this name, or if there are none, those that contain it.
pub fn cases(p: &Program, map: &SourceMap, files: &[PathBuf], only: Option<&str>) -> Vec<usize> {
    let all: Vec<usize> = (0..p.fns.len())
        .filter(|&i| {
            let f = &p.fns[i];
            let own = || files.iter().any(|x| Path::new(&map.file_of(f.name_span.lo).name) == x);
            f.is_test_case() && own()
        })
        .collect();
    let Some(only) = only else { return all };
    let exact = |i: &usize| {
        let rest = p.fns[*i].name.strip_suffix(only);
        rest.is_some_and(|r| r.is_empty() || r.ends_with("::"))
    };
    match all.iter().any(exact) {
        true => all.into_iter().filter(exact).collect(),
        false => all.into_iter().filter(|i| p.fns[*i].name.contains(only)).collect(),
    }
}

/// The shortest form of each number that no other number has.
fn exact(line: &str) -> String {
    let short = |s: String| s.strip_suffix(".0").map(str::to_string).unwrap_or(s);
    let single = |s: &str| s.parse::<f32>().map(|x| short(format!("{:?}", x))).unwrap_or(s.into());
    let double = |s: &str| s.parse::<f64>().map(|x| short(format!("{:?}", x))).unwrap_or(s.into());
    let every_second = |line: &str, mark: char, f: &dyn Fn(&str) -> String| -> String {
        line.split(mark).enumerate().map(|(i, s)| if i % 2 == 1 { f(s) } else { s.to_string() }).collect()
    };
    every_second(&every_second(line, '\u{3}', &single), '\u{4}', &double)
}

#[derive(Debug, PartialEq)]
pub struct Failure {
    pub at: Span,
    /// In a helper: where the test called it.
    pub from: Option<Span>,
    pub details: Vec<String>,
}

#[derive(Debug, Default, PartialEq)]
pub struct Outcome {
    /// Those that were reported.
    pub failures: Vec<Failure>,
    /// Failures that were only counted.
    pub more: u64,
    /// Why the test did not come to its end.
    pub ended: Option<String>,
    /// What the test printed.
    pub output: String,
}

impl Outcome {
    pub fn ok(&self) -> bool {
        self.failures.is_empty() && self.more == 0 && self.ended.is_none()
    }

    /// Splits what a test wrote into reports and its own output.
    pub fn parse(text: &str) -> Outcome {
        let mut o = Outcome::default();
        let mut parts = text.split(FAILED);
        o.output += parts.next().unwrap_or("");
        for part in parts {
            let mut lines = part.split_inclusive('\n');
            let head = lines.next().unwrap_or("").trim_end();
            if let Some(n) = head.strip_prefix('+') {
                o.more = n.parse().unwrap_or(1);
            } else {
                let mut n = head.split(' ').map(|x| x.parse().unwrap_or(0));
                let mut span = || Some(Span { lo: n.next()?, hi: n.next()? }).filter(|s| s.lo < s.hi);
                let (at, from) = (span().unwrap_or_default(), span());
                o.failures.push(Failure { at, from, details: Vec::new() });
            }
            for l in lines {
                match (l.strip_prefix(DETAIL), o.failures.last_mut()) {
                    (Some(d), Some(f)) => f.details.push(exact(d.trim_end())),
                    _ => o.output += l,
                }
            }
        }
        o
    }

    /// The reasons, below the name of the test.
    pub fn show(&self, map: &SourceMap) -> String {
        let mut out = String::new();
        let place = |sp: Span| {
            let file = map.file_of(sp.lo);
            let (line, col) = file.line_col(sp.lo);
            let text = file.text.get((sp.lo - file.base) as usize..(sp.hi - file.base) as usize).unwrap_or("");
            let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
            format!("{}:{}:{}: {}\n", file.name, line, col, text)
        };
        for f in &self.failures {
            match f.from {
                Some(from) => out += &format!("  {}      in {}", place(from), place(f.at)),
                None => out += &format!("  {}", place(f.at)),
            }
            for d in &f.details {
                out += &format!("      {}\n", d);
            }
        }
        if self.more > 0 {
            out += &format!("  and {} more\n", self.more);
        }
        if let Some(e) = &self.ended {
            out += &format!("  {}\n", e);
        }
        out + &self.printed()
    }

    pub fn printed(&self) -> String {
        if self.output.trim().is_empty() {
            return String::new();
        }
        let mut lines: Vec<String> = self.output.trim_end().lines().map(|l| format!("      {}\n", l)).collect();
        if lines.len() > 40 {
            let gone = lines.len() - 30;
            lines.splice(10..lines.len() - 20, [format!("      .. {} more lines ..\n", gone)]);
        }
        let lines = lines.concat();
        format!("  printed:\n{}", lines)
    }
}

/// Runs test `number` of the program `exe`.
pub fn run(exe: &Path, number: usize, limit: Duration) -> Outcome {
    let start = Command::new(exe)
        .arg(number.to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match start {
        Ok(c) => c,
        Err(e) => return Outcome { ended: Some(format!("cannot run it: {}", e)), ..Outcome::default() },
    };
    fn reader(mut from: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let (mut out, mut buf) = (Vec::new(), [0; 8192]);
            while let Ok(n) = from.read(&mut buf) {
                if n == 0 {
                    break;
                }
                let left = MAX_OUTPUT - out.len();
                out.extend_from_slice(&buf[..n.min(left)]);
            }
            out
        })
    }
    let (out, err) = (reader(child.stdout.take().unwrap()), reader(child.stderr.take().unwrap()));
    let begin = Instant::now();
    let mut wait = Duration::from_micros(200);
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) if begin.elapsed() < limit => {
                std::thread::sleep(wait);
                wait = (wait * 2).min(Duration::from_millis(20));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
        }
    };
    let text =
        |h: std::thread::JoinHandle<Vec<u8>>| String::from_utf8_lossy(&h.join().unwrap_or_default()).into_owned();
    let mut o = Outcome::parse(&text(out));
    o.output += &text(err);
    o.ended = match status.map(|s| (s.code(), s)) {
        Some((Some(GOOD), _)) => None,
        Some((Some(BAD), _)) if o.failures.is_empty() => Some("an assertion failed".into()), // lost in its output
        Some((Some(BAD), _)) => None,
        Some((_, s)) => Some(format!("it stopped before its end ({})", s)),
        None => Some(format!("it was still running after {} s", limit.as_secs())),
    };
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reports_among_output() {
        let o = Outcome::parse("a\nb\u{1}3 9\n\u{2}left:  1\n\u{2}right: 2\nc\n\u{1}4 5\nd\n\u{1}+7\n");
        assert_eq!(o.output, "a\nbc\nd\n");
        assert_eq!(
            o.failures[0],
            Failure { at: Span { lo: 3, hi: 9 }, from: None, details: vec!["left:  1".into(), "right: 2".into()] }
        );
        assert_eq!((o.failures.len(), o.more, o.ok()), (2, 7, false));
        let o = Outcome::parse("\u{1}3 9 12 15\n");
        assert_eq!(o.failures[0].from, Some(Span { lo: 12, hi: 15 }));
        let line = "left:  \u{3}0.600000024\u{3} m, \u{4}0.59999999999999998\u{4}, \u{3}2\u{3}, \u{3}nan\u{3}, \u{3}1.00000002e+30\u{3}";
        assert_eq!(exact(line), "left:  0.6 m, 0.6, 2, NaN, 1e30");
        assert!(Outcome::parse("only text\n").ok());
        for odd in ["\u{1}", "\u{1}x", "\u{2}\n", "\u{1}+\n\u{2}x"] {
            Outcome::parse(odd);
        }
    }

    #[test]
    fn files_with_tests() {
        assert!(has_tests("fn f( { @test fn g() {}"));
        assert!(!has_tests("// @test\nfn test() { println(\"@test\"); }"));
    }
}

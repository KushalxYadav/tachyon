//! Deterministic mutation fuzzing: every source in the repository is
//! truncated and corrupted in many ways; the whole pipeline (lexer, parser,
//! checker, verifiers and C generator) must never panic.

use std::path::Path;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

fn sources() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut out = Vec::new();
    for dir in ["tests/ui", "tests/run", "examples"] {
        for e in std::fs::read_dir(root.join(dir)).unwrap() {
            let p = e.unwrap().path();
            if p.extension().and_then(|x| x.to_str()) == Some("ty") {
                out.push((p.display().to_string(), std::fs::read_to_string(&p).unwrap()));
            }
        }
    }
    out.sort();
    out
}

fn run(name: &str, src: &str) {
    let r = std::panic::catch_unwind(|| {
        let a = analyze("fuzz.ty", src, &Options::default());
        if let Some(p) = &a.program {
            let _ = generate(p, &CodegenOptions::default());
        }
        let _ = a.file.render_all(&a.diags);
    });
    if r.is_err() {
        panic!("pipeline panicked on mutation of {}:\n-----\n{}\n-----", name, src);
    }
}

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 33
    }
}

const SNIPPETS: &[&str] = &[
    "(",
    ")",
    "{",
    "}",
    "[",
    "]",
    ";",
    "->",
    "=>",
    "mut ",
    "[m]",
    "[m/s^2]",
    "::",
    "?",
    "as f32",
    "0",
    "1.5",
    "let ",
    "match ",
    "fsm ",
    " where m in _ -> A ",
    "@realtime",
    "loop ",
    "-",
    "*",
    "<",
    ">",
    "\"",
    "/*",
    "x",
    "Some(",
    "None",
    "..",
];

fn char_boundary(s: &str, mut i: usize) -> usize {
    while i < s.len() && !s.is_char_boundary(i) {
        i += 1;
    }
    i.min(s.len())
}

#[test]
fn truncations_never_panic() {
    for (name, src) in sources() {
        let step = (src.len() / 60).max(1);
        let mut i = 0;
        while i < src.len() {
            let j = char_boundary(&src, i);
            run(&name, &src[..j]);
            i += step;
        }
    }
}

#[test]
fn random_edits_never_panic() {
    let mut rng = Lcg(0x7ac4_9011);
    for (name, src) in sources() {
        let iters: usize = std::env::var("FUZZ_ITERS").ok().and_then(|v| v.parse().ok()).unwrap_or(40);
        for _ in 0..iters {
            let mut s = src.clone();
            for _ in 0..(1 + rng.next() % 3) {
                if s.is_empty() {
                    break;
                }
                let pos = char_boundary(&s, (rng.next() as usize) % s.len());
                match rng.next() % 3 {
                    0 => {
                        let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 8);
                        s.replace_range(pos..end, "");
                    }
                    1 => {
                        let snip = SNIPPETS[(rng.next() as usize) % SNIPPETS.len()];
                        s.insert_str(pos, snip);
                    }
                    _ => {
                        let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 4);
                        let snip = SNIPPETS[(rng.next() as usize) % SNIPPETS.len()];
                        s.replace_range(pos..end, snip);
                    }
                }
            }
            run(&name, &s);
        }
    }
}

/// Heavy: every mutant that passes verification must yield C that compiles
/// under the strict flags. Run with `cargo test --release -- --ignored`.
#[test]
#[ignore]
fn verified_mutants_compile() {
    let mut rng = Lcg(0x51ed_2701);
    let iters: usize = std::env::var("FUZZ_ITERS").ok().and_then(|v| v.parse().ok()).unwrap_or(200);
    let dir = std::env::temp_dir().join(format!("tachyon-mutants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut compiled = 0;
    for (name, src) in sources() {
        for _ in 0..iters {
            let mut s = src.clone();
            let pos = char_boundary(&s, (rng.next() as usize) % s.len().max(1));
            let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 6);
            let snip = SNIPPETS[(rng.next() as usize) % SNIPPETS.len()];
            if rng.next().is_multiple_of(2) {
                s.replace_range(pos..end, "");
            } else {
                s.replace_range(pos..end, snip);
            }
            let a = analyze("m.ty", &s, &Options::default());
            let Some(p) = &a.program else { continue };
            let c = generate(p, &CodegenOptions::default());
            let path = dir.join("m.c");
            std::fs::write(&path, &c).unwrap();
            let out = std::process::Command::new("cc")
                .args([
                    "-std=c11",
                    "-pedantic",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wno-type-limits",
                    "-Wno-tautological-compare",
                    "-fsyntax-only",
                ])
                .arg(&path)
                .output()
                .unwrap();
            compiled += 1;
            assert!(
                out.status.success(),
                "verified mutant of {} produced bad C:\n{}\n--- source ---\n{}",
                name,
                String::from_utf8_lossy(&out.stderr),
                s
            );
        }
    }
    eprintln!("{} verified mutants compiled cleanly", compiled);
}

#[test]
fn deep_nesting_is_bounded() {
    let n = tachyon::parser::MAX_DEPTH as usize - 6;
    let cases = [
        format!("fn main() {{ let x = {}1{}; println(\"{{}}\", x); }}", "(".repeat(n), ")".repeat(n)),
        format!("fn main() {{ let x = {}1; println(\"{{}}\", x); }}", "-".repeat(n)),
        format!("fn main() {{ {}{} }}", "{".repeat(n), "}".repeat(n)),
        format!("fn main() {{ let x = {}1{}; }}", "(".repeat(20 * n), ")".repeat(20 * n)),
        format!("fn main() {{ let x: {}i32{} = None; }}", "Option<".repeat(n), ">".repeat(n)),
        format!("fn main() {{ let x = {}; println(\"{{}}\", x); }}", vec!["1"; n].join(" + ")),
        format!("fn main() {{ let x = {}; }}", vec!["1"; 100_000].join(" + ")),
        format!("fn main() {{ let x = 1{}; }}", ".value()".repeat(50_000)),
        format!("fn f(c: bool) -> i32 {{ {} {{ 2 }} }}", "if c { 1 } else ".repeat(5000)),
    ];
    for src in &cases {
        let a = analyze("deep.ty", src, &Options::default());
        if let Some(p) = &a.program {
            let _ = generate(p, &CodegenOptions::default());
        }
    }
}

/// Mutate each module of a multi-module program in turn (the others intact);
/// loading, cross-module checking and C generation must never panic.
#[test]
fn module_mutations_never_panic() {
    use std::collections::HashMap;
    use tachyon::driver::{analyze_with, Loader};
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/drone");
    let mut files: HashMap<String, String> = HashMap::new();
    for rel in ["control/pid.ty", "flight/vehicle.ty"] {
        files.insert(rel.to_string(), std::fs::read_to_string(root.join(rel)).unwrap());
    }
    let main = std::fs::read_to_string(root.join("main.ty")).unwrap();
    let mut rng = Lcg(0x0dd_c0de);
    let targets: Vec<Option<String>> = vec![None, Some("control/pid.ty".into()), Some("flight/vehicle.ty".into())];
    for target in targets {
        for _ in 0..60 {
            let original = match &target {
                None => main.clone(),
                Some(rel) => files[rel].clone(),
            };
            let mut s = original;
            let pos = char_boundary(&s, (rng.next() as usize) % s.len());
            let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 6);
            let snip = SNIPPETS[(rng.next() as usize) % SNIPPETS.len()];
            s.replace_range(pos..end, snip);
            let (root_src, map) = match &target {
                None => (s.clone(), files.clone()),
                Some(rel) => {
                    let mut m = files.clone();
                    m.insert(rel.clone(), s.clone());
                    (main.clone(), m)
                }
            };
            let r = std::panic::catch_unwind(|| {
                let a = analyze_with("main.ty", &root_src, Loader::Map(map), &Options::default());
                if let Some(p) = &a.program {
                    let _ = generate(p, &CodegenOptions::default());
                }
                let _ = a.file.render_all(&a.diags);
            });
            assert!(r.is_ok(), "panic on mutated module {:?}:\n{}", target, s);
        }
    }
}

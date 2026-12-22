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
    // `FUZZ_ONLY=generics` works on the files with such a name
    let only = std::env::var("FUZZ_ONLY").unwrap_or_default();
    out.retain(|(name, _)| name.contains(&only));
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
    "::<f32[m]>",
    "::<4>",
    "<T: Num, [U], const N>",
    ": Num[1]",
    "[U]",
    "Array<T, N>",
    "Self",
    "Self::",
    ": C",
    " + C",
    "trait C<[U]> { fn c(self) -> f32[U]; }",
    "impl C for S",
];

/// Put a copy of one token of the program in the place of another. Unlike a
/// random edit, this often gives a program that parses.
fn move_token(s: &mut String, rng: &mut Lcg) {
    let mut tokens: Vec<(usize, usize)> = Vec::new();
    let mut word = false;
    for (i, c) in s.char_indices() {
        let w = c.is_alphanumeric() || c == '_';
        match tokens.last_mut() {
            Some(t) if w && word => t.1 = i + c.len_utf8(),
            _ if !c.is_whitespace() => tokens.push((i, i + c.len_utf8())),
            _ => {}
        }
        word = w;
    }
    // mostly a word for a word
    for _ in 0..8 {
        let mut pick = || tokens[rng.next() as usize % tokens.len()];
        let (a, b) = (pick(), pick());
        let is_word = |t: (usize, usize)| s[t.0..t.1].starts_with(|c: char| c.is_alphanumeric());
        if is_word(a) == is_word(b) && s[a.0..a.1] != s[b.0..b.1] {
            let new = s[b.0..b.1].to_string();
            s.replace_range(a.0..a.1, &new);
            return;
        }
    }
}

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
                match rng.next() % 6 {
                    0 => {
                        let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 8);
                        s.replace_range(pos..end, "");
                    }
                    1 => {
                        let snip = SNIPPETS[(rng.next() as usize) % SNIPPETS.len()];
                        s.insert_str(pos, snip);
                    }
                    3..=5 => move_token(&mut s, &mut rng),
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

/// A generic item that is accepted has no error of type in some instance: only
/// what depends on sizes and on the number type may turn up there.
#[test]
fn instances_have_no_type_errors() {
    let iters: usize = std::env::var("FUZZ_ITERS").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
    let allowed = ["E0003", "E2006", "E2007", "E2012", "E2020", "E3004", "E3005"];
    let mut rng = Lcg(0x3c1f_77a1);
    for (name, src) in sources() {
        if !["generic", "traits", "sensors"].iter().any(|x| name.contains(x)) {
            continue;
        }
        for _ in 0..iters {
            let mut s = src.clone();
            move_token(&mut s, &mut rng);
            let a = analyze("fuzz.ty", &s, &Options::default());
            if a.diags.items.iter().any(|d| !d.in_instance) {
                continue;
            }
            for d in &a.diags.items {
                let ok = d.code.starts_with("E4") || allowed.contains(&d.code);
                assert!(ok, "only an instance of a mutant of {} is refused:\n{}\n{}", name, a.file.render(d), s);
            }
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
            match rng.next() % 4 {
                0 => s.replace_range(pos..end, ""),
                1 => s.replace_range(pos..end, snip),
                _ => move_token(&mut s, &mut rng),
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
    let iters: usize = std::env::var("FUZZ_ITERS").ok().and_then(|v| v.parse().ok()).unwrap_or(60);
    let mut rng = Lcg(0x0dd_c0de);
    for (dir, root, modules) in [
        ("examples/drone", "main.ty", ["control/pid.ty", "flight/vehicle.ty"]),
        ("tests/run", "traits_modules.ty", ["lib/sense.ty", "lib/lidar.ty"]),
    ] {
        let read = |rel: &str| {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir).join(rel);
            (rel.to_string(), std::fs::read_to_string(path).unwrap())
        };
        let files: HashMap<String, String> = modules.map(read).into();
        let main = read(root).1;
        for target in [None, Some(modules[0]), Some(modules[1])] {
            for i in 0..iters {
                let mut s = target.map_or(&main, |rel| &files[rel]).clone();
                if i % 2 == 0 {
                    move_token(&mut s, &mut rng);
                } else {
                    let pos = char_boundary(&s, (rng.next() as usize) % s.len());
                    let end = char_boundary(&s, pos + 1 + (rng.next() as usize) % 6);
                    s.replace_range(pos..end, SNIPPETS[(rng.next() as usize) % SNIPPETS.len()]);
                }
                let (mut root_src, mut map) = (main.clone(), files.clone());
                match target {
                    None => root_src = s.clone(),
                    Some(rel) => drop(map.insert(rel.to_string(), s.clone())),
                }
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
}

/// Programs whose types or instances double at each level must not take time
/// or memory in proportion.
#[test]
fn doubling_is_bounded() {
    let check = |src: String| {
        let start = std::time::Instant::now();
        let a = analyze("double.ty", &src, &Options::default());
        if let Some(p) = &a.program {
            let _ = generate(p, &CodegenOptions::default());
        }
        let text = a.file.render_all(&a.diags);
        assert!(start.elapsed().as_secs() < 20, "too slow:\n{}", src);
        assert!(text.len() < 20_000, "the messages are too long:\n{}", text);
        a.diags.items.iter().map(|d| d.code.to_string()).collect::<Vec<_>>()
    };
    let level = |f: &dyn Fn(usize) -> String| (0..40).map(f).collect::<String>();
    let main = "fn main() { let x: Option<S0> = None; f0(1); }\n";

    // a plain struct with two of the next one
    let s = level(&|k| format!("struct S{} {{ x: S{}, y: S{} }}\n", k, k + 1, k + 1));
    let clean: [&str; 0] = [];
    assert_eq!(check(format!("{}struct S40 {{ x: i32 }}\nfn f0(x: i32) {{}}\n{}", s, main)), clean);

    // a type argument that doubles
    let p = "struct P<A, B> { a: A, b: B }\nstruct S0 { x: i32 }\n";
    let f = level(&|k| format!("fn f{}<T>(x: T) {{ f{}(P {{ a: x, b: x }}); }}\n", k, k + 1));
    assert_eq!(check(format!("{}{}fn f40<T>(x: T) {{}}\n{}", p, f, main)), clean);

    // two instances of the next function for each instance
    let f = level(&|k| {
        format!("fn f{}<T>(x: T) {{ f{n}(P {{ a: x, b: 1 }}); f{n}(P {{ a: x, b: true }}); }}\n", k, n = k + 1)
    });
    assert_eq!(check(format!("{}{}fn f40<T>(x: T) {{}}\n{}", p, f, main)), ["E2020"]);

    // the same for structs
    let s = level(&|k| {
        format!("struct Q{}<T> {{ a: Option<Q{n}<P<T, i32>>>, b: Option<Q{n}<P<T, bool>>> }}\n", k, n = k + 1)
    });
    let tail = "struct Q40<T> { x: T }\nfn f0(x: i32) { let q: Option<Q0<i32>> = None; }\n";
    assert_eq!(check(format!("{}{}{}{}", p, s, tail, main)), ["E2020"]);
}

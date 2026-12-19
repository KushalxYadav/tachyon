//! UI tests: every `tests/ui/*.ty` file is compiled and the set of reported
//! diagnostics is compared with `//~ CODE` annotations.
//!
//! * `//~ E2002`   — error expected on this line
//! * `//~^ E2002`  — error expected on the previous line (one `^` per line up)
//! * a file without annotations must compile cleanly.
//!
//! Modules imported by a test (from subdirectories of `tests/ui`) may carry
//! their own annotations; diagnostics are matched per (file, line, code).

use std::collections::BTreeMap;
use std::path::Path;

use tachyon::driver::{analyze_with, Loader, Options};

fn expectations(src: &str) -> BTreeMap<(usize, String), usize> {
    let mut out = BTreeMap::new();
    for (i, line) in src.lines().enumerate() {
        let mut rest = line;
        while let Some(pos) = rest.find("//~") {
            let ann = &rest[pos + 3..];
            let ups = ann.chars().take_while(|c| *c == '^').count();
            let code: String = ann[ups..].trim_start().chars().take_while(|c| c.is_ascii_alphanumeric()).collect();
            *out.entry((i + 1 - ups, code)).or_insert(0) += 1;
            rest = &ann[ups..];
        }
    }
    out
}

type Key = (String, usize, String);

#[test]
fn ui_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ui");
    let mut entries: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    let mut failures = Vec::new();
    let mut count = 0;
    for path in entries {
        if path.extension().and_then(|e| e.to_str()) != Some("ty") {
            continue;
        }
        count += 1;
        let src = std::fs::read_to_string(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let a = analyze_with(&name, &src, Loader::Dir(dir.clone()), &Options::default());
        let mut got: BTreeMap<Key, usize> = BTreeMap::new();
        for d in &a.diags.items {
            let f = a.file.file_of(d.span.lo);
            let (line, _) = f.line_col(d.span.lo);
            *got.entry((f.name.clone(), line, d.code.to_string())).or_insert(0) += 1;
        }
        let mut want: BTreeMap<Key, usize> = BTreeMap::new();
        for f in &a.file.files {
            for ((line, code), n) in expectations(&f.text) {
                *want.entry((f.name.clone(), line, code)).or_insert(0) += n;
            }
        }
        if got != want {
            let mut msg = format!("== {} ==\n", name);
            for (k, n) in &want {
                if got.get(k) != Some(n) {
                    let g = got.get(k).unwrap_or(&0);
                    msg.push_str(&format!("  expected {}x {} at {}:{}, got {}\n", n, k.2, k.0, k.1, g));
                }
            }
            for (k, n) in &got {
                if !want.contains_key(k) {
                    msg.push_str(&format!("  unexpected {}x {} at {}:{}\n", n, k.2, k.0, k.1));
                }
            }
            msg.push_str(&a.file.render_all(&a.diags));
            failures.push(msg);
        }
    }
    assert!(count > 0, "no ui tests found");
    if !failures.is_empty() {
        panic!("{} of {} ui tests failed:\n{}", failures.len(), count, failures.join("\n"));
    }
}

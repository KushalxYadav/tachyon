//! Documentation consistency: the error index is generated from the catalog,
//! and every code the compiler can emit is documented.

use std::path::Path;

#[test]
fn error_index_is_up_to_date() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/ERRORS.md");
    let want = tachyon::errors::markdown();
    if std::env::var("TACHYON_BLESS").is_ok() {
        std::fs::write(&path, &want).unwrap();
    }
    let got = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(got == want, "docs/ERRORS.md is stale; regenerate with TACHYON_BLESS=1 cargo test --test docs");
}

#[test]
fn every_emitted_code_is_documented() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut missing = Vec::new();
    let mut stack = vec![src];
    while let Some(dir) = stack.pop() {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
                continue;
            }
            if p.file_name().unwrap() == "errors.rs" {
                continue;
            }
            let text = std::fs::read_to_string(&p).unwrap();
            let bytes = text.as_bytes();
            for i in 0..bytes.len().saturating_sub(6) {
                if bytes[i] == b'"'
                    && bytes[i + 1] == b'E'
                    && bytes[i + 6] == b'"'
                    && bytes[i + 2..i + 6].iter().all(u8::is_ascii_digit)
                {
                    let code = &text[i + 1..i + 6];
                    if tachyon::errors::lookup(code).is_none() {
                        missing.push(format!("{} in {}", code, p.display()));
                    }
                }
            }
        }
    }
    assert!(missing.is_empty(), "undocumented codes: {:?}", missing);
}

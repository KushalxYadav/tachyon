//! End-to-end tests: every `tests/run/*.ty` is verified, lowered to C11,
//! compiled with strict warnings-as-errors, executed, and its stdout is
//! compared with the sibling `.out` file. Every `examples/*.ty` must also
//! verify and compile.

use std::path::{Path, PathBuf};
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

const CFLAGS: &[&str] = &["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-O2"];

fn scratch(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("tachyon-run-tests-{}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d.join(name)
}

fn build(path: &Path, extra_c: &[PathBuf]) -> Result<PathBuf, String> {
    let src = std::fs::read_to_string(path).unwrap();
    let name = path.file_stem().unwrap().to_string_lossy().to_string();
    let a = analyze(&name, &src, &Options::default());
    if !a.ok() {
        return Err(a.file.render_all(&a.diags));
    }
    let prog = a.program.as_ref().unwrap();
    let has_main = prog.main.is_some();
    let c = generate(prog, &CodegenOptions::default());
    let c_path = scratch(&format!("{}.c", name));
    std::fs::write(&c_path, &c).unwrap();
    let exe = scratch(&name);
    let mut cmd = Command::new(std::env::var("CC").unwrap_or_else(|_| "cc".into()));
    cmd.args(CFLAGS).arg(&c_path);
    for e in extra_c {
        cmd.arg(e);
    }
    if !has_main {
        cmd.arg("-c");
    } else {
        cmd.arg("-lm");
    }
    let out = cmd.arg("-o").arg(&exe).output().unwrap();
    if !out.status.success() {
        return Err(format!(
            "C compilation failed:\n{}\n--- generated C ---\n{}",
            String::from_utf8_lossy(&out.stderr),
            c
        ));
    }
    Ok(exe)
}

#[test]
fn run_suite() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run");
    let mut entries: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    let mut failures = Vec::new();
    let mut count = 0;
    for path in entries {
        if path.extension().and_then(|e| e.to_str()) != Some("ty") {
            continue;
        }
        count += 1;
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let stub = path.with_extension("c");
        let extra: Vec<PathBuf> = if stub.exists() { vec![stub] } else { vec![] };
        let exe = match build(&path, &extra) {
            Ok(e) => e,
            Err(msg) => {
                failures.push(format!("== {} ==\n{}", name, msg));
                continue;
            }
        };
        let out = Command::new(&exe).output().unwrap();
        let got = String::from_utf8_lossy(&out.stdout).to_string();
        let want = std::fs::read_to_string(path.with_extension("out")).unwrap_or_default();
        if got != want || !out.status.success() {
            failures.push(format!(
                "== {} == (exit {:?})\n--- expected ---\n{}--- got ---\n{}",
                name,
                out.status.code(),
                want,
                got
            ));
        }
    }
    assert!(count > 0);
    if !failures.is_empty() {
        panic!("{} of {} run tests failed:\n{}", failures.len(), count, failures.join("\n"));
    }
}

#[test]
fn examples_compile() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut failures = Vec::new();
    for e in std::fs::read_dir(&dir).unwrap() {
        let path = e.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("ty") {
            continue;
        }
        let stub = path.with_extension("c");
        let extra: Vec<PathBuf> = if stub.exists() { vec![stub] } else { vec![] };
        if let Err(msg) = build(&path, &extra) {
            failures.push(format!("== {} ==\n{}", path.display(), msg));
        }
    }
    if !failures.is_empty() {
        panic!("{}", failures.join("\n"));
    }
}

/// The abstract frame model must dominate the real C compiler frames.
#[test]
fn stack_model_is_conservative() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let tyc = env!("CARGO_BIN_EXE_tyc");
    let mut compilers = vec!["cc".to_string()];
    if Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success()) {
        compilers.push("clang".into());
    }
    let mut failures = Vec::new();
    for dir in ["examples", "tests/run"] {
        for e in std::fs::read_dir(root.join(dir)).unwrap() {
            let path = e.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) != Some("ty") {
                continue;
            }
            for (cc, march) in
                compilers.iter().flat_map(|c| [(c, None), (c, Some("-march=x86-64-v3")), (c, Some("-march=x86-64-v4"))])
            {
                if march.is_some() && !cfg!(target_arch = "x86_64") {
                    continue;
                }
                let mut cmd = Command::new(tyc);
                cmd.args(["stack-check", "--cc", cc]);
                if let Some(m) = march {
                    cmd.args(["--cflag", m]);
                }
                let out = cmd.arg(&path).output().unwrap();
                if !out.status.success() {
                    failures.push(format!(
                        "{} ({} {}):\n{}{}",
                        path.display(),
                        cc,
                        march.unwrap_or(""),
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    ));
                }
            }
        }
    }
    if !failures.is_empty() {
        panic!("{}", failures.join("\n"));
    }
}

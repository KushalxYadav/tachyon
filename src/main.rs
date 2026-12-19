//! `tyc` — the Tachyon compiler driver.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use tachyon::codegen::{self, CodegenOptions};
use tachyon::driver::{analyze, Analysis, Options};
use tachyon::hir::Target;

const USAGE: &str = "\
tyc — the Tachyon compiler

USAGE:
    tyc check  <file.ty> [--target T] [--stack-report]
    tyc emit-c <file.ty> [-o out.c] [--header out.h] [--target T]
    tyc build  <file.ty> [-o exe] [--cc CC] [--link file.c]... [--cflag F]... [--target T]
    tyc run    <file.ty> [--cc CC] [--link file.c]... [--cflag F]... [--trace]
    tyc parse  <file.ty>
    tyc explain <CODE>
    tyc --version

TARGETS (stack frame model): cortex-m (default), host";

struct Args {
    cmd: String,
    file: Option<String>,
    out: Option<String>,
    header: Option<String>,
    cc: String,
    links: Vec<String>,
    cflags: Vec<String>,
    target: Target,
    stack_report: bool,
    trace: bool,
}

fn parse_args() -> Result<Args, String> {
    let mut it = std::env::args().skip(1);
    let cmd = it.next().ok_or_else(|| USAGE.to_string())?;
    let mut a = Args {
        cmd,
        file: None,
        out: None,
        header: None,
        cc: std::env::var("CC").unwrap_or_else(|_| "cc".into()),
        links: Vec::new(),
        cflags: Vec::new(),
        target: Target::CORTEX_M,
        stack_report: false,
        trace: false,
    };
    while let Some(x) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("error: `{}` expects a value", name));
        match x.as_str() {
            "-o" => a.out = Some(val("-o")?),
            "--header" => a.header = Some(val("--header")?),
            "--cc" => a.cc = val("--cc")?,
            "--link" => a.links.push(val("--link")?),
            "--cflag" => a.cflags.push(val("--cflag")?),
            "--target" => {
                let t = val("--target")?;
                a.target = Target::from_name(&t).ok_or_else(|| format!("error: unknown target `{}`", t))?;
            }
            "--stack-report" => a.stack_report = true,
            "--trace" => a.trace = true,
            s if s.starts_with('-') && a.cmd != "explain" => return Err(format!("error: unknown option `{}`\n\n{}", s, USAGE)),
            _ => {
                if a.file.is_some() {
                    return Err(format!("error: unexpected argument `{}`", x));
                }
                a.file = Some(x);
            }
        }
    }
    Ok(a)
}

fn load(a: &Args) -> Result<Analysis, ExitCode> {
    let Some(file) = &a.file else {
        eprintln!("{}", USAGE);
        return Err(ExitCode::from(2));
    };
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: cannot read `{}`: {}", file, e);
            return Err(ExitCode::from(2));
        }
    };
    let an = analyze(file, &text, &Options { target: a.target });
    eprint!("{}", an.file.render_all(&an.diags));
    if !an.ok() {
        return Err(ExitCode::from(1));
    }
    Ok(an)
}

/// Standard strict flags every generated translation unit must pass.
pub const STRICT_CFLAGS: &[&str] = &["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-O2"];

fn compile_c(a: &Args, c_path: &Path, exe: &Path, extra: &[&str]) -> Result<(), ExitCode> {
    let mut cmd = Command::new(&a.cc);
    cmd.args(STRICT_CFLAGS).args(extra).args(&a.cflags).arg(c_path);
    for l in &a.links {
        cmd.arg(l);
    }
    cmd.arg("-lm").arg("-o").arg(exe);
    match cmd.status() {
        Ok(s) if s.success() => Ok(()),
        Ok(_) => {
            eprintln!("error: C compiler `{}` failed on generated code ({})", a.cc, c_path.display());
            Err(ExitCode::from(1))
        }
        Err(e) => {
            eprintln!("error: cannot run C compiler `{}`: {}", a.cc, e);
            Err(ExitCode::from(2))
        }
    }
}

fn work_dir() -> PathBuf {
    let d = std::env::temp_dir().join(format!("tyc-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&d);
    d
}

fn run() -> Result<(), ExitCode> {
    let a = match parse_args() {
        Ok(a) => a,
        Err(msg) => {
            eprintln!("{}", msg);
            return Err(ExitCode::from(2));
        }
    };
    match a.cmd.as_str() {
        "--version" | "-V" | "version" => {
            println!("tyc {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        "--help" | "-h" | "help" => {
            println!("{}", USAGE);
            Ok(())
        }
        "explain" => {
            let code = a.file.clone().unwrap_or_default();
            match tachyon::errors::lookup(&code) {
                Some(info) => {
                    println!("{}: {}\n\n{}", info.code, info.title, info.explanation);
                    Ok(())
                }
                None => {
                    eprintln!("error: unknown error code `{}`", code);
                    Err(ExitCode::from(2))
                }
            }
        }
        "parse" => {
            let Some(file) = &a.file else {
                eprintln!("{}", USAGE);
                return Err(ExitCode::from(2));
            };
            let text = std::fs::read_to_string(file).map_err(|e| {
                eprintln!("error: cannot read `{}`: {}", file, e);
                ExitCode::from(2)
            })?;
            let sf = tachyon::diag::SourceFile::new(file.clone(), text);
            let mut diags = tachyon::diag::Diags::new();
            let toks = tachyon::lexer::lex(&sf.text, &mut diags);
            let prog = tachyon::parser::parse(toks, &mut diags);
            if diags.has_errors() {
                eprint!("{}", sf.render_all(&diags));
                return Err(ExitCode::from(1));
            }
            println!("{:#?}", prog);
            Ok(())
        }
        "check" => {
            let an = load(&a)?;
            if a.stack_report {
                if let (Some(p), Some(rt)) = (&an.program, &an.rt) {
                    print!("{}", tachyon::realtime::report(p, rt));
                }
            }
            eprintln!("ok: `{}` verified (types, units, memory safety, real-time, fsm)", an.file.name);
            Ok(())
        }
        "emit-c" => {
            let an = load(&a)?;
            let p = an.program.as_ref().unwrap();
            let c = codegen::generate(p, &CodegenOptions::default());
            match &a.out {
                Some(o) => std::fs::write(o, c).map_err(|e| {
                    eprintln!("error: cannot write `{}`: {}", o, e);
                    ExitCode::from(2)
                })?,
                None => print!("{}", c),
            }
            if let Some(h) = &a.header {
                let guard = Path::new(h)
                    .file_name()
                    .map(|n| n.to_string_lossy().to_uppercase().replace(|c: char| !c.is_ascii_alphanumeric(), "_"))
                    .unwrap_or_else(|| "TACHYON_H".into());
                std::fs::write(h, codegen::header(p, &guard)).map_err(|e| {
                    eprintln!("error: cannot write `{}`: {}", h, e);
                    ExitCode::from(2)
                })?;
            }
            Ok(())
        }
        "build" | "run" => {
            let an = load(&a)?;
            let p = an.program.as_ref().unwrap();
            if a.cmd == "run" && p.main.is_none() {
                eprintln!("error: `{}` has no `fn main()` to run", an.file.name);
                return Err(ExitCode::from(1));
            }
            let c = codegen::generate(p, &CodegenOptions::default());
            let dir = work_dir();
            let stem = Path::new(&an.file.name).file_stem().unwrap().to_string_lossy().to_string();
            let c_path = dir.join(format!("{}.c", stem));
            std::fs::write(&c_path, c).map_err(|e| {
                eprintln!("error: cannot write `{}`: {}", c_path.display(), e);
                ExitCode::from(2)
            })?;
            let exe = match (&a.out, a.cmd.as_str()) {
                (Some(o), _) => PathBuf::from(o),
                (None, "build") => PathBuf::from(&stem),
                (None, _) => dir.join(&stem),
            };
            let extra: &[&str] = if a.cmd == "run" && a.trace { &["-DTY_TRACE_ECHO"] } else { &[] };
            compile_c(&a, &c_path, &exe, extra)?;
            if a.cmd == "build" {
                eprintln!("ok: built `{}`", exe.display());
                let _ = std::fs::remove_dir_all(&dir);
                return Ok(());
            }
            let status = Command::new(&exe).status();
            let _ = std::fs::remove_dir_all(&dir);
            match status {
                Ok(s) => match s.code() {
                    Some(0) => Ok(()),
                    Some(c) => Err(ExitCode::from(c.clamp(1, 255) as u8)),
                    None => Err(ExitCode::from(1)),
                },
                Err(e) => {
                    eprintln!("error: cannot run `{}`: {}", exe.display(), e);
                    Err(ExitCode::from(2))
                }
            }
        }
        other => {
            eprintln!("error: unknown command `{}`\n\n{}", other, USAGE);
            Err(ExitCode::from(2))
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(c) => c,
    }
}

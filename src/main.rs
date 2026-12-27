//! `tyc` — the Tachyon compiler driver.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use tachyon::codegen::{self, CodegenOptions};
use tachyon::driver::{analyze_modules, analyze_package, Analysis, Options};
use tachyon::hir::Target;
use tachyon::package::{self, commands, Mode};
use tachyon::testing;

const USAGE: &str = "\
tyc — the Tachyon compiler

USAGE:
    tyc check  <file.ty> [--target T] [--stack-report] [--wcet-report] [--cpu-mhz MHZ]
                     [--stack-size BYTES]
    tyc emit-c <file.ty> [-o out.c] [--header out.h] [--target T]
    tyc build  <file.ty> [-o exe] [--cc CC] [--link file.c]... [--cflag F]... [--target T]
    tyc run    <file.ty> [--cc CC] [--link file.c]... [--cflag F]... [--trace]
    tyc test   [file.ty] [--only NAME] [--show-output] [--timeout SECONDS] [--cc CC]
                     [--link file.c]... [--cflag F]...
                     run the `@test` functions of a file, or of the whole package
    tyc stack-check <file.ty> [--cc CC] [--cflag F]...
                     compare the frame model (target host) with the C compiler's
                     -fstack-usage report for the generated code
    tyc parse  <file.ty>
    tyc explain <CODE>

    tyc new    <dir> [--lib]        make a program, or a library
    tyc add    <dir | git address> [--version V | --rev COMMIT]
    tyc remove <package>
    tyc update [package]            use the latest compatible releases
    tyc fetch                       download all packages
    tyc tree                        show which package needs which

    In a directory with `tachyon.toml`, `check`, `emit-c`, `build` and `run` can go
    without a file: it is `main.ty`. `--offline` keeps them and `fetch` and `tree`
    off the network; `--locked` refuses to change `tachyon.lock`.

    tyc lsp          a language server for editors, on standard input and output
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
    wcet_report: bool,
    cpu_mhz: Option<f64>,
    stack_size: Option<u64>,
    trace: bool,
    lib: bool,
    version: Option<String>,
    rev: Option<String>,
    mode: Mode,
    only: Option<String>,
    show_output: bool,
    timeout: u64,
    /// C files of the packages.
    sources: Vec<PathBuf>,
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
        wcet_report: false,
        cpu_mhz: None,
        stack_size: None,
        trace: false,
        lib: false,
        version: None,
        rev: None,
        mode: Mode::Online,
        only: None,
        show_output: false,
        timeout: 60,
        sources: Vec::new(),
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
            "--wcet-report" => a.wcet_report = true,
            "--cpu-mhz" => {
                let v = val("--cpu-mhz")?;
                match v.parse::<f64>() {
                    Ok(m) if m > 0.0 => a.cpu_mhz = Some(m),
                    _ => return Err(format!("error: `--cpu-mhz` expects a positive number, found `{}`", v)),
                }
            }
            "--stack-size" => {
                let v = val("--stack-size")?;
                let (digits, unit) = match v.strip_suffix(['k', 'K']) {
                    Some(d) => (d, 1024),
                    None => (v.as_str(), 1),
                };
                match digits.parse::<u64>().ok().and_then(|n| n.checked_mul(unit)) {
                    Some(n) if n > 0 => a.stack_size = Some(n),
                    _ => return Err(format!("error: `--stack-size` expects bytes, such as 4096 or 4K, found `{}`", v)),
                }
            }
            "--trace" => a.trace = true,
            "--only" if a.cmd == "test" => a.only = Some(val("--only")?),
            "--show-output" if a.cmd == "test" => a.show_output = true,
            "--timeout" if a.cmd == "test" => {
                let v = val("--timeout")?;
                let n = v.parse().ok().filter(|n| *n > 0);
                a.timeout = n.ok_or(format!("error: `--timeout` expects seconds, found `{}`", v))?;
            }
            "--lib" if a.cmd == "new" => a.lib = true,
            "--version" if a.cmd == "add" => a.version = Some(val("--version")?),
            "--rev" if a.cmd == "add" => a.rev = Some(val("--rev")?),
            "--offline" | "--locked" if !["new", "add", "remove", "update"].contains(&a.cmd.as_str()) => {
                let mode = if x == "--offline" { Mode::Offline } else { Mode::Locked };
                if a.mode != Mode::Online && a.mode != mode {
                    return Err("error: `--offline` and `--locked` do not go together".into());
                }
                a.mode = mode;
            }
            // the only way, but editors like to say so
            "--stdio" if a.cmd == "lsp" => {}
            s if s.starts_with('-') && a.cmd != "explain" => {
                return Err(format!("error: unknown option `{}`\n\n{}", s, USAGE))
            }
            _ => {
                if a.file.is_some() {
                    return Err(format!("error: unexpected argument `{}`", x));
                }
                a.file = Some(x);
            }
        }
    }
    if a.stack_size.is_some() && a.target.interrupt_entry.is_none() {
        return Err(format!("error: `--stack-size` does not apply to target `{}`", a.target.name));
    }
    Ok(a)
}

fn load(a: &mut Args) -> Result<Analysis, ExitCode> {
    let file = match &a.file {
        Some(f) => PathBuf::from(f),
        None => commands::main_file(a.cmd == "check").map_err(|e| {
            eprintln!("error: no file is given, and {}\n\n{}", e, USAGE);
            ExitCode::from(2)
        })?,
    };
    let packages = package::for_file(&file, a.mode);
    a.sources = packages.list.iter().flat_map(|p| p.c.clone()).collect();
    let an = match analyze_package(
        &file,
        packages,
        // `check` is for everything, the others make a program
        &Options { target: a.target, cpu_mhz: a.cpu_mhz, stack_size: a.stack_size, drop_tests: a.cmd != "check" },
    ) {
        Ok(an) => an,
        Err(e) => {
            eprintln!("error: {}", e);
            return Err(ExitCode::from(2));
        }
    };
    eprint!("{}", an.file.render_all(&an.diags));
    if !an.ok() {
        return Err(ExitCode::from(1));
    }
    Ok(an)
}

/// Standard strict flags every generated translation unit must pass.
pub const STRICT_CFLAGS: &[&str] = &[
    "-std=c11",
    "-pedantic",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wno-type-limits",
    "-Wno-tautological-compare",
    "-O2",
    "-DTY_HOST",
];

fn compile_c(a: &Args, c_path: &Path, exe: &Path, extra: &[&str]) -> Result<(), ExitCode> {
    let mut cmd = Command::new(&a.cc);
    cmd.args(STRICT_CFLAGS).args(extra).args(&a.cflags).arg(c_path);
    // a file can be given and belong to a package as well
    let mut seen = std::collections::HashSet::new();
    for l in a.links.iter().map(PathBuf::from).chain(a.sources.iter().cloned()) {
        if seen.insert(std::fs::canonicalize(&l).unwrap_or(l.clone())) {
            cmd.arg(l);
        }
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
    let mut a = match parse_args() {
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
            let an = load(&mut a)?;
            if a.stack_report {
                if let (Some(p), Some(rt)) = (&an.program, &an.rt) {
                    print!("{}", tachyon::realtime::report(p, rt));
                }
            }
            if a.wcet_report {
                if let (Some(p), Some(w)) = (&an.program, &an.wcet) {
                    print!("{}", tachyon::wcet::report(p, w));
                }
            }
            eprintln!("ok: `{}` verified (types, units, memory safety, real-time, fsm)", an.file.name);
            Ok(())
        }
        "emit-c" => {
            let an = load(&mut a)?;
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
                    .map(|n| codegen::header_guard(&n.to_string_lossy()))
                    .unwrap_or_else(|| "TACHYON_H".into());
                std::fs::write(h, codegen::header(p, &guard)).map_err(|e| {
                    eprintln!("error: cannot write `{}`: {}", h, e);
                    ExitCode::from(2)
                })?;
            }
            Ok(())
        }
        "build" | "run" => {
            let an = load(&mut a)?;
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
        "new" | "add" | "remove" | "update" | "fetch" | "tree" => {
            let what = a.file.as_deref();
            let done = match (a.cmd.as_str(), what) {
                ("new", Some(dir)) => commands::new(dir, a.lib),
                ("add", Some(x)) => commands::add(x, a.version.as_deref(), a.rev.as_deref()),
                ("remove", Some(x)) => commands::remove(x),
                ("update", x) => commands::update(x),
                ("fetch", None) => commands::fetch(a.mode),
                ("tree", None) => commands::tree(a.mode),
                (cmd, _) => Err(format!("`tyc {}` is not used like this\n\n{}", cmd, USAGE)),
            };
            match done {
                Ok(text) => {
                    println!("{}", text);
                    Ok(())
                }
                Err(e) => {
                    eprintln!("error: {}", e);
                    Err(ExitCode::from(1))
                }
            }
        }
        "test" => test(a),
        "stack-check" => stack_check(a),
        "lsp" => match tachyon::lsp::serve() {
            0 => Ok(()),
            _ => Err(ExitCode::from(1)),
        },
        other => {
            eprintln!("error: unknown command `{}`\n\n{}", other, USAGE);
            Err(ExitCode::from(2))
        }
    }
}

/// Run tests, each in a process of its own.
fn test(mut a: Args) -> Result<(), ExitCode> {
    let wrong = |e: String| {
        eprintln!("error: {}", e);
        ExitCode::from(2)
    };
    let given = a.file.as_ref().map(PathBuf::from);
    if let Some(f) = given.as_ref().filter(|f| !f.is_file()) {
        return Err(wrong(format!("there is no file `{}`; to choose tests by name, use `--only`", f.display())));
    }
    let packages = package::for_file(given.as_deref().unwrap_or(Path::new("main.ty")), a.mode);
    let dir = packages.list[0].dir.clone();
    let files = match &given {
        Some(f) => {
            let out = || wrong(format!("`{}` is not in {}", f.display(), dir.display()));
            vec![package::inside(&dir, f).ok_or_else(out)?]
        }
        None if packages.files.is_empty() => {
            return Err(wrong("there is no `tachyon.toml` here or in a directory above; give a file".into()));
        }
        None => testing::files_in(&dir),
    };
    a.sources = packages.list.iter().flat_map(|p| p.c.clone()).collect();
    let (an, names) =
        analyze_modules(&files, packages, &Options { target: a.target, ..Options::default() }).map_err(wrong)?;
    eprint!("{}", an.file.render_all(&an.diags));
    let Some(p) = an.program.as_ref().filter(|_| an.ok()) else { return Err(ExitCode::from(1)) };
    let tests = testing::cases(p, &an.file, &names, a.only.as_deref());
    if tests.is_empty() {
        return match &a.only {
            Some(n) => Err(wrong(format!("no test has `{}` in its name", n))),
            None => {
                println!("no tests; a test is a function `@test fn name() {{ .. }}`");
                Ok(())
            }
        };
    }
    let work = work_dir();
    let (c_path, exe) = (work.join("tests.c"), work.join("tests"));
    let done = (|| {
        std::fs::write(&c_path, codegen::generate_tests(p, &tests))
            .map_err(|e| wrong(format!("cannot write `{}`: {}", c_path.display(), e)))?;
        compile_c(&a, &c_path, &exe, &[])?;
        let mut failed = 0;
        for (i, t) in tests.iter().enumerate() {
            let o = testing::run(&exe, i, std::time::Duration::from_secs(a.timeout));
            println!("{} {}", if o.ok() { "ok    " } else { "FAILED" }, p.fns[*t].name);
            if !o.ok() {
                failed += 1;
                print!("{}", o.show(&an.file));
            } else if a.show_output {
                print!("{}", o.printed());
            }
        }
        println!("{} passed, {} failed", tests.len() - failed, failed);
        if failed > 0 {
            return Err(ExitCode::from(1));
        }
        Ok(())
    })();
    let _ = std::fs::remove_dir_all(&work);
    done
}

/// Cross-check the abstract frame model against the C compiler's own
/// `-fstack-usage` numbers for the generated code (host target).
fn stack_check(mut a: Args) -> Result<(), ExitCode> {
    a.target = Target::HOST;
    let an = load(&mut a)?;
    let p = an.program.as_ref().unwrap();
    let rt = an.rt.as_ref().unwrap();
    let c = codegen::generate(p, &CodegenOptions { emit_main: false });
    let dir = work_dir();
    let c_path = dir.join("stack_check.c");
    let o_path = dir.join("stack_check.o");
    std::fs::write(&c_path, c).map_err(|_| ExitCode::from(2))?;
    let status = Command::new(&a.cc)
        .args(["-std=c11", "-O2", "-fstack-usage", "-c"])
        .args(&a.cflags)
        .arg(&c_path)
        .arg("-o")
        .arg(&o_path)
        .current_dir(&dir)
        .status();
    if !matches!(status, Ok(s) if s.success()) {
        eprintln!("error: `{}` failed to compile the generated C with -fstack-usage", a.cc);
        return Err(ExitCode::from(2));
    }
    let su = std::fs::read_to_string(dir.join("stack_check.su")).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&dir);
    // file:line:col:function<TAB>bytes<TAB>qualifiers
    let mut cc_frame: std::collections::HashMap<String, (u64, String)> = Default::default();
    for line in su.lines() {
        let mut parts = line.split('\t');
        let (Some(loc), Some(bytes), qual) = (parts.next(), parts.next(), parts.next().unwrap_or("")) else { continue };
        let func = loc.rsplit(':').next().unwrap_or("").to_string();
        if let Ok(b) = bytes.trim().parse::<u64>() {
            cc_frame.insert(func, (b, qual.to_string()));
        }
    }
    // worst-case depth with the compiler's frames over the same call DAG
    fn cc_worst(
        p: &tachyon::hir::Program,
        rt: &tachyon::realtime::RtAnalysis,
        cc: &std::collections::HashMap<String, (u64, String)>,
        cn: &codegen::CNames,
        f: usize,
        seen: &mut Vec<usize>,
    ) -> Option<u64> {
        let fd = &p.fns[f];
        if fd.is_extern {
            return fd.attrs.stack_max.map(|s| s.0);
        }
        if seen.contains(&f) {
            return None;
        }
        seen.push(f);
        let own = cc.get(&cn.fns[f]).map(|x| x.0)?;
        let mut deepest = 0;
        for c in &rt.calls[f] {
            deepest = deepest.max(cc_worst(p, rt, cc, cn, c.callee, seen)?);
        }
        seen.pop();
        Some(own + deepest)
    }
    let cn = codegen::CNames::new(p);
    println!("stack check: frame model (target `host`) vs `{} -O2 -fstack-usage`", a.cc);
    let w = rt.stack.iter().map(|e| p.fns[e.func].name.len()).max().unwrap_or(0).max(28);
    println!("{:<w$} {:>9} {:>9} {:>10} {:>10}  status", "function", "model", "cc", "model-max", "cc-max");
    let mut bad = false;
    for e in &rt.stack {
        let f = &p.fns[e.func];
        if !f.attrs.realtime {
            continue;
        }
        let (ccf, qual) = cc_frame.get(&cn.fns[e.func]).cloned().unwrap_or((0, "inlined".into()));
        let ccw = cc_worst(p, rt, &cc_frame, &cn, e.func, &mut Vec::new());
        let mw = e.worst.unwrap_or(0);
        let ok = ccw.is_some_and(|w| w <= mw) && matches!(qual.trim(), "static" | "dynamic,bounded");
        bad |= !ok;
        println!(
            "{:<w$} {:>7} B {:>7} B {:>8} B {:>8}  {}",
            f.name,
            e.frame.total,
            ccf,
            mw,
            ccw.map(|w| format!("{} B", w)).unwrap_or_else(|| "?".into()),
            if ok { "ok (model is conservative)".to_string() } else { format!("CHECK ({})", qual.trim()) }
        );
    }
    if bad {
        eprintln!("warning: the compiler's stack usage exceeds the model for some functions");
        return Err(ExitCode::from(1));
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(c) => c,
    }
}

//! `tyc` — the Tachyon compiler driver.

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("--version") | Some("-V") => {
            println!("tyc {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        Some("explain") => match args.get(1).and_then(|c| tachyon::errors::lookup(c)) {
            Some(info) => {
                println!("{}: {}\n\n{}", info.code, info.title, info.explanation);
                ExitCode::SUCCESS
            }
            None => {
                eprintln!("error: unknown error code");
                ExitCode::from(2)
            }
        },
        Some("parse") if args.len() > 1 => {
            let text = match std::fs::read_to_string(&args[1]) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: cannot read `{}`: {}", args[1], e);
                    return ExitCode::from(2);
                }
            };
            let file = tachyon::diag::SourceFile::new(args[1].clone(), text);
            let mut diags = tachyon::diag::Diags::new();
            let toks = tachyon::lexer::lex(&file.text, &mut diags);
            let prog = tachyon::parser::parse(toks, &mut diags);
            if diags.has_errors() {
                eprint!("{}", file.render_all(&diags));
                return ExitCode::from(1);
            }
            println!("{:#?}", prog);
            ExitCode::SUCCESS
        }
        Some("check") if args.len() > 1 => {
            let text = match std::fs::read_to_string(&args[1]) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: cannot read `{}`: {}", args[1], e);
                    return ExitCode::from(2);
                }
            };
            let a = tachyon::driver::analyze(&args[1], &text, &Default::default());
            eprint!("{}", a.file.render_all(&a.diags));
            if a.ok() { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        _ => {
            eprintln!("usage: tyc <check FILE | parse FILE | explain CODE | --version>");
            ExitCode::from(2)
        }
    }
}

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
        _ => {
            eprintln!("usage: tyc <explain CODE | --version>");
            ExitCode::from(2)
        }
    }
}

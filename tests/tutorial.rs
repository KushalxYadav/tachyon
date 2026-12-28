//! Runs everything in docs/TUTORIAL.md. After changing it or the compiler, write the
//! outputs anew with `TACHYON_BLESS=1 cargo test --test tutorial`, and read them.
//!
//! A comment before a block says what it is:
//!
//! * `main.ty`: the whole program from now on, `append`: more of it, `part`: lines in it
//! * `tyc ARGUMENTS`: the output of this command
//! * `change: OLD => NEW`: only for the next command; `change and keep` for all
use std::fs;
use std::path::Path;
use std::process::Command;

fn output(dir: &Path, args: &str) -> (String, bool) {
    let out =
        Command::new(env!("CARGO_BIN_EXE_tyc")).args(args.split_whitespace()).current_dir(dir).output().expect("tyc");
    let text = [out.stdout, out.stderr].concat();
    (String::from_utf8(text).unwrap().trim_end().to_string(), out.status.success())
}

#[test]
fn the_tutorial_is_right() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/TUTORIAL.md");
    let text = fs::read_to_string(&path).unwrap();
    let root = std::env::temp_dir().join(format!("tachyon-tutorial-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).unwrap();
    assert!(output(&root, "new drone").1);
    let dir = root.join("drone");

    let mut program = String::new();
    let mut new = String::new();
    let mut said: Vec<&str> = Vec::new();
    let mut change: Option<(String, String)> = None;
    let mut checked = 0;
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        new.push_str(line);
        new.push('\n');
        if let Some(x) = line.strip_prefix("<!-- ").and_then(|x| x.strip_suffix(" -->")) {
            if let Some(rule) = x.strip_prefix("change") {
                let keep = rule.starts_with(" and keep: ");
                let (old, to) = rule.split_once(": ").unwrap().1.split_once(" => ").unwrap();
                let (old, to) = (old.replace("\\n", "\n"), to.replace("\\n", "\n"));
                assert_eq!(program.matches(&old).count(), 1, "`{}` is not in the program once", old);
                if keep {
                    program = program.replace(&old, &to);
                } else {
                    change = Some((old, to));
                }
            } else {
                said.push(x);
            }
            continue;
        }
        let Some(language) = line.strip_prefix("```") else {
            assert!(said.is_empty() || line.is_empty(), "no block after `{}`", said[0]);
            continue;
        };
        let block: Vec<&str> = lines.by_ref().take_while(|x| *x != "```").collect();
        let block = block.join("\n");
        let what = said.pop().unwrap_or("");
        let mut show = block.clone();
        match (language, what) {
            ("bash", "") => {}
            ("tachyon", "main.ty") => program = block + "\n",
            ("tachyon", "append") => program = format!("{}\n{}\n", program, block),
            ("tachyon", "part") => assert!(program.contains(&block), "not in the program:\n{}", block),
            ("text", x) if x.starts_with("tyc ") => {
                let now = match &change {
                    Some((old, to)) => program.replace(old, to),
                    None => program.clone(),
                };
                fs::write(dir.join("main.ty"), now).unwrap();
                let (got, ok) = output(&dir, &x[4..]);
                // what the text changes is always a mistake
                assert_eq!(ok, change.is_none(), "`{}`:\n{}", x, got);
                change = None;
                show = got;
                checked += 1;
            }
            _ => panic!("what is this block of `{}` with `{}`?\n{}", language, what, show),
        }
        if !show.is_empty() {
            new.push_str(&show);
            new.push('\n');
        }
        new.push_str("```\n");
    }
    let _ = fs::remove_dir_all(&root);
    assert!(change.is_none() && said.is_empty() && checked > 10);
    if std::env::var_os("TACHYON_BLESS").is_some() {
        fs::write(&path, new).unwrap();
    } else if new != text {
        let wrong = new.lines().zip(text.lines()).find(|(a, b)| a != b);
        panic!("docs/TUTORIAL.md shows something else than tyc: {:?}\nwrite it anew with TACHYON_BLESS=1", wrong);
    }

    // the table of contents leads somewhere
    for line in text.lines().filter(|x| x.contains("](#")) {
        let to = line.split("](#").nth(1).unwrap().split(')').next().unwrap();
        let found = text.lines().filter_map(|x| x.strip_prefix("## ")).any(|x| {
            let x: String = x.to_lowercase().chars().filter(|c| c.is_alphanumeric() || " -".contains(*c)).collect();
            x.replace(' ', "-") == to
        });
        assert!(found, "no chapter #{}", to);
    }
}

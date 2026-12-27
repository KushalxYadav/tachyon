//! `tyc test`: which tests run, and what is said about those that fail.

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A directory that is gone after the test.
struct Temp(PathBuf);
impl Temp {
    fn new(files: &[(&str, &str)]) -> Temp {
        static N: AtomicUsize = AtomicUsize::new(0);
        let n = N.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("tachyon-testing-{}-{}", std::process::id(), n));
        std::fs::create_dir_all(&dir).unwrap();
        let t = Temp(dir.canonicalize().unwrap());
        files.iter().for_each(|(p, text)| t.write(p, text));
        t
    }
    fn write(&self, p: &str, text: &str) {
        let f = self.0.join(p);
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, text).unwrap();
    }
    /// The exit code, and what is printed.
    fn tyc(&self, dir: &str, args: &[&str]) -> (i32, String) {
        let mut c = Command::new(env!("CARGO_BIN_EXE_tyc"));
        let out = c.args(args).current_dir(self.0.join(dir)).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
        (out.status.code().unwrap(), text)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const PACKAGE: &str = "[package]\nname = \"demo\"\n";

#[test]
fn a_failure_says_what_and_where() {
    let t = Temp::new(&[(
        "a.ty",
        "\
enum Mode { Idle, Fly }
fsm Door initial(Shut) { state Shut -> Open; state Open -> Shut; }
fn half(x: f32[m]) -> f32[m] { return x / 2.0; }
fn bump(mut x: i32) -> i32 { x = x + 1; return x; }
@test fn near<[U]>(a: f32[U], b: f32[U]) {
    assert(abs(a - b) < 0.5[U], \"{} is far from {}\", a, b);
}
@test fn good() { assert(half(3.0[m]) == 1.5[m]); near(1.0[s], 1.1[s]); }
@test fn bad() {
    println(\"so {}\", 1);
    assert(half(1.2[m])
        == 0.7[m]);
    let mut n = 1;
    assert(bump(mut n) == bump(mut n));
    assert(n == 3, \"{}%\\nnot {{3}}\", n + 1);
    assert(n == 4, \"{}%\\nnot {{3}}\", n + 1);
    near(1.0[m], 2.0[m]);
    let mut d = Door::new();
    d -> Open;
    assert(d == Door::Shut);
    assert(Mode::Fly != Mode::Fly);
    assert(0.1 + 0.2 == 0.3);
    assert(n < 2 && n > 0);
}
",
    )]);
    let (code, text) = t.tyc(".", &["test", "a.ty"]);
    let want = "\
ok     a::good
FAILED a::bad
  a.ty:11:5: assert(half(1.2[m]) == 0.7[m])
      left:  0.6 m
      right: 0.7 m
  a.ty:14:5: assert(bump(mut n) == bump(mut n))
      left:  2
      right: 3
  a.ty:16:5: assert(n == 4, \"{}%\\nnot {{3}}\", n + 1)
      left:  3
      right: 4
      4%
      not {3}
  a.ty:17:5: near(1.0[m], 2.0[m])
      in a.ty:6:5: assert(abs(a - b) < 0.5[U], \"{} is far from {}\", a, b)
      left:  1 m
      right: 0.5 m
      1 m is far from 2 m
  a.ty:20:5: assert(d == Door::Shut)
      left:  Open
      right: Shut
  a.ty:21:5: assert(Mode::Fly != Mode::Fly)
      left:  Fly
      right: Fly
  a.ty:22:5: assert(0.1 + 0.2 == 0.3)
      left:  0.30000000000000004
      right: 0.3
  a.ty:23:5: assert(n < 2 && n > 0)
  printed:
      so 1
1 passed, 1 failed
";
    assert_eq!((code, text.as_str()), (1, want), "\n{}", text);
}

#[test]
fn every_test_starts_afresh_and_alone() {
    let t = Temp::new(&[
        ("tachyon.toml", "[package]\nname = \"demo\"\nc = [\"hw.c\"]\n"),
        (
            "hw.c",
            "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\nvoid hw(int32_t x);\n\
             void hw(int32_t x) { if (x == 0) abort(); if (x == 1) exit(0); fputs(\"from C\\n\", stderr); }\n",
        ),
        (
            "x.ty",
            "static mut N: i32 = 0;\n@isr(priority = 1) fn tick() { N = N + 1; }\nextern \"C\" fn hw(x: i32);\n\
             @test fn a_first() { tick(); assert(N == 1); }\n@test fn a_second() { tick(); assert(N == 1); }\n\
             @test fn b_aborts() { hw(0); }\n@test fn b_leaves() { hw(1); }\n@test fn c_talks() { hw(2); }\n\
             @test fn d_hangs() { let mut i = 0; while true { println(\"line {}\", i); i = i + 1; } }\n\
             @test fn d_often() { for i in 0..50 { assert(i < 0); } }\n",
        ),
    ]);
    let (code, text) = t.tyc(".", &["test", "--timeout", "1", "--show-output"]);
    assert_eq!(code, 1);
    for want in [
        "ok     x::a_first\nok     x::a_second\nFAILED x::b_aborts\n  it stopped before its end (signal",
        "FAILED x::b_leaves\n  it stopped before its end (exit status: 0)\n",
        "ok     x::c_talks\n  printed:\n      from C\n",
        "FAILED x::d_hangs\n  it was still running after 1 s\n  printed:\n      line 0\n",
        " more lines ..\n",
        "  and 40 more\n3 passed, 4 failed\n",
    ] {
        assert!(text.contains(want), "no {:?} in\n{}", want, text);
    }
    assert!(text.len() < 5000);
}

#[test]
fn the_tests_of_a_package() {
    let lib = "import other;\nimport helpers;\npub fn two() -> i32 { return other::one() * 2; }\nfn main() { println(\"{}\", two()); }\n\
               @test fn twice() { assert(two() == 2); helpers::same(two(), 2); }\n";
    let t = Temp::new(&[
        ("app/tachyon.toml", &format!("{}[dependencies]\nother = {{ path = \"../other\" }}\n", PACKAGE)[..]),
        ("app/main.ty", lib),
        ("app/helpers.ty", "@test pub fn same(a: i32, b: i32) { assert(a == b); }\n"),
        (
            "app/deep/my-file.ty",
            "import main;\n@test fn from_there() { assert(main::two() == 2); }\n@test fn twice() {}\n",
        ),
        ("app/plain.ty", "this is not parsed: @ test\n"),
        ("app/target/x.ty", "@test fn skipped() { nonsense }\n"),
        ("app/.hidden/x.ty", "@test fn skipped() { nonsense }\n"),
        ("app/inner/tachyon.toml", "[package]\nname = \"inner\"\n"),
        ("app/inner/x.ty", "@test fn skipped() { nonsense }\n"),
        ("other/tachyon.toml", "[package]\nname = \"other\"\n"),
        ("other/lib.ty", "pub fn one() -> i32 { return 1; }\n@test fn elsewhere() { assert(1.0[m] == 1); }\n"),
    ]);
    let all = "ok     deep::my-file::from_there\nok     deep::my-file::twice\nok     main::twice\n3 passed, 0 failed\n";
    t.write("app/plain.ty", "fn unused() {}\n");
    assert_eq!(t.tyc("app", &["test"]), (0, all.into()));
    assert_eq!(t.tyc("app/deep", &["test"]), (0, all.into()));
    let two = "ok     deep::my-file::twice\nok     main::twice\n2 passed, 0 failed\n";
    assert_eq!(t.tyc("app", &["test", "--only", "twice"]), (0, two.into()));
    let one = "ok     main::twice\n1 passed, 0 failed\n";
    assert_eq!(t.tyc("app", &["test", "--only", "main::twice"]), (0, one.into()));
    assert_eq!(t.tyc("app/deep", &["test", "../main.ty"]), (0, one.into()));
    assert_eq!(t.tyc("app", &["test", "--only", "there"]).1.lines().count(), 2);
    assert_eq!(t.tyc("app", &["test", "--only", "none"]), (2, "error: no test has `none` in its name\n".into()));
    assert!(t.tyc("app", &["test", "twice"]).1.contains("use `--only`"));
    let (code, text) = t.tyc("app", &["test", "plain.ty"]);
    assert!(code == 0 && text.starts_with("no tests;"), "{}", text);
    // the program is made without tests, but `check` looks at them
    assert_eq!(t.tyc("app", &["run"]), (0, "2\n".into()));
    let (_, c) = t.tyc("app", &["emit-c"]);
    assert!(!c.contains("twice") && !c.contains("same") && !c.contains("tyrt_fail"));
    t.write("app/main.ty", &lib.replace("two() == 2", "two() == nothing"));
    assert_eq!(t.tyc("app", &["run"]), (0, "2\n".into()));
    assert!(t.tyc("app", &["check"]).1.contains("E1001"));
    let (code, text) = t.tyc("app", &["test"]);
    assert!(code == 1 && text.contains("E1001") && text.contains("main.ty:5:"), "{}", text);
}

#[test]
fn a_file_without_a_package() {
    let t = Temp::new(&[
        ("a.ty", "import b;\n@test fn x() { assert(b::y() == 1); }\n"),
        ("b.ty", "pub fn y() -> i32 { return 1; }\n"),
    ]);
    assert_eq!(t.tyc(".", &["test", "a.ty"]), (0, "ok     a::x\n1 passed, 0 failed\n".into()));
    assert!(t.tyc(".", &["test"]).1.contains("give a file"));
    // a new library has one
    assert_eq!(t.tyc(".", &["new", "lib1", "--lib"]).0, 0);
    let (code, text) = t.tyc("lib1", &["test"]);
    assert!(code == 0 && text.ends_with("1 passed, 0 failed\n"), "{}", text);
}

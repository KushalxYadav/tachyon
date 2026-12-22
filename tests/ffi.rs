//! The C interface: random programs export functions over random types, and a
//! client written from the generated header alone calls them. Every exported
//! function passes its arguments on to an `extern "C"` function of the client
//! and returns what that returns, so each value crosses in both directions.
//!
//! The client is compiled as C and as C++. `FFI_CASES=N` sets the number of
//! programs.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use tachyon::codegen::{generate, header, header_guard, CodegenOptions};
use tachyon::driver::{analyze_here, Loader, Options};

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) % n as u64) as usize
    }
    fn pick<'t, T>(&mut self, xs: &'t [T]) -> &'t T {
        &xs[self.below(xs.len())]
    }
}

/// Names that mean something in C, C++ or their headers, and plain ones.
const NAMES: &[&str] = &[
    "a",
    "b",
    "x",
    "data",
    "value",
    "len",
    "head",
    "ok",
    "err",
    "int",
    "double",
    "register",
    "union",
    "class",
    "new",
    "delete",
    "this",
    "template",
    "namespace",
    "operator",
    "private",
    "public",
    "virtual",
    "using",
    "try",
    "catch",
    "throw",
    "typename",
    "explicit",
    "friend",
    "and",
    "or",
    "not",
    "xor",
    "compl",
    "bitand",
    "wchar_t",
    "char8_t",
    "nullptr",
    "constexpr",
    "thread_local",
    "typeof",
    "decltype",
    "noexcept",
    "concept",
    "requires",
    "export",
    "asm",
    "linux",
    "unix",
    "NULL",
    "EOF",
    "errno",
    "stdin",
    "INT32_MAX",
    "bool_",
    "_x",
    "x_",
    "ty_x",
    "tyrt",
    "size_t",
    "uint8_t",
    "self_",
    "final",
    "override",
    "main",
    "exp",
    "I",
    "near",
    "far",
    "assert",
    "std",
];
const SCALARS: &[&str] =
    &["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "bool", "f32[m/s]", "i32[ms]", "str"];

/// `n` different names.
fn names(r: &mut Rng, n: usize) -> Vec<&'static str> {
    let mut out: Vec<&str> = Vec::new();
    while out.len() < n {
        let x = *r.pick(NAMES);
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

fn ty(r: &mut Rng, user: &[String], d: u32) -> String {
    if d == 0 || r.below(3) == 0 {
        return if r.below(2) == 0 && !user.is_empty() { r.pick(user).clone() } else { r.pick(SCALARS).to_string() };
    }
    let mut t = ty(r, user, d - 1);
    if t == "str" {
        t = "u8".into(); // not allowed in a container
    }
    match r.below(5) {
        0 => format!("Option<{}>", t),
        1 => format!("Array<{}, {}>", t, 1 + r.below(3)),
        2 => format!("RingBuf<{}, {}>", t, 1 + r.below(3)),
        3 => format!("Result<(), {}>", t),
        _ => format!("Result<{}, {}>", t, if r.below(2) == 0 { "bool".into() } else { t.clone() }),
    }
}

/// The source of a program that exports `n` functions.
fn program(r: &mut Rng, n: usize) -> String {
    let mut src = String::new();
    let mut user: Vec<String> = Vec::new();
    for name in names(r, 5) {
        match r.below(4) {
            0 => {
                let k = 1 + r.below(4);
                writeln!(src, "enum {} {{ {} }}", name, names(r, k).join(", ")).unwrap();
            }
            1 => {
                let s = names(r, 2);
                writeln!(src, "fsm {} initial({1}) {{ state {1} -> {2}; state {2} -> {1}; }}", name, s[0], s[1])
                    .unwrap();
            }
            _ => {
                let k = 1 + r.below(4);
                let fields: Vec<String> = names(r, k)
                    .iter()
                    .map(|f| format!("{}: {}", f, ty(r, &user, 2).replace("str", "u16"))) // `str` is not allowed
                    .collect();
                writeln!(src, "struct {} {{ {} }}", name, fields.join(", ")).unwrap();
            }
        }
        user.push(name.to_string());
    }
    for i in 0..n {
        let k = r.below(4);
        let (mut params, mut args) = (Vec::new(), Vec::new());
        for p in names(r, k) {
            let m = if r.below(2) == 0 { "mut " } else { "" };
            params.push(format!("{}{}: {}", m, p, ty(r, &user, 2)));
            args.push(format!("{}{}", m, p));
        }
        let ret = ty(r, &user, 2);
        writeln!(src, "extern \"C\" fn host_{}({}) -> {};", i, params.join(", "), ret).unwrap();
        writeln!(src, "fn call_{}({}) -> {} {{ return host_{}({}); }}", i, params.join(", "), ret, i, args.join(", "))
            .unwrap();
    }
    src
}

// ------------------------------------------------------- reading the header

enum C {
    /// Members: name, type, array length.
    Struct(Vec<(String, String, Option<usize>)>),
    Enum(Vec<String>),
}

struct Proto {
    name: String,
    ret: String,
    /// Type, by pointer.
    params: Vec<(String, bool)>,
}

/// `const char *s`, `ty_S *p`, `float data[3]` as type, name.
fn split(decl: &str) -> (String, String) {
    let decl = decl.trim();
    let at = decl.rfind([' ', '*']).unwrap() + 1;
    (decl[..at].trim().to_string(), decl[at..].to_string())
}

fn read_header(h: &str) -> (HashMap<String, C>, Vec<Proto>) {
    let (mut types, mut protos) = (HashMap::new(), Vec::new());
    // the client works out its own functions from the ones it calls
    let h = h.split("/* Functions this program expects").next().unwrap();
    let code: String = h.lines().filter(|l| !l.starts_with('#') && !l.starts_with("/*")).collect::<Vec<_>>().join(" ");
    let code = code.replace("extern \"C\" {", "");
    let mut rest = code.trim();
    while !rest.is_empty() && rest != "}" {
        if let Some(body) = rest.strip_prefix("typedef ") {
            let (open, close) = (body.find('{').unwrap(), body.find('}').unwrap());
            let end = body.find(['}']).map(|c| c + body[c..].find(';').unwrap()).unwrap();
            let name = body[close + 1..end].trim().to_string();
            let inner = &body[open + 1..close];
            let c = if body.starts_with("enum") {
                C::Enum(inner.split(',').map(|v| v.split('=').next().unwrap().trim().to_string()).collect())
            } else {
                let member = |m: &str| {
                    let (t, n) = split(m);
                    match n.split_once('[') {
                        Some((n, k)) => (n.to_string(), t, Some(k.trim_end_matches(']').parse().unwrap())),
                        None => (n, t, None),
                    }
                };
                C::Struct(inner.split(';').filter(|m| !m.trim().is_empty()).map(member).collect())
            };
            types.insert(name, c);
            rest = body[end + 1..].trim();
        } else {
            let end = rest.find(';').unwrap();
            let (head, params) = rest[..end].split_once('(').unwrap();
            let (ret, name) = split(head);
            let params = params.trim_end_matches(')');
            let params = if params == "void" { Vec::new() } else { params.split(',').map(|p| split(p).0).collect() };
            let params = params
                .into_iter()
                .map(|t: String| match t.strip_suffix('*') {
                    Some(t) if t.trim() != "const char" => (t.trim().to_string(), true),
                    _ => (t, false),
                })
                .collect();
            protos.push(Proto { name, ret, params });
            rest = rest[end + 1..].trim();
        }
    }
    (types, protos)
}

// -------------------------------------------------------------- the client

/// A random value of C type `t` as an initialiser, and the expressions that
/// must be true of a variable `at` that holds it.
fn value(r: &mut Rng, types: &HashMap<String, C>, t: &str, at: &str, checks: &mut Vec<String>) -> String {
    let scalar = |v: String, checks: &mut Vec<String>| {
        checks.push(format!("{} == {}", at, v));
        v
    };
    match types.get(t) {
        Some(C::Enum(vs)) => scalar(r.pick(vs).clone(), checks),
        Some(C::Struct(ms)) => {
            let mut parts = Vec::new();
            // a ring buffer's position and length stay below its capacity
            let ring = t.starts_with("tyc_RingBuf__").then(|| ms[0].2.unwrap());
            for (name, mt, n) in ms {
                let m = format!("{}.{}", at, name);
                parts.push(match (n, ring) {
                    (Some(n), _) => {
                        let xs: Vec<String> =
                            (0..*n).map(|i| value(r, types, mt, &format!("{}[{}]", m, i), checks)).collect();
                        format!("{{ {} }}", xs.join(", "))
                    }
                    (None, Some(cap)) => {
                        let v = format!("{}u", if name == "head" { r.below(cap) } else { r.below(cap + 1) });
                        checks.push(format!("{} == {}", m, v));
                        v
                    }
                    _ => value(r, types, mt, &m, checks),
                });
            }
            format!("{{ {} }}", parts.join(", "))
        }
        None => match t {
            "bool" => scalar(r.pick(&["true", "false"]).to_string(), checks),
            "int8_t" => scalar(r.pick(&["-128", "127", "5"]).to_string(), checks),
            "int16_t" => scalar(r.pick(&["-32768", "32767", "6"]).to_string(), checks),
            "int32_t" => scalar(r.pick(&["INT32_MIN", "INT32_MAX", "7"]).to_string(), checks),
            "int64_t" => scalar(r.pick(&["INT64_MIN", "INT64_MAX", "8"]).to_string(), checks),
            "uint8_t" => scalar(r.pick(&["0u", "255u"]).to_string(), checks),
            "uint16_t" => scalar(r.pick(&["1u", "65535u"]).to_string(), checks),
            "uint32_t" => scalar(r.pick(&["2u", "UINT32_MAX"]).to_string(), checks),
            "uint64_t" => scalar(r.pick(&["3u", "UINT64_MAX"]).to_string(), checks),
            "float" => scalar(r.pick(&["-0.5f", "16777215.0f", "1.0e-30f"]).to_string(), checks),
            "double" => scalar(r.pick(&["0.1", "-1.0e300"]).to_string(), checks),
            "const char *" => scalar(r.pick(&["text_a", "text_b"]).to_string(), checks),
            _ => panic!("the header uses `{}` but does not declare it", t),
        },
    }
}

fn client(r: &mut Rng, h: &str) -> String {
    let (types, protos) = read_header(h);
    let mut out = String::from(
        "#include \"p.h\"\n#define TY_DECLARE_EXTERNS\n#include \"p.h\"\n#include \"p.h\"\n#include <stdint.h>\n#include <stdio.h>\n
static const char text_a[] = \"a\", text_b[] = \"b\";
static int failed = 0;
static void check(int ok, const char *what) { if (!ok) { failed = 1; printf(\"%s\\n\", what); } }
#ifdef __cplusplus\nextern \"C\" {\n#endif\n",
    );
    let mut main = String::new();
    for p in &protos {
        let i = p.name.strip_prefix("ty_call_").expect("only `call_N` is exported");
        let params: Vec<String> = p
            .params
            .iter()
            .enumerate()
            .map(|(k, (t, m))| format!("{} {}p{}", t, if *m { "*" } else { "" }, k))
            .collect();
        let (mut host, mut before, mut after, mut args) = (String::new(), String::new(), String::new(), Vec::new());
        let expect = |checks: Vec<String>, src: &mut String| {
            for c in checks {
                writeln!(src, "    check({}, \"{}: {}\");", c, p.name, c).unwrap();
            }
        };
        for (k, (t, by_ref)) in p.params.iter().enumerate() {
            let mut checks = Vec::new();
            let at = if *by_ref { format!("(*p{})", k) } else { format!("p{}", k) };
            let v = value(r, &types, t, &at, &mut checks);
            expect(checks, &mut host);
            writeln!(before, "    {} a{} = {};", t, k, v).unwrap();
            if *by_ref {
                let mut checks = Vec::new();
                let v = value(r, &types, t, &format!("a{}", k), &mut checks);
                writeln!(host, "    {{ {} v = {}; *p{} = v; }}", t, v, k).unwrap();
                expect(checks, &mut after);
            }
            args.push(format!("{}a{}", if *by_ref { "&" } else { "" }, k));
        }
        let mut checks = Vec::new();
        let v = value(r, &types, &p.ret, "r", &mut checks);
        expect(checks, &mut after);
        let params = if params.is_empty() { "void".into() } else { params.join(", ") };
        // declared first, as `-Wmissing-prototypes` asks for
        writeln!(out, "{} host_{}({});", p.ret, i, params).unwrap();
        writeln!(out, "{} host_{}({}) {{\n{}    {{ {} r = {}; return r; }}\n}}", p.ret, i, params, host, p.ret, v)
            .unwrap();
        writeln!(main, "  {{\n{}    {} r = {}({});\n{}  }}", before, p.ret, p.name, args.join(", "), after).unwrap();
    }
    write!(out, "#ifdef __cplusplus\n}}\n#endif\nint main(void) {{\n  check(text_a[0] != text_b[0], \"text\");\n{}  return failed;\n}}\n", main).unwrap();
    out
}

fn have(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

fn cc(dir: &Path, args: &[&str]) -> Result<(), String> {
    let out = Command::new(args[0]).args(&args[1..]).current_dir(dir).output().unwrap();
    if out.status.success() {
        Ok(())
    } else {
        Err(format!("{}\n{}", args.join(" "), String::from_utf8_lossy(&out.stderr)))
    }
}

const STRICT: [&str; 4] = ["-Wall", "-Wextra", "-Werror", "-pedantic"];

#[test]
fn c_and_cpp_clients_exchange_every_value() {
    let cases: usize = std::env::var("FFI_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(25);
    let mut clients = vec![("cc", "-std=c11", "c.c"), ("cc", "-std=gnu17", "c.c"), ("cc", "-std=c99", "c.c")];
    for (tool, std) in [("g++", "-std=c++11"), ("g++", "-std=gnu++20"), ("clang++", "-std=c++17")] {
        if have(tool) {
            clients.push((tool, std, "c.cpp"));
        }
    }
    let dir = std::env::temp_dir().join(format!("tachyon-ffi-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for seed in 0..cases {
        let mut r = Rng(seed as u64 ^ 0x0ff1);
        let src = program(&mut r, 6);
        let a = analyze_here("p.ty", &src, &Loader::None, &Options::default());
        assert!(a.ok(), "seed {}: rejected\n{}\n{}", seed, a.file.render_all(&a.diags), src);
        let p = a.program.as_ref().unwrap();
        let h = header(p, &header_guard("p.h"));
        std::fs::write(dir.join("p.c"), generate(p, &CodegenOptions::default())).unwrap();
        std::fs::write(dir.join("p.h"), &h).unwrap();
        let c = client(&mut r, &h);
        std::fs::write(dir.join("c.c"), &c).unwrap();
        std::fs::write(dir.join("c.cpp"), &c).unwrap();
        let check = || -> Result<(), String> {
            let lib = ["cc", "-std=c11", "-O2", "-DTY_HOST", "-c", "p.c", "-o", "p.o"];
            cc(&dir, &[&lib[..], &STRICT].concat())?;
            for (tool, std, file) in &clients {
                cc(&dir, &[&[*tool, *std, "-O1", *file, "p.o", "-lm", "-o", "p"], &STRICT[..]].concat())?;
                let out = Command::new(dir.join("p")).output().unwrap();
                if !out.status.success() {
                    return Err(format!("{} {}: {}\n{}", tool, std, out.status, String::from_utf8_lossy(&out.stdout)));
                }
            }
            Ok(())
        };
        if let Err(e) = check() {
            panic!("seed {}: {}\n{}\n{}\n{}", seed, e, src, h, c);
        }
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// With `TY_DECLARE_EXTERNS`, a definition that differs from the declaration in
/// Tachyon does not compile; without it, nothing notices.
#[test]
fn mismatched_definitions_are_refused() {
    let src = "struct V { x: f32[m], n: i32 }
        struct W { x: f32[m], n: i32 }
        extern \"C\" fn read(ch: u8, gain: f32) -> f32[m];
        extern \"C\" fn write(mut v: V) -> bool;
        extern \"C\" fn stop();
        extern \"C\" fn new(x: i32) -> i32;
        static mut N: i32 = 0;
        fn f() { for i in 0..2 { if i > 0 { critical { N += 1; } } } }";
    let a = analyze_here("p.ty", src, &Loader::None, &Options::default());
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let dir = std::env::temp_dir().join(format!("tachyon-ffi-mismatch-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("p.h"), header(a.program.as_ref().unwrap(), "P_H")).unwrap();
    let right = [
        "float read(uint8_t ch, float gain) { return gain + (float)ch; }",
        "bool write(ty_V *v) { return v->n > 0; }",
        "void stop(void) { }",
        "uint32_t tyrt_irq_save(void) { return 0u; }",
        "void tyrt_irq_restore(uint32_t state) { (void)state; }",
    ];
    let wrong = [
        "double read(uint8_t ch, float gain) { return gain + (float)ch; }",
        "float read(uint8_t ch, double gain) { return (float)gain + (float)ch; }",
        "float read(uint8_t ch, int32_t gain) { return (float)gain + (float)ch; }",
        "float read(uint8_t ch) { return (float)ch; }",
        "float read(float gain, uint8_t ch) { return gain + (float)ch; }",
        "bool write(ty_V v) { return v.n > 0; }",
        "bool write(ty_W *v) { return v->n > 0; }",
        "bool write(const ty_V *v) { return v->n > 0; }",
        "int32_t write(ty_V *v) { return v->n; }",
        "int32_t stop(void) { return 0; }",
        "void stop(int32_t x) { (void)x; }",
        "void tyrt_irq_save(void) { }",
        "void tyrt_irq_restore(uint8_t state) { (void)state; }",
    ];
    let mut builds = vec![("cc", "-std=c11", "c.c")];
    for tool in ["g++", "clang++"] {
        if have(tool) {
            builds.push((tool, "-std=c++11", "c.cpp"));
        }
    }
    let compiles = |(tool, std, file): (&str, &str, &str), def: &str, check: bool| {
        let on = if check { "#define TY_DECLARE_EXTERNS\n" } else { "" };
        // the header may already have been included by another one
        let text = format!("#include \"p.h\"\n{}#include \"p.h\"\nextern \"C\" {{\n{}\n}}\n", on, def);
        let text = if file == "c.c" { text.replace("extern \"C\" {", "").replace("\n}\n", "\n") } else { text };
        std::fs::write(dir.join(file), text).unwrap();
        cc(&dir, &[&[tool, std, "-c", file, "-o", "c.o"], &STRICT[..]].concat())
    };
    for b in builds {
        for def in right {
            compiles(b, def, true).unwrap();
        }
        for def in wrong {
            assert!(compiles(b, def, true).is_err(), "{} accepts {}", b.0, def);
            compiles(b, def, false).unwrap();
        }
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn include_guards_are_identifiers() {
    for (file, guard) in [("api.h", "API_H"), ("1-x.h", "TY_1_X_H"), ("_a.b", "TY__A_B"), ("ü.h", "UFC_H"), ("", "TY_")]
    {
        assert_eq!(header_guard(file), guard);
    }
}

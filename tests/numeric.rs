//! Arithmetic, bit for bit: random expressions over every numeric type are
//! evaluated with Rust's own integers and IEEE floats and by the compiled C.
//!
//! The inputs are the values where implementations go wrong (limits, signed
//! zeros, infinities, NaN, ties). The C is also built the way firmware is, in
//! GNU mode for a CPU with fused multiply-add. `NUMERIC_CASES=N` sets the
//! number of programs.

use std::cell::Cell;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};

mod common;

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

const KINDS: [&str; 10] = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"];
const F32: usize = 8;
const F64: usize = 9;

#[derive(Clone, Copy, Debug)]
enum V {
    I(i128),
    S(f32),
    D(f64),
}

fn range(k: usize) -> (i128, i128) {
    let bits = 8 << (k % 4);
    if k < 4 {
        (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    } else {
        (0, (1 << bits) - 1)
    }
}

fn wrap(v: i128, k: usize) -> i128 {
    match KINDS[k] {
        "i8" => v as i8 as i128,
        "i16" => v as i16 as i128,
        "i32" => v as i32 as i128,
        "i64" => v as i64 as i128,
        "u8" => v as u8 as i128,
        "u16" => v as u16 as i128,
        "u32" => v as u32 as i128,
        _ => v as u64 as i128,
    }
}

/// `x as K`: integers wrap, floats saturate and NaN becomes 0.
fn cast(v: V, k: usize) -> V {
    let sat = |x: f64| {
        let (lo, hi) = range(k);
        if x.is_nan() {
            0
        } else if x <= lo as f64 {
            lo
        } else if x >= hi as f64 {
            hi
        } else {
            x as i128
        }
    };
    match (v, k) {
        (V::I(i), F32) => V::S(i as f32),
        (V::I(i), F64) => V::D(i as f64),
        (V::I(i), _) => V::I(wrap(i, k)),
        (V::S(x), F32) => V::S(x),
        (V::S(x), F64) => V::D(x as f64),
        (V::S(x), _) => V::I(sat(x as f64)),
        (V::D(x), F32) => V::S(x as f32),
        (V::D(x), F64) => V::D(x),
        (V::D(x), _) => V::I(sat(x)),
    }
}

thread_local! {
    /// Set when an evaluation meets a sum that `misrounded` describes.
    static LIBGCC_MISROUNDS: Cell<bool> = const { Cell::new(false) };
}

/// Sums that libgcc's software `double` for Cortex-M3/M4 (GCC 13) gets wrong by
/// one unit in the last place: a power of two and a value of the other sign
/// whose exponent is 33 smaller.
fn misrounded(x: f64, y: f64) -> bool {
    let exp = |x: f64| (x.to_bits() >> 52 & 0x7ff) as i32;
    let one = |x: f64, y: f64| x.to_bits() << 12 == 0 && exp(x) - exp(y) == 33;
    x.is_sign_negative() != y.is_sign_negative() && (one(x, y) || one(y, x))
}

fn arith(op: &str, a: V, b: V, k: usize) -> V {
    macro_rules! float {
        ($x:expr, $y:expr) => {
            match op {
                "+" => $x + $y,
                "-" => $x - $y,
                "*" => $x * $y,
                "/" => $x / $y,
                _ => $x % $y,
            }
        };
    }
    match (a, b) {
        (V::S(x), V::S(y)) => V::S(float!(x, y)),
        (V::D(x), V::D(y)) => {
            if op == "+" && misrounded(x, y) || op == "-" && misrounded(x, -y) {
                LIBGCC_MISROUNDS.set(true);
            }
            V::D(float!(x, y))
        }
        (V::I(x), V::I(y)) => {
            let shift = (y & (8 * (1 << (k % 4)) - 1)) as u32;
            V::I(wrap(
                match op {
                    "+" => x + y,
                    "-" => x - y,
                    // the low 64 bits are all that a product of two u64 needs
                    "*" => x.wrapping_mul(y),
                    "/" => x.checked_div(y).unwrap_or(0),
                    "%" => x.checked_rem(y).unwrap_or(0),
                    "&" => x & y,
                    "|" => x | y,
                    "^" => x ^ y,
                    "<<" => x << shift,
                    _ => x >> shift,
                },
                k,
            ))
        }
        _ => unreachable!(),
    }
}

fn cmp(op: &str, a: V, b: V) -> bool {
    macro_rules! go {
        ($x:expr, $y:expr) => {
            match op {
                "==" => $x == $y,
                "!=" => $x != $y,
                "<" => $x < $y,
                "<=" => $x <= $y,
                ">" => $x > $y,
                _ => $x >= $y,
            }
        };
    }
    match (a, b) {
        (V::S(x), V::S(y)) => go!(x, y),
        (V::D(x), V::D(y)) => go!(x, y),
        (V::I(x), V::I(y)) => go!(x, y),
        _ => unreachable!(),
    }
}

/// `a < b ? a : b`, and so on: the wording of SPEC §4.1.
fn least(a: V, b: V) -> V {
    if cmp("<", a, b) {
        a
    } else {
        b
    }
}
fn most(a: V, b: V) -> V {
    if cmp(">", a, b) {
        a
    } else {
        b
    }
}

/// Units with the power of ten that turns one into its base unit.
const UNITS: [&[(&str, i32)]; 4] = [
    &[("um", -6), ("mm", -3), ("cm", -2), ("m", 0), ("km", 3)],
    &[("us^3", -18), ("ms^3", -9), ("s^3", 0)],
    &[("Pa", 0), ("hPa", 2), ("kPa", 3)],
    &[("mm^3/km^2", -15), ("m", 0), ("km^3/um^2", 21)],
];

/// An expression of type `k` over the parameters `p0..`, and its value.
fn expr(r: &mut Rng, k: usize, d: u32, env: &[(usize, Vec<V>)]) -> (String, Vec<V>) {
    if d == 0 {
        let at: Vec<usize> = (0..env.len()).filter(|i| env[*i].0 == k).collect();
        if !at.is_empty() && r.below(4) > 0 {
            let i = *r.pick(&at);
            return (format!("p{}", i), env[i].1.clone());
        }
        let n = env[0].1.len();
        if k >= F32 {
            let (t, x) = *r.pick(&[
                ("0.0", 0.0),
                ("1.5", 1.5),
                ("0.1", 0.1),
                ("3.0", 3.0),
                ("1e10", 1e10),
                ("16777217.0", 16777217.0),
            ]);
            return (format!("({} as {})", t, KINDS[k]), vec![cast(V::D(x), k); n]);
        }
        let i = [0, 1, 2, 7, 100][r.below(5)];
        return (format!("({} as {})", i, KINDS[k]), vec![V::I(i); n]);
    }
    let two = |r: &mut Rng, k: usize| (expr(r, k, d - 1, env), expr(r, k, d - 1, env));
    let zip = |a: &[V], b: &[V], f: &dyn Fn(V, V) -> V| a.iter().zip(b).map(|(a, b)| f(*a, *b)).collect::<Vec<V>>();
    let float = k >= F32;
    match r.below(16) {
        0..=2 => {
            let from = r.below(10);
            let (s, v) = expr(r, from, d - 1, env);
            (format!("({} as {})", s, KINDS[k]), v.iter().map(|v| cast(*v, k)).collect())
        }
        3 if k < 4 || float => {
            let (s, v) = expr(r, k, d - 1, env);
            let neg = |v: V| match v {
                V::S(x) => V::S(-x),
                V::D(x) => V::D(-x),
                V::I(i) => V::I(wrap(-i, k)),
            };
            (format!("(-{})", s), v.into_iter().map(neg).collect())
        }
        4 => {
            let (s, v) = expr(r, k, d - 1, env);
            let abs = |v: V| match v {
                V::S(x) => V::S(x.abs()),
                V::D(x) => V::D(x.abs()),
                V::I(i) => V::I(wrap(i.abs(), k)),
            };
            (format!("abs({})", s), v.into_iter().map(abs).collect())
        }
        5 if float => {
            let (s, v) = expr(r, k, d - 1, env);
            let sqrt = |v: V| match v {
                V::S(x) => V::S(x.sqrt()),
                V::D(x) => V::D(x.sqrt()),
                V::I(_) => unreachable!(),
            };
            (format!("sqrt({})", s), v.into_iter().map(sqrt).collect())
        }
        6 => {
            let ((a, x), (b, y)) = two(r, k);
            if r.below(2) == 0 {
                (format!("min({}, {})", a, b), zip(&x, &y, &least))
            } else {
                (format!("max({}, {})", a, b), zip(&x, &y, &most))
            }
        }
        7 => {
            let ((x, vx), (lo, vl)) = two(r, k);
            let (hi, vh) = expr(r, k, 0, env);
            let v = (0..vx.len())
                .map(|i| if cmp("<", vx[i], vl[i]) { vl[i] } else { least_of_high(vx[i], vh[i]) })
                .collect();
            (format!("clamp({}, {}, {})", x, lo, hi), v)
        }
        8 => {
            let of = r.below(10);
            let ((a, x), (b, y)) = two(r, of);
            let ((t, vt), (e, ve)) = two(r, k);
            let op = *r.pick(&["==", "!=", "<", "<=", ">", ">="]);
            let v = (0..x.len()).map(|i| if cmp(op, x[i], y[i]) { vt[i] } else { ve[i] }).collect();
            (format!("(if {} {} {} {{ {} }} else {{ {} }})", a, op, b, t, e), v)
        }
        // a change of unit is one multiplication by the exact factor
        9 | 10 if float => {
            let (s, v) = expr(r, k, d - 1, env);
            let us = *r.pick(&UNITS);
            let ((a, ea), (b, eb)) = (*r.pick(us), *r.pick(us));
            let f: f64 = format!("1e{}", ea - eb).parse().unwrap();
            let v = v.iter().map(|v| if ea == eb { *v } else { arith("*", *v, cast(V::D(f), k), k) }).collect();
            (format!("({} * 1.0[{}]).to[{}]().value()", s, a, b), v)
        }
        9 if k == 2 || k == 3 => {
            let (s, v) = expr(r, k, d - 1, env);
            let (a, b, f) = *r.pick(&[("km", "mm", 1_000_000), ("h", "s", 3600), ("m", "cm", 100), ("m", "m", 1)]);
            (format!("({} * 1[{}]).to[{}]().value()", s, a, b), v.iter().map(|v| arith("*", *v, V::I(f), k)).collect())
        }
        11 if float => {
            // the mean of a full ring buffer, oldest first
            let xs: Vec<_> = (0..4).map(|_| expr(r, k, d - 1, env)).collect();
            let v = (0..xs[0].1.len())
                .map(|i| {
                    let zero = cast(V::I(0), k);
                    let sum = xs[1..].iter().fold(zero, |acc, x| arith("+", acc, x.1[i], k));
                    arith("/", sum, cast(V::I(3), k), k)
                })
                .collect();
            let s: Vec<&str> = xs.iter().map(|x| x.0.as_str()).collect();
            (format!("mean_{}({})", KINDS[k], s.join(", ")), v)
        }
        12 | 13 if !float => {
            let ((a, x), (b, y)) = two(r, k);
            let op = *r.pick(&["&", "|", "^", "<<", ">>"]);
            (format!("({} {} {})", a, op, b), zip(&x, &y, &|a, b| arith(op, a, b, k)))
        }
        12 | 13 => {
            // what a compiler may want to fuse into one rounding step
            let ((a, x), (b, y)) = two(r, k);
            let (c, z) = expr(r, k, d - 1, env);
            let op = *r.pick(&["+", "-"]);
            let xy = zip(&x, &y, &|a, b| arith("*", a, b, k));
            if r.below(2) == 0 {
                (format!("({} * {} {} {})", a, b, op, c), zip(&xy, &z, &|a, b| arith(op, a, b, k)))
            } else {
                (format!("({} {} {} * {})", c, op, a, b), zip(&z, &xy, &|a, b| arith(op, a, b, k)))
            }
        }
        _ => {
            let ((a, x), (b, y)) = two(r, k);
            let op = *r.pick(&["+", "-", "*", "/", "%", "+", "*"]);
            (format!("({} {} {})", a, op, b), zip(&x, &y, &|a, b| arith(op, a, b, k)))
        }
    }
}

/// The upper half of `clamp`: `x > hi ? hi : x`.
fn least_of_high(x: V, hi: V) -> V {
    if cmp(">", x, hi) {
        hi
    } else {
        x
    }
}

fn input(r: &mut Rng, k: usize) -> V {
    if k < F32 {
        let (lo, hi) = range(k);
        let any = lo + (((r.below(1 << 30) as i128) << 34 | r.below(1 << 30) as i128) % (hi - lo + 1));
        return V::I(*r.pick(&[lo, lo + 1, hi, hi - 1, 0, 1, hi / 2 + 1, any, any]));
    }
    let any = (r.below(1 << 30) as f64 / 1024.0 - 5e5) * 10f64.powi(r.below(21) as i32 - 10);
    let x = *r.pick(&[
        0.0,
        -0.0,
        1.0,
        -1.0,
        0.5,
        2.5,
        -3.5,
        0.1,
        16777217.0,
        2147483647.5,
        -2147483648.0,
        4294967296.0,
        9.3e18,
        -9.3e18,
        1.9e19,
        3.4e38,
        1e-45,
        1e300,
        5e-324,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        any,
        any,
        any,
        any,
    ]);
    cast(V::D(x), k)
}

/// The bits of a value; every NaN counts as the same one.
fn bits(v: V) -> String {
    match v {
        V::I(i) => format!("{:016x}", i as u64),
        V::S(x) if x.is_nan() => "nan".into(),
        V::D(x) if x.is_nan() => "nan".into(),
        V::S(x) => format!("{:016x}", x.to_bits()),
        V::D(x) => format!("{:016x}", x.to_bits()),
    }
}

fn c_value(v: V) -> String {
    match v {
        V::I(i) if i < 0 => format!("(-{}LL - 1)", -(i + 1)),
        V::I(i) => format!("{}ULL", i),
        V::S(x) => format!("s(0x{:x}u)", x.to_bits()),
        V::D(x) => format!("d(0x{:x}ull)", x.to_bits()),
    }
}

const C_HEAD: &str = r#"
#include <string.h>
float s(uint32_t b) { float x; memcpy(&x, &b, 4); return x; }
double d(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }
static void hex(uint64_t v) {
    char b[18];
    for (int i = 0; i < 16; i++) b[i] = "0123456789abcdef"[(v >> (60 - 4 * i)) & 15];
    b[16] = '\n';
    b[17] = 0;
    put(b);
}
void out_f32(float x) { uint32_t b; memcpy(&b, &x, 4); if (x != x) put("nan\n"); else hex(b); }
void out_f64(double x) { uint64_t b; memcpy(&b, &x, 8); if (x != x) put("nan\n"); else hex(b); }
void out_i(int64_t x) { hex((uint64_t)x); }
void out_u(uint64_t x) { hex(x); }
"#;
const HOST_PUT: &str = "#include <stdio.h>\nstatic void put(const char *s) { fputs(s, stdout); }\n";

/// Tachyon source, a C caller that prints every result's bits, the answers.
fn program(seed: u64) -> (String, String, Answers) {
    let r = &mut Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let (mut src, mut c, mut want) = (String::new(), String::from(C_HEAD), Vec::new());
    for k in ["f32", "f64"] {
        writeln!(
            src,
            "fn mean_{k}(a: {k}, b: {k}, c: {k}, d: {k}) -> {k} {{\n    let mut r: RingBuf<{k}, 3> = RingBuf::new();\n    \
             r.push(a); r.push(b); r.push(c); r.push(d);\n    return r.average().unwrap_or(0.0);\n}}"
        )
        .unwrap();
    }
    let mut calls = String::new();
    for f in 0..16 {
        let k = r.below(10);
        let mut env: Vec<(usize, Vec<V>)> = Vec::new();
        for i in 0..4 {
            let k = if i == 0 { k } else { r.below(10) };
            env.push((k, (0..12).map(|_| input(r, k)).collect()));
        }
        LIBGCC_MISROUNDS.set(false);
        let (x, vs) = expr(r, k, 3, &env);
        let host_only = LIBGCC_MISROUNDS.get();
        let ps: Vec<String> = env.iter().enumerate().map(|(i, p)| format!("p{}: {}", i, KINDS[p.0])).collect();
        writeln!(src, "fn f{}({}) -> {} {{\n    return {};\n}}", f, ps.join(", "), KINDS[k], x).unwrap();
        for (i, v) in vs.iter().enumerate() {
            let args: Vec<String> = env.iter().map(|p| c_value(p.1[i])).collect();
            let out = ["out_i", "out_u", "out_f32", "out_f64"][if k < F32 { k / 4 } else { k - 6 }];
            writeln!(calls, "    {}(ty_f{}({}));", out, f, args.join(", ")).unwrap();
            let ins: Vec<V> = env.iter().map(|p| p.1[i]).collect();
            let what = format!("f{} {:?}\n    {} = {:?}", f, ins, x, v);
            want.push(Answer { bits: bits(*v), what, host_only });
        }
    }
    writeln!(c, "int main(void) {{\n{}    return 0;\n}}", calls).unwrap();
    (src, c, want)
}

fn builds() -> Vec<(&'static str, Vec<&'static str>)> {
    let mut b = vec![
        ("cc", vec!["-std=c11", "-O2"]),
        ("cc", vec!["-std=c11", "-O1", "-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all"]),
    ];
    let clang = Command::new("clang").arg("--version").output().is_ok_and(|o| o.status.success());
    if clang {
        b.push(("clang", vec!["-std=c11", "-O2"]));
    }
    #[cfg(target_arch = "x86_64")]
    if std::is_x86_feature_detected!("fma") {
        b.push(("cc", vec!["-O2", "-mfma"]));
        if clang {
            b.push(("clang", vec!["-O2", "-mfma"]));
        }
    }
    b
}

struct Answer {
    bits: String,
    /// What was computed, for the report.
    what: String,
    /// Not checked on Cortex-M, see `misrounded`.
    host_only: bool,
}
type Answers = Vec<Answer>;

/// Generated C, a C caller that prints every result's bits, the answers.
fn case(seed: u64) -> Result<(String, String, Answers), String> {
    let (src, main, want) = program(seed);
    let a = analyze("n.ty", &src, &Options::default());
    if !a.ok() {
        return Err(format!("rejected\n{}", a.file.render_all(&a.diags)));
    }
    Ok((generate(a.program.as_ref().unwrap(), &CodegenOptions { emit_main: false }), main, want))
}

fn compare(got: &str, want: &Answers, arm: bool) -> Result<(), String> {
    let n = got.lines().count();
    if n != want.len() {
        return Err(format!("{} results, want {}", n, want.len()));
    }
    match got.lines().zip(want).find(|(g, w)| *g != w.bits && !(arm && w.host_only)) {
        Some((g, w)) => Err(format!("got {}, want {} for {}", g, w.bits, w.what)),
        None => Ok(()),
    }
}

fn on_host(dir: &Path, seed: u64) -> Result<(), String> {
    let (c, main, want) = case(seed)?;
    std::fs::write(dir.join("n.c"), c.clone() + HOST_PUT + &main).unwrap();
    for (cc, flags) in builds() {
        let exe = dir.join("n");
        let out = Command::new(cc)
            .args(["-pedantic", "-Wall", "-Wextra", "-Werror", "-Wno-type-limits", "-Wno-tautological-compare"])
            .args(&flags)
            .arg(dir.join("n.c"))
            .args(["-lm", "-o"])
            .arg(&exe)
            .output()
            .unwrap();
        let err = |what: String| format!("{} {}: {}", cc, flags.join(" "), what);
        if !out.status.success() {
            return Err(err(format!("does not compile:\n{}\n{}", String::from_utf8_lossy(&out.stderr), c)));
        }
        let out = Command::new(&exe).output().unwrap();
        if !out.status.success() {
            return Err(err(format!("{}\n{}", out.status, String::from_utf8_lossy(&out.stderr))));
        }
        compare(&String::from_utf8(out.stdout).unwrap(), &want, false).map_err(err)?;
    }
    Ok(())
}

fn on_cortex_m(dir: &Path, seed: u64) -> Result<(), String> {
    let (c, main, want) = case(seed)?;
    // the way firmware is usually built: GNU mode, fused multiply-add allowed
    let opt = ["-O2", "-Os", "-O1", "-O3"][seed as usize % 4];
    let got = common::run_on_cortex_m(dir, &(c + common::CORTEX_M_RUNTIME + &main), &["-std=gnu11", opt, "-w"], &[]);
    compare(&got, &want, true).map_err(|e| format!("cortex-m4 {}: {}", opt, e))
}

/// Checks programs `0..n` on four threads.
fn check_all(what: &str, default: u64, check: fn(&Path, u64) -> Result<(), String>) {
    let n: u64 = std::env::var("NUMERIC_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(default);
    let failures: Vec<String> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4)
            .map(|w| {
                sc.spawn(move || {
                    let dir = std::env::temp_dir().join(format!("tachyon-{}-{}-{}", what, std::process::id(), w));
                    std::fs::create_dir_all(&dir).unwrap();
                    let bad: Vec<String> = (w..n)
                        .step_by(4)
                        .filter_map(|s| check(&dir, s).err().map(|e| format!("seed {}: {}", s, e)))
                        .collect();
                    let _ = std::fs::remove_dir_all(&dir);
                    bad
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    assert!(failures.is_empty(), "{} of {} programs failed:\n{}", failures.len(), n, failures.join("\n\n"));
}

#[test]
fn arithmetic_matches_ieee_bit_for_bit() {
    check_all("numeric", 40, on_host);
}

#[test]
fn arithmetic_on_cortex_m_matches_ieee_bit_for_bit() {
    if common::cortex_m_tools() {
        check_all("numeric-arm", 40, on_cortex_m);
    }
}

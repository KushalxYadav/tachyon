//! Randomised check of the static stack and execution-time bounds against
//! measurements.
//!
//! Random real-time programs (aggregates, calls, trusted externs, ring
//! buffers, software `f64`, libm) are compiled to C and run on
//!
//! * an emulated Cortex-M4F (`arm-none-eabi-gcc`, newlib, QEMU): executed
//!   instructions must not exceed the WCET estimate, which counts at least one
//!   cycle per instruction, and the deepest stack write must not exceed the
//!   proven stack bound;
//! * the host: stack depth only.
//!
//! The Cortex-M half is skipped when the toolchain is not installed, unless
//! `REQUIRE_ARM=1`. `TARGET_CASES=N` sets the number of random functions.

use std::path::Path;
use std::process::Command;

use tachyon::codegen::{generate, CodegenOptions};
use tachyon::driver::{analyze, Options};
use tachyon::hir::Target;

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

// ------------------------------------------------------------ generator

#[derive(Clone, Copy, PartialEq, Debug)]
enum T {
    I32,
    U8,
    I64,
    F32,
    F64,
    S(usize),
    Arr(usize),
    Opt(usize),
    Ring,
}
use T::*;

const NUMS: [T; 5] = [I32, U8, I64, F32, F64];
/// Array and option payload types by index.
const ARRS: [(T, usize); 4] = [(F32, 8), (F64, 20), (I32, 64), (S(0), 3)];
const OPTS: [T; 3] = [F32, S(0), F64];

const PRELUDE: &str = "
struct S0 { a: f32, b: Array<f32, 8>, c: i32 }
struct S1 { x: i64, y: Array<f64, 20>, z: u8 }
struct S2 { p: S0, q: Array<i32, 64>, r: S0 }
@realtime @stack_max(64) @wcet_max(80) extern \"C\" fn ext_num(x: f32) -> f32;
@realtime @stack_max(64) @wcet_max(80) extern \"C\" fn ext_s0(s: S0, k: i32) -> f32;
@realtime @stack_max(64) @wcet_max(80) extern \"C\" fn ext_s2(a: f64, s: S2) -> i32;
@realtime @stack_max(64) @wcet_max(80) extern \"C\" fn ext_many(a: f64, b: f64, c: i32, d: i64, e: f64, f: i32, g: f64, h: f64, i: f64, j: f64, k: f64, l: f64) -> i64;
@realtime @stack_max(64) @wcet_max(400) extern \"C\" fn ext_make(k: i32) -> S1;
";

const EXTERNS: &str = "
#define EXT __attribute__((noinline, noclone))
EXT float ext_num(float x) { return x + 1.0f; }
EXT float ext_s0(ty_S0 s, int32_t k) { return s.a + s.b.data[k & 7]; }
EXT int32_t ext_s2(double a, ty_S2 s) { (void)a; return s.q.data[3] + s.r.c; }
EXT int64_t ext_many(double a, double b, int32_t c, int64_t d, double e, int32_t f, double g, double h, double i,
                 double j, double k, double l) {
    (void)a; (void)b; (void)e; (void)g; (void)h; (void)i; (void)j; (void)k; (void)l; return c + d + f; }
EXT ty_S1 ext_make(int32_t k) { ty_S1 s = {0}; s.x = k; return s; }
";

fn name(t: T) -> String {
    match t {
        I32 => "i32".into(),
        U8 => "u8".into(),
        I64 => "i64".into(),
        F32 => "f32".into(),
        F64 => "f64".into(),
        S(i) => format!("S{}", i),
        Arr(i) => format!("Array<{}, {}>", name(ARRS[i].0), ARRS[i].1),
        Opt(i) => format!("Option<{}>", name(OPTS[i])),
        Ring => "RingBuf<f32, 8>".into(),
    }
}

/// Fields and elements of `t`: (type, place suffix).
fn parts(r: &mut Rng, t: T, idx: Option<&str>) -> Vec<(T, String)> {
    match t {
        S(0) => vec![(F32, ".a".into()), (Arr(0), ".b".into()), (I32, ".c".into())],
        S(1) => vec![(I64, ".x".into()), (Arr(1), ".y".into()), (U8, ".z".into())],
        S(_) => vec![(S(0), ".p".into()), (Arr(2), ".q".into()), (S(0), ".r".into())],
        Arr(i) => {
            let n = ARRS[i].1;
            let ix = match idx {
                Some(v) if r.below(2) == 0 => format!("[{} % {}]", v, n),
                _ => format!("[{}]", r.below(n)),
            };
            vec![(ARRS[i].0, ix)]
        }
        _ => Vec::new(),
    }
}

#[derive(Clone)]
struct Var {
    name: String,
    ty: T,
    mutable: bool,
}

#[derive(Clone)]
struct Func {
    params: Vec<(T, bool)>,
    ret: T,
}

struct Gen<'r> {
    r: &'r mut Rng,
    vars: Vec<Var>,
    loops: Vec<String>,
    fns: Vec<Func>,
    fresh: usize,
}

impl Gen<'_> {
    fn new_name(&mut self) -> String {
        self.fresh += 1;
        format!("v{}", self.fresh)
    }

    /// Every place of type `t` that can be named.
    fn places(&mut self, t: T, mutable: bool) -> Vec<String> {
        let mut out = Vec::new();
        let mut work: Vec<(T, String, u32)> =
            self.vars.iter().filter(|v| v.mutable || !mutable).map(|v| (v.ty, v.name.clone(), 0)).collect();
        while let Some((ty, path, d)) = work.pop() {
            if ty == t {
                out.push(path.clone());
            }
            if d < 4 {
                let idx = self.loops.last().cloned();
                for (pt, s) in parts(self.r, ty, idx.as_deref()) {
                    work.push((pt, format!("{}{}", path, s), d + 1));
                }
            }
        }
        out
    }

    fn lit(&mut self, t: T) -> String {
        match t {
            I32 | I64 => format!("({} as {})", self.r.below(2000) as i32 - 900, name(t)),
            U8 => format!("({} as u8)", self.r.below(200)),
            F32 | F64 => {
                let v = *self.r.pick(&["0.5", "1.25", "3.0", "1000000.0", "0.001", "7.5", "1.0e30"]);
                format!("({} as {})", v, name(t))
            }
            _ => unreachable!(),
        }
    }

    fn cond(&mut self, d: u32) -> String {
        let t = *self.r.pick(&NUMS);
        let op = *self.r.pick(&["<", ">", "<=", "==", "!="]);
        let c = format!("({} {} {})", self.expr(t, d), op, self.expr(t, d));
        match self.r.below(4) {
            0 => format!("({} && {})", c, self.simple_cond()),
            1 => format!("({} || {})", self.simple_cond(), c),
            _ => c,
        }
    }

    fn simple_cond(&mut self) -> String {
        let t = *self.r.pick(&NUMS);
        format!("({} < {})", self.expr(t, 0), self.expr(t, 0))
    }

    /// A call of an earlier function returning `t`.
    fn call(&mut self, t: T, d: u32) -> Option<String> {
        let fits: Vec<usize> = (0..self.fns.len()).filter(|&i| self.fns[i].ret == t).collect();
        if fits.is_empty() {
            return None;
        }
        let id = *self.r.pick(&fits);
        let f = self.fns[id].clone();
        let mut used: Vec<String> = Vec::new();
        let mut args = Vec::new();
        for (pt, by_ref) in f.params {
            if by_ref {
                let v = self
                    .vars
                    .iter()
                    .find(|v| v.mutable && v.ty == pt && !used.contains(&v.name))
                    .map(|v| v.name.clone())?;
                args.push(format!("mut {}", v));
                used.push(v);
            } else if used.is_empty() && !f_has_ref(&self.fns[id]) {
                args.push(self.expr(pt, d.saturating_sub(1)));
            } else {
                if !NUMS.contains(&pt) {
                    return None;
                }
                args.push(self.lit(pt));
            }
        }
        Some(format!("f{}({})", id, args.join(", ")))
    }

    fn expr(&mut self, t: T, d: u32) -> String {
        let ps = self.places(t, false);
        if d == 0 || self.r.below(5) == 0 {
            if !ps.is_empty() && self.r.below(5) > 0 {
                return self.r.pick(&ps).clone();
            }
            if NUMS.contains(&t) {
                return self.lit(t);
            }
        }
        if d > 0 && self.r.below(4) == 0 {
            if let Some(c) = self.call(t, d) {
                return c;
            }
        }
        if d > 0 && self.r.below(9) == 0 {
            let (c, a, b) = (self.cond(d - 1), self.expr(t, d - 1), self.expr(t, d - 1));
            return format!("(if {} {{ {} }} else {{ {} }})", c, a, b);
        }
        let e = d.saturating_sub(1);
        match t {
            I32 | U8 | I64 => match self.r.below(9) {
                0 => {
                    let f = *self.r.pick(&NUMS);
                    let x = if f == t { self.lit(f) } else { self.expr(f, e) };
                    format!("({} as {})", x, name(t))
                }
                1 if t == I32 => format!("ext_s2({}, {})", self.expr(F64, 0), self.expr(S(2), e)),
                1 if t == I64 => {
                    let a: Vec<String> = [F64, F64, I32, I64, F64, I32, F64, F64, F64, F64, F64, F64]
                        .iter()
                        .map(|t| self.expr(*t, 0))
                        .collect();
                    format!("ext_many({})", a.join(", "))
                }
                2 => format!("min({}, {})", self.expr(t, e), self.expr(t, e)),
                3 => format!("clamp({}, {}, {})", self.expr(t, e), self.expr(t, 0), self.expr(t, 0)),
                _ => {
                    let op = *self.r.pick(&["+", "-", "*", "/", "%", "&", "^"]);
                    format!("({} {} {})", self.expr(t, e), op, self.expr(t, e))
                }
            },
            F32 | F64 => match self.r.below(14) {
                0 => {
                    let f = *self.r.pick(&NUMS);
                    let x = if f == t { self.lit(f) } else { self.expr(f, e) };
                    format!("({} as {})", x, name(t))
                }
                1 => format!("{}({} * 1.0[rad])", *self.r.pick(&["sin", "cos", "tan"]), self.expr(t, e)),
                2 => format!("(atan2({}, {}) / 1.0[rad])", self.expr(t, e), self.expr(t, e)),
                3 => format!("sqrt({})", self.expr(t, e)),
                4 => format!("({} % {})", self.expr(t, e), self.expr(t, e)),
                5 => format!("max({}, {})", self.expr(t, e), self.expr(t, e)),
                6 => format!("abs({})", self.expr(t, e)),
                7 if t == F32 => format!("ext_s0({}, {})", self.expr(S(0), e), self.expr(I32, 0)),
                8 if t == F32 => format!("ext_num({})", self.expr(F32, e)),
                9 => {
                    let o = if t == F32 { Opt(0) } else { Opt(2) };
                    format!("{}.unwrap_or({})", self.expr(o, e), self.expr(t, 0))
                }
                _ => {
                    let op = *self.r.pick(&["+", "-", "*", "/"]);
                    format!("({} {} {})", self.expr(t, e), op, self.expr(t, e))
                }
            },
            S(0) if d > 0 && self.r.below(3) == 0 => {
                format!("{}.unwrap_or({})", self.expr(Opt(1), e), self.expr(S(0), e))
            }
            S(0) => {
                format!("S0 {{ a: {}, b: {}, c: {} }}", self.expr(F32, e), self.expr(Arr(0), e), self.expr(I32, e))
            }
            S(1) if d > 0 && self.r.below(2) == 0 => format!("ext_make({})", self.expr(I32, e)),
            S(1) => {
                format!("S1 {{ x: {}, y: {}, z: {} }}", self.expr(I64, e), self.expr(Arr(1), e), self.expr(U8, 0))
            }
            S(_) => {
                format!("S2 {{ p: {}, q: {}, r: {} }}", self.expr(S(0), e), self.expr(Arr(2), e), self.expr(S(0), e))
            }
            Arr(i) => format!("[{}; {}]", self.expr(ARRS[i].0, e), ARRS[i].1),
            Opt(i) => {
                let arr = ARRS.iter().position(|a| a.0 == OPTS[i]).unwrap();
                let ps = self.places(Arr(arr), false);
                let rings = self.places(Ring, false);
                match self.r.below(4) {
                    0 if i == 0 && !rings.is_empty() => {
                        let g = self.r.pick(&rings).clone();
                        let m = *self.r.pick(&["average()", "latest()", "get(3)"]);
                        format!("{}.{}", g, m)
                    }
                    1 | 2 if !ps.is_empty() => {
                        format!("{}.get({} as i64)", self.r.pick(&ps).clone(), self.expr(I32, 0))
                    }
                    _ => format!("Some({})", self.expr(OPTS[i], e)),
                }
            }
            Ring => "RingBuf::new()".into(),
        }
    }

    fn any(&mut self) -> T {
        match self.r.below(12) {
            0 => S(0),
            1 => S(1),
            2 => S(2),
            3 => Arr(self.r.below(ARRS.len())),
            4 => Opt(self.r.below(OPTS.len())),
            5 => Ring,
            _ => *self.r.pick(&NUMS),
        }
    }

    fn block(&mut self, d: u32) -> String {
        let depth = self.vars.len();
        let mut s = String::new();
        for _ in 0..1 + self.r.below(3) {
            s.push_str(&self.stmt(d));
        }
        self.vars.truncate(depth);
        s
    }

    fn stmt(&mut self, d: u32) -> String {
        match self.r.below(if d == 0 { 7 } else { 12 }) {
            0..=2 => {
                let t = self.any();
                let e = self.expr(t, 2);
                let (n, m) = (self.new_name(), t == Ring || self.r.below(2) == 0);
                self.vars.push(Var { name: n.clone(), ty: t, mutable: m });
                format!("let {}{}: {} = {};\n", if m { "mut " } else { "" }, n, name(t), e)
            }
            3..=5 => {
                let t = self.any();
                let ps = self.places(t, true);
                if ps.is_empty() {
                    return String::new();
                }
                let p = self.r.pick(&ps).clone();
                match t {
                    // evaluated first: the arguments may not overlap the receiver
                    Ring => {
                        let (v, n) = (self.expr(F32, 1), self.new_name());
                        format!("let {n} = {v};\n{p}.push({n});\n")
                    }
                    Arr(i) if self.r.below(2) == 0 => {
                        let (v, n, k) = (self.expr(ARRS[i].0, 1), self.new_name(), self.new_name());
                        let at = self.expr(I32, 0);
                        format!("let {n} = {v};\nlet {k} = {at} as i64;\n{p}.set({k}, {n});\n")
                    }
                    _ => format!("{} = {};\n", p, self.expr(t, 2)),
                }
            }
            6 => format!("trace(\"t\", {});\n", self.expr(F32, 1)),
            7 | 8 => {
                let (c, a) = (self.cond(1), self.block(d - 1));
                if self.r.below(2) == 0 {
                    return format!("if {} {{\n{}}}\n", c, a);
                }
                format!("if {} {{\n{}}} else {{\n{}}}\n", c, a, self.block(d - 1))
            }
            9 | 10 => {
                let i = self.new_name();
                self.loops.push(i.clone());
                let n = 1 + self.r.below(5);
                let b = self.block(d - 1);
                self.loops.pop();
                format!("for {} in 0..{} {{\n{}}}\n", i, n, b)
            }
            _ => {
                let i = self.r.below(OPTS.len());
                let (o, n) = (self.expr(Opt(i), 1), self.new_name());
                self.vars.push(Var { name: n.clone(), ty: OPTS[i], mutable: false });
                let a = self.block(d - 1);
                self.vars.pop();
                format!("match {} {{ Some({}) => {{\n{}}} None => {{\n{}}} }}\n", o, n, a, self.block(d - 1))
            }
        }
    }

    fn func(&mut self) -> String {
        self.vars.clear();
        let id = self.fns.len();
        let mut params = Vec::new();
        let mut ps = Vec::new();
        for k in 0..1 + self.r.below(4) {
            let (t, by_ref) = match self.r.below(6) {
                0 | 1 => (S(self.r.below(3)), true),
                // by-value aggregates only between generated functions
                2 => (S(self.r.below(3)), false),
                _ => (*self.r.pick(&NUMS), false),
            };
            let n = format!("p{}", k);
            ps.push(format!("{}{}: {}", if by_ref { "mut " } else { "" }, n, name(t)));
            params.push((t, by_ref));
            self.vars.push(Var { name: n, ty: t, mutable: by_ref });
        }
        let ret = match self.r.below(5) {
            0 => S(self.r.below(3)),
            _ => *self.r.pick(&NUMS),
        };
        let mut b = String::new();
        for _ in 0..1 + self.r.below(4) {
            b.push_str(&self.stmt(2));
        }
        let e = self.expr(ret, 2);
        self.fns.push(Func { params, ret });
        format!("@realtime\nfn f{}({}) -> {} {{\n{}return {};\n}}\n", id, ps.join(", "), name(ret), b, e)
    }
}

fn f_has_ref(f: &Func) -> bool {
    f.params.iter().any(|p| p.1)
}

// ------------------------------------------------------------ harness

fn cty(t: T) -> String {
    match t {
        I32 => "int32_t".into(),
        U8 => "uint8_t".into(),
        I64 => "int64_t".into(),
        F32 => "float".into(),
        F64 => "double".into(),
        S(i) => format!("ty_S{}", i),
        _ => unreachable!(),
    }
}

const FILL: &str = "
static uint32_t seed = 12345;
static uint32_t rnd(void) { seed = seed * 1664525u + 1013904223u; return seed ^ (seed >> 13); }
static double nasty(void) {
    static const double v[] = {0, 1, -1, 0.7, 1.5707963, 1e5, 1e22, 1.7e308, 5e-324, -3e-310, 1e-300, 7, 3e38, 1e-40, 100.5};
    uint32_t k = rnd() % 20;
    if (k < 15) return v[k];
    union { uint64_t u; double d; } x = { ((uint64_t)rnd() << 32) | rnd() };
    return x.d;
}
static float nastyf(void) {
    static const float v[] = {0, 1, -1, 0.7f, 1.5707963f, 1e5f, 1e22f, 3e38f, 1e-45f, -3e-40f, 1e-30f, 7, 117435.992f, 100.5f};
    uint32_t k = rnd() % 19;
    if (k < 14) return v[k];
    union { uint32_t u; float f; } x = { rnd() };
    return x.f;
}
static int64_t nastyi(void) { int64_t v = (int64_t)(((uint64_t)rnd() << 32) | rnd()); return rnd() & 1 ? v >> (rnd() % 64) : v % 9; }
static void fill_S0(ty_S0 *s) { s->a = nastyf(); for (int i = 0; i < 8; i++) s->b.data[i] = nastyf(); s->c = (int32_t)nastyi(); }
static void fill_S1(ty_S1 *s) { s->x = nastyi(); for (int i = 0; i < 20; i++) s->y.data[i] = nasty(); s->z = (uint8_t)rnd(); }
static void fill_S2(ty_S2 *s) { fill_S0(&s->p); for (int i = 0; i < 64; i++) s->q.data[i] = (int32_t)nastyi(); fill_S0(&s->r); }
";

const PAINT_BYTES: usize = 48 * 1024;

/// C `main` that measures every function in `ids` on `iters` random inputs
/// and prints `id instructions stack_bytes`.
fn harness(fns: &[Func], ids: &[usize], iters: usize, arm: bool) -> String {
    let mut s = String::from(EXTERNS);
    s.push_str(FILL);
    s.push_str(&format!("#define PAINT {}\n", PAINT_BYTES));
    s.push_str(if arm {
        "#define SP(x) __asm volatile(\"mov %0, sp\" : \"=r\"(x))\n#define TICK() (*(volatile uint32_t *)0xE000E018)\n\
         #define TICK_RESET() (*(volatile uint32_t *)0xE000E018 = 0)\n"
    } else {
        "#define SP(x) __asm volatile(\"mov %%rsp, %0\" : \"=r\"(x))\n#define TICK() 0xFFFFFFu\n\
         #define TICK_RESET() ((void)0)\n"
    });
    // the painted area starts below the thunk's own frame: its stack pointer
    s.push_str("static char *volatile base_sp;\ntypedef void (*thunk)(void);\n");
    for &i in ids {
        let f = &fns[i];
        let mut args = Vec::new();
        for (k, (t, by_ref)) in f.params.iter().enumerate() {
            s.push_str(&format!("static {} a{}_{};\n", cty(*t), i, k));
            args.push(format!("{}a{}_{}", if *by_ref { "&" } else { "" }, i, k));
        }
        s.push_str(&format!("static {} r{};\n", cty(f.ret), i));
        let args = args.join(", ");
        s.push_str(&format!(
            "__attribute__((noinline)) static void t{i}(void) {{ char *sp; SP(sp); base_sp = sp; __asm volatile(\"\" ::: \"memory\"); r{i} = ty_f{i}({args}); }}\n"
        ));
        s.push_str(&format!("static void in{}(void) {{\n", i));
        for (k, (t, _)) in f.params.iter().enumerate() {
            s.push_str(&match t {
                F32 => format!("a{}_{} = nastyf();\n", i, k),
                F64 => format!("a{}_{} = nasty();\n", i, k),
                S(n) => format!("fill_S{}(&a{}_{});\n", n, i, k),
                _ => format!("a{}_{} = ({})nastyi();\n", i, k, cty(*t)),
            });
        }
        s.push_str("}\n");
    }
    s.push_str(
        "static uint32_t max_t, max_s;
__attribute__((noinline)) static void measure(thunk t) {
    char *sp;
    SP(sp);
    // everything below the stack pointer is free
    uint32_t *top = (uint32_t *)sp - 1, *lo = top - PAINT / 4;
    for (volatile uint32_t *p = lo; p < top; p++) *p = 0xA5C35A3Cu;
    TICK_RESET();
    t();
    uint32_t used = 0xFFFFFFu - TICK();
    volatile uint32_t *p = lo;
    while (p < top && *p == 0xA5C35A3Cu) p++;
    uint32_t depth = (uint32_t)(base_sp > (char *)p ? base_sp - (char *)p : 0);
    if (used > max_t) max_t = used;
    if (depth > max_s) max_s = depth;
}
",
    );
    s.push_str(if arm {
        "static void put(const char *s) { register int r0 __asm(\"r0\") = 4; register const char *r1 __asm(\"r1\") = s;
    __asm volatile(\"bkpt 0xab\" : \"+r\"(r0) : \"r\"(r1) : \"memory\"); }
static void num(uint32_t v) { char b[12]; int i = 11; b[i] = 0; do b[--i] = (char)('0' + v % 10); while (v /= 10); put(b + i); put(\" \"); }
static void quit(void) { register int r0 __asm(\"r0\") = 0x18; register int r1 __asm(\"r1\") = 0x20026;
    __asm volatile(\"bkpt 0xab\" :: \"r\"(r0), \"r\"(r1)); for (;;) { } }
static void fault(void) { put(\"FAULT\\n\"); quit(); }
extern uint32_t _estack, _sidata, _sdata, _edata, _sbss, _ebss;
int main(void);
void Reset(void) { *(volatile uint32_t *)0xE000ED88 |= 0xFu << 20; __asm volatile(\"dsb\\nisb\");
    for (volatile uint32_t *s = &_sidata, *d = &_sdata; d < &_edata;) *d++ = *s++;
    for (volatile uint32_t *d = &_sbss; d < &_ebss;) *d++ = 0;
    ((volatile uint32_t *)0xE000E010)[1] = 0xFFFFFF; ((volatile uint32_t *)0xE000E010)[0] = 5; main(); quit(); }
__attribute__((section(\".vec\"), used)) void *const vectors[] = { &_estack, Reset, fault, fault, fault, fault, fault };
"
    } else {
        "#include <stdio.h>\nstatic void num(uint32_t v) { printf(\"%u \", (unsigned)v); }\nstatic void put(const char *s) { fputs(s, stdout); }\n"
    });
    s.push_str("int main(void) {\n");
    for &i in ids {
        s.push_str(&format!(
            "max_t = max_s = 0; for (int i = 0; i < {iters}; i++) {{ in{i}(); measure(t{i}); }} num({i}); num(max_t); num(max_s); put(\"\\n\");\n"
        ));
    }
    s.push_str("return 0;\n}\n");
    s
}

const LINKER_SCRIPT: &str = "
MEMORY { F (rx) : ORIGIN = 0, LENGTH = 4M  R (rwx) : ORIGIN = 0x20000000, LENGTH = 4M }
_estack = 0x20400000;
SECTIONS {
 .text : { KEEP(*(.vec)) *(.text*) *(.rodata*) } > F
 .ARM.exidx : { *(.ARM.exidx*) } > F
 .data : ALIGN(4) { _sdata = .; *(.data*) . = ALIGN(4); _edata = .; } > R AT> F
 _sidata = LOADADDR(.data);
 .bss : ALIGN(4) { _sbss = .; *(.bss*) *(COMMON) . = ALIGN(4); _ebss = .; end = .; } > R
}
";

/// One SysTick tick is 40 ns; at 2^6 ns per instruction it is 0.625 instructions.
const ICOUNT: &str = "shift=6,sleep=off";

fn measure(dir: &Path, c: &str, arm: bool, opt: &str) -> Vec<(usize, u64, u64)> {
    let src = dir.join("t.c");
    let exe = dir.join("t.elf");
    std::fs::write(&src, c).unwrap();
    let mut cc = Command::new(if arm { "arm-none-eabi-gcc" } else { "cc" });
    cc.args(["-std=gnu11", opt, "-w", "-DTY_HOST"]);
    if arm {
        std::fs::write(dir.join("t.ld"), LINKER_SCRIPT).unwrap();
        cc.args(["-mcpu=cortex-m4", "-mthumb", "-mfpu=fpv4-sp-d16", "-mfloat-abi=hard", "-nostartfiles"]);
        cc.args(["--specs=nosys.specs", "-T"]).arg(dir.join("t.ld"));
    }
    let out = cc.arg(&src).args(["-lm", "-o"]).arg(&exe).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let run = if arm {
        Command::new("qemu-system-arm")
            .args(["-M", "mps2-an386", "-nographic", "-monitor", "none", "-serial", "none", "-icount", ICOUNT])
            .args(["-semihosting-config", "enable=on,target=native", "-kernel"])
            .arg(&exe)
            .output()
            .unwrap()
    } else {
        Command::new(&exe).output().unwrap()
    };
    let text = String::from_utf8_lossy(&run.stdout).into_owned() + &String::from_utf8_lossy(&run.stderr);
    text.lines()
        .map(|l| {
            let v: Vec<u64> = l.split_whitespace().map(|w| w.parse().unwrap_or_else(|_| panic!("{}", text))).collect();
            assert_eq!(v.len(), 3, "{}", text);
            (v[0] as usize, (v[1] * 40).div_ceil(64), v[2])
        })
        .collect()
}

fn have(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

fn check(arm: bool) {
    let per_program = 25;
    let total: usize = std::env::var("TARGET_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(150);
    let target = if arm { Target::CORTEX_M } else { Target::HOST };
    let programs = total.div_ceil(per_program);
    let results: Vec<(usize, f64, f64, Vec<String>)> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..4)
            .map(|w| {
                sc.spawn(move || {
                    let mut out = Vec::new();
                    for seed in (w..programs).step_by(4) {
                        out.push(check_program(seed, per_program, arm, target));
                    }
                    out
                })
            })
            .collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    let n: usize = results.iter().map(|r| r.0).sum();
    let t = results.iter().fold(0.0f64, |a, r| a.max(r.1));
    let s = results.iter().fold(0.0f64, |a, r| a.max(r.2));
    eprintln!(
        "{}: {} functions measured; closest to the bound: time {:.0}% (0: not measured), stack {:.0}%",
        target.name,
        n,
        t * 100.0,
        s * 100.0
    );
    let bad: Vec<String> = results.into_iter().flat_map(|r| r.3).collect();
    assert!(bad.is_empty(), "{} bounds exceeded:\n{}", bad.len(), bad.join("\n"));
    assert!(n * 3 > total, "only {} functions measured", n);
}

fn check_program(seed: usize, n: usize, arm: bool, target: Target) -> (usize, f64, f64, Vec<String>) {
    let mut r = Rng(0x7a_c4_10 + seed as u64 * 7919);
    let mut g = Gen { r: &mut r, vars: Vec::new(), loops: Vec::new(), fns: Vec::new(), fresh: 0 };
    let bodies: Vec<String> = (0..n).map(|_| g.func()).collect();
    let fns = g.fns;
    let src = format!("{}{}", PRELUDE, bodies.concat());
    let a = analyze("t.ty", &src, &Options { target, cpu_mhz: None });
    assert!(a.ok(), "{}", a.file.render_all(&a.diags));
    let p = a.program.as_ref().unwrap();
    let (wcet, rt) = (a.wcet.as_ref().unwrap(), a.rt.as_ref().unwrap());
    let bound = |i: usize| {
        let id = p.fns.iter().position(|f| f.name == format!("f{}", i)).unwrap();
        let stack = rt.stack.iter().find(|e| e.func == id).unwrap().worst.unwrap();
        (wcet.fns[id].cycles.unwrap(), stack)
    };
    // roots take aggregates by reference only, so that their frame starts at
    // the thunk's stack pointer; skip programs that would run for too long
    let ids: Vec<usize> = (0..n)
        .filter(|&i| fns[i].params.iter().all(|(t, by_ref)| *by_ref || NUMS.contains(t)) && fns[i].params.len() < 4)
        .filter(|&i| bound(i).0 < 4_000_000 && bound(i).1 + 256 < PAINT_BYTES as u64)
        .collect();
    let dir = std::env::temp_dir().join(format!("tachyon-target-{}-{}-{}", std::process::id(), arm, seed));
    std::fs::create_dir_all(&dir).unwrap();
    let c = generate(p, &CodegenOptions { emit_main: false }) + &harness(&fns, &ids, 40, arm);
    let opt = ["-O2", "-Os", "-O1"][seed % 3];
    let got = measure(&dir, &c, arm, opt);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(got.len(), ids.len());
    let (mut mt, mut ms, mut bad) = (0.0f64, 0.0f64, Vec::new());
    for (i, insns, stack) in got {
        let (cycles, bytes) = bound(i);
        // the thunk itself loads arguments and stores the result
        let thunk = 40 + if let S(_) = fns[i].ret { 200 } else { 0 };
        let insns = insns.saturating_sub(thunk);
        mt = mt.max(insns as f64 / cycles as f64);
        ms = ms.max(stack as f64 / bytes as f64);
        if insns > cycles || stack > bytes {
            bad.push(format!(
                "seed {} {}: f{} ran {} instructions (bound {}), used {} B of stack (bound {})\n{}",
                seed, opt, i, insns, cycles, stack, bytes, bodies[i]
            ));
        }
    }
    (ids.len(), mt, ms, bad)
}

#[test]
fn bounds_hold_on_cortex_m() {
    if !have("arm-none-eabi-gcc") || !have("qemu-system-arm") {
        assert!(std::env::var("REQUIRE_ARM").is_err(), "arm-none-eabi-gcc and qemu-system-arm are required");
        eprintln!("skipped: arm-none-eabi-gcc or qemu-system-arm not installed");
        return;
    }
    check(true);
}

#[test]
fn stack_bounds_hold_on_the_host() {
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        check(false);
    }
}

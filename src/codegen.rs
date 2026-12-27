//! C11 back end.
//!
//! Emits a single self-contained, freestanding-friendly C11 translation unit:
//! fixed-width types, monomorphised containers, no heap, no VLAs, no GNU
//! extensions. Units are fully erased. Integer arithmetic goes through tiny
//! `static inline` helpers that give it Tachyon's defined semantics
//! (two's-complement wrapping, total division, saturating float→int casts),
//! so the output has no undefined behaviour from arithmetic.
//! Evaluation order is strictly left to right: operands with side effects
//! that precede an operand needing statements are hoisted into temporaries.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::ast::{BinOp, UnOp};
use crate::hir::*;
use crate::order::{self, Operand};
use crate::testing;

pub struct CodegenOptions {
    /// Emit `int main(void)` calling `fn main` if present.
    pub emit_main: bool,
}

impl Default for CodegenOptions {
    fn default() -> Self {
        CodegenOptions { emit_main: true }
    }
}

/// C11 keywords, which cannot name anything in C.
pub(crate) const C_KEYWORDS: &[&str] = &[
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float",
    "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
    "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while",
];

/// Names from the C library, used by the generated code or commonly macros.
const RESERVED: &[&str] = &[
    "bool",
    "true",
    "false",
    "NULL",
    "errno",
    "main",
    "printf",
    "puts",
    "fputs",
    "stdout",
    "stderr",
    "sqrt",
    "sqrtf",
    "sin",
    "sinf",
    "cos",
    "cosf",
    "tan",
    "tanf",
    "atan2",
    "atan2f",
    "fabs",
    "fabsf",
    "fmod",
    "fmodf",
    "abs",
    "exp",
    "log",
    "pow",
    "floor",
    "ceil",
    "round",
    "INFINITY",
    "NAN",
    "int8_t",
    "int16_t",
    "int32_t",
    "int64_t",
    "uint8_t",
    "uint16_t",
    "uint32_t",
    "uint64_t",
    "size_t",
    "asm",
    "fortran",
    "signal",
    "time",
    "clock",
    "exit",
    "abort",
    "isnan",
    "isinf",
    "isfinite",
    "isnormal",
    "signbit",
    "fpclassify",
    "isgreater",
    "isless",
    "isunordered",
    "stdin",
    "assert",
    "offsetof",
    "static_assert",
    "alignas",
    "alignof",
    "noreturn",
    "complex",
    "imaginary",
];

/// Keywords of C++ and C23, and names that GNU compilers predefine: a header
/// that uses one as a field or parameter could not be included there.
const HEADER_RESERVED: &[&str] = &[
    "and",
    "and_eq",
    "bitand",
    "bitor",
    "catch",
    "char8_t",
    "char16_t",
    "char32_t",
    "class",
    "co_await",
    "co_return",
    "co_yield",
    "compl",
    "concept",
    "const_cast",
    "consteval",
    "constexpr",
    "constinit",
    "decltype",
    "delete",
    "dynamic_cast",
    "explicit",
    "export",
    "friend",
    "mutable",
    "namespace",
    "new",
    "noexcept",
    "not",
    "not_eq",
    "nullptr",
    "operator",
    "or",
    "or_eq",
    "private",
    "protected",
    "public",
    "reinterpret_cast",
    "requires",
    "static_cast",
    "template",
    "this",
    "thread_local",
    "throw",
    "try",
    "typeid",
    "typename",
    "typeof",
    "typeof_unqual",
    "using",
    "virtual",
    "wchar_t",
    "xor",
    "xor_eq",
    "linux",
    "unix",
];

const INT_KINDS: [NumKind; 8] =
    [NumKind::I8, NumKind::I16, NumKind::I32, NumKind::I64, NumKind::U8, NumKind::U16, NumKind::U32, NumKind::U64];

/// C spelling of a Tachyon local/field name. Names that would clash with C
/// keywords, libc/stdint names or macros, or the compiler's own prefixes get a
/// `__` suffix, which no Tachyon identifier can contain (E1008).
fn cident(name: &str) -> String {
    let macro_like = name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
    let reserved = [C_KEYWORDS, RESERVED, HEADER_RESERVED].iter().any(|l| l.contains(&name));
    if reserved || name.starts_with("ty") || name.starts_with('_') || macro_like {
        format!("{}__", name)
    } else {
        name.to_string()
    }
}

fn kind_c(k: NumKind) -> &'static str {
    match k.defaulted() {
        NumKind::I8 => "int8_t",
        NumKind::I16 => "int16_t",
        NumKind::I32 => "int32_t",
        NumKind::I64 => "int64_t",
        NumKind::U8 => "uint8_t",
        NumKind::U16 => "uint16_t",
        NumKind::U32 => "uint32_t",
        NumKind::U64 => "uint64_t",
        NumKind::F32 => "float",
        _ => "double",
    }
}

fn kind_name(k: NumKind) -> &'static str {
    k.defaulted().name()
}

/// C string literal with escapes.
fn c_str(s: &str) -> String {
    let mut out = String::from("\"");
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\r' => out.push_str("\\r"),
            b'?' => out.push_str("\\?"), // avoid trigraphs
            0x20..=0x7e => out.push(b as char),
            _ => {
                let _ = write!(out, "\\{:03o}", b);
            }
        }
    }
    out.push('"');
    out
}

fn float_lit(v: f64, k: NumKind) -> String {
    let suffix = if k.defaulted() == NumKind::F32 { "f" } else { "" };
    if v.is_nan() {
        return format!("(0.0{}/0.0{})", suffix, suffix);
    }
    if v.is_infinite() {
        return format!("({}1.0{}/0.0{})", if v < 0.0 { "-" } else { "" }, suffix, suffix);
    }
    // f32: shortest decimal that round-trips the single-precision value
    let mut s = if k.defaulted() == NumKind::F32 && v.abs() <= f32::MAX as f64 {
        format!("{:?}", v as f32)
    } else {
        format!("{:?}", v)
    };
    if !s.contains('.') && !s.contains('e') && !s.contains("inf") {
        s.push_str(".0");
    }
    if k.defaulted() == NumKind::F32 && (v.abs() > f32::MAX as f64) {
        // out of f32 range: let C round to infinity explicitly
        return format!("((float){})", s);
    }
    format!("{}{}", s, suffix)
}

fn int_lit(v: i128, k: NumKind) -> String {
    let k = k.defaulted();
    match k {
        NumKind::I64 if v == i64::MIN as i128 => "(-9223372036854775807LL - 1)".into(),
        NumKind::I32 if v == i32::MIN as i128 => "(-2147483647 - 1)".into(),
        NumKind::I64 => format!("{}LL", v),
        NumKind::U64 => format!("{}ULL", v),
        NumKind::U32 => format!("{}U", v),
        NumKind::F32 | NumKind::F64 => float_lit(v as f64, k),
        _ => format!("{}", v),
    }
}

/// Unique C names for every global symbol derived from a Tachyon item.
///
/// Module items are spelled `module__item` (`::` becomes `__`, which user
/// identifiers can never contain). A registry resolves the remaining
/// pathological clashes (e.g. a root enum `imu` with variant `read` versus a
/// function `imu::read`) by suffixing, so every emitted symbol is distinct.
pub struct CNames {
    pub fns: Vec<String>,
    pub structs: Vec<String>,
    pub enums: Vec<String>,
    pub fsms: Vec<String>,
    pub variants: Vec<Vec<String>>,
    pub states: Vec<Vec<String>>,
    pub consts: Vec<String>,
    pub statics: Vec<String>,
    macros: Vec<String>,
}

/// A user type inside a container name, from its (unique) C name. Names in
/// which a separator could be misread (`m::T`, `_T`, `T_`) are prefixed with
/// their length, and so is `unit`, which stands for `()`.
fn user_mangle(cname: &str) -> String {
    let n = cname.strip_prefix("ty_").unwrap_or(cname);
    if n.contains("__") || n.starts_with('_') || n.ends_with('_') || n == "unit" {
        format!("{}{}", n.len(), n)
    } else {
        n.to_string()
    }
}

/// `m::f` as `m__f`, and the instance `f<f32[m/s], 4>` as `f__f32_m_s__4`,
/// shortened if need be: `claim` tells names apart.
fn flat(name: &str) -> String {
    let plain = name.replace("::", "__");
    // `tyc test` takes files that cannot be imported, such as `my-test.ty`
    if plain.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return plain;
    }
    let mut out = String::new();
    for c in plain.chars() {
        match c {
            '<' | ',' => out.push_str("__"),
            c if c.is_ascii_alphanumeric() || c == '_' => out.push(c),
            '>' | ']' | ' ' => {}
            _ if out.ends_with('_') => {}
            _ => out.push('_'),
        }
    }
    out.truncate(100);
    out
}

impl CNames {
    pub fn new(p: &Program) -> CNames {
        let mut taken: HashSet<String> = p.fns.iter().filter(|f| f.is_extern).map(|f| f.name.clone()).collect();
        let mut next: HashMap<String, usize> = HashMap::new();
        let mut claim = |base: String| -> String {
            let mut n = base.clone();
            let k = next.entry(base.clone()).or_insert(2);
            while taken.contains(&n) {
                n = format!("{}_{}", base, k);
                *k += 1;
            }
            taken.insert(n.clone());
            n
        };
        let structs: Vec<String> = p.structs.iter().map(|s| claim(format!("ty_{}", flat(&s.name)))).collect();
        let mut enums = Vec::new();
        let mut variants = Vec::new();
        for e in &p.enums {
            let n = claim(format!("ty_{}", flat(&e.name)));
            variants.push(e.variants.iter().map(|v| claim(format!("{}__{}", n, v))).collect());
            enums.push(n);
        }
        let mut fsms = Vec::new();
        let mut states = Vec::new();
        for f in &p.fsms {
            let n = claim(format!("ty_{}", flat(&f.name)));
            states.push(f.states.iter().map(|v| claim(format!("{}__{}", n, v))).collect());
            fsms.push(n);
        }
        let fns: Vec<String> = p
            .fns
            .iter()
            .map(|f| if f.is_extern { f.name.clone() } else { claim(format!("ty_{}", flat(&f.name))) })
            .collect();
        let mut macros: Vec<String> = Vec::new();
        for (f, n) in p.fns.iter().zip(&fns) {
            // names that differ only in case meet in upper case
            let base = n.strip_prefix("ty_").unwrap_or(n).to_uppercase();
            let mut m = base.clone();
            let mut k = 2;
            let used = f.attrs.is_task || f.attrs.isr_priority.is_some();
            while used && macros.contains(&m) {
                m = format!("{}_{}", base, k);
                k += 1;
            }
            macros.push(if used { m } else { String::new() });
        }
        let consts = p.consts.iter().map(|c| claim(format!("tyk_{}", flat(&c.name)))).collect();
        let statics = p.statics.iter().map(|st| claim(format!("tys_{}", flat(&st.name)))).collect();
        CNames { fns, structs, enums, fsms, variants, states, consts, statics, macros }
    }

    /// Suffix used in `TY_TASK_<NAME>_*` macros for a task function.
    pub fn task_macro(&self, fid: usize) -> String {
        self.macros[fid].clone()
    }
}

struct Gen<'a> {
    cn: CNames,
    p: &'a Program,
    // types
    type_order: Vec<Type>,
    type_seen: HashSet<String>,
    // usage
    uses_math: bool,
    uses_stdio: bool,
    uses_failures: bool,
    uses_from: bool,
    uses_trace: bool,
    used_consts: HashSet<usize>,
    used_statics: HashSet<usize>,
    uses_critical: bool,
    // current function
    out: String,
    indent: usize,
    names: Vec<String>,
    used_names: HashSet<String>,
    tmp: usize,
    fid: usize,
    /// Locals never read in the current function (silenced with `(void)x;`).
    unread: HashSet<usize>,
    used_helpers: HashSet<String>,
}

/// Whether `b` contains a `critical` block.
fn has_critical(b: &Block) -> bool {
    fn expr(e: &Expr) -> bool {
        if let ExprKind::Block(b) = &e.kind {
            return has_critical(b);
        }
        if let ExprKind::If(_, t, _) = &e.kind {
            if has_critical(t) {
                return true;
            }
        }
        let mut any = false;
        visit_children(e, &mut |c| any |= expr(c));
        any
    }
    b.tail.as_deref().is_some_and(expr)
        || b.stmts.iter().any(|s| match s {
            Stmt::Critical { .. } => true,
            Stmt::Let(_, e) | Stmt::Expr(e) => expr(e),
            Stmt::While { cond, body, .. } => expr(cond) || has_critical(body),
            Stmt::For { start, end, body, .. } => expr(start) || expr(end) || has_critical(body),
            Stmt::Loop { body, .. } => has_critical(body),
        })
}

fn reads(e: &Expr, locals: &[Local], out: &mut HashSet<usize>) {
    fn place_reads(p: &Expr, locals: &[Local], out: &mut HashSet<usize>) {
        match &p.kind {
            ExprKind::Local(id) => {
                if locals[*id].by_ref {
                    out.insert(*id);
                }
            }
            ExprKind::Field(b, _) => place_reads(b, locals, out),
            ExprKind::Index(b, i) => {
                place_reads(b, locals, out);
                reads(i, locals, out);
            }
            _ => reads(p, locals, out),
        }
    }
    match &e.kind {
        ExprKind::Local(id) => {
            out.insert(*id);
        }
        ExprKind::Assign(place, val) => {
            place_reads(place, locals, out);
            reads(val, locals, out);
        }
        ExprKind::Transition(place, ..) => place_reads(place, locals, out),
        _ => visit_children(e, &mut |c| reads(c, locals, out)),
    }
}

impl<'a> Gen<'a> {
    // ================================================================ types
    /// Injective mangling of a type for container names: components are
    /// joined by `__`, which user identifiers can never contain (E1008).
    fn mangle(&self, t: &Type) -> String {
        match t {
            Type::Num(k, _) => kind_name(*k).to_string(),
            Type::Bool => "bool".into(),
            Type::Str => "str".into(),
            Type::Void | Type::Never | Type::Error | Type::Param(_) => "unit".into(),
            // qualified names are length-prefixed so that `__` inside them
            // can't be confused with the component separator
            Type::Struct(i) => user_mangle(&self.cn.structs[*i]),
            Type::Enum(i) => user_mangle(&self.cn.enums[*i]),
            Type::Fsm(i) => user_mangle(&self.cn.fsms[*i]),
            Type::Array(e, n) => format!("Array__{}__{}", self.mangle(e), n),
            Type::RingBuf(e, n) => format!("RingBuf__{}__{}", self.mangle(e), n),
            Type::Option(e) => format!("Option__{}", self.mangle(e)),
            Type::Result(a, b) => format!("Result__{}__{}", self.mangle(a), self.mangle(b)),
        }
    }

    fn cty(&self, t: &Type) -> String {
        match t {
            Type::Num(k, _) => kind_c(*k).to_string(),
            Type::Bool => "bool".into(),
            Type::Str => "const char *".into(),
            Type::Void | Type::Never => "void".into(),
            Type::Error => "int".into(),
            Type::Struct(i) => self.cn.structs[*i].clone(),
            Type::Enum(i) => self.cn.enums[*i].clone(),
            Type::Fsm(i) => self.cn.fsms[*i].clone(),
            _ => format!("tyc_{}", self.mangle(t)),
        }
    }

    /// Type of a field/payload (`()` payloads are stored as a byte).
    fn cfield(&self, t: &Type) -> String {
        match t {
            Type::Void | Type::Never | Type::Error => "uint8_t".into(),
            _ => self.cty(t),
        }
    }

    fn need(&mut self, t: &Type) {
        let key = self.mangle(t);
        match t {
            Type::Num(..) | Type::Bool | Type::Str | Type::Void | Type::Never | Type::Error => return,
            _ => {}
        }
        if self.type_seen.contains(&key) {
            return;
        }
        self.type_seen.insert(key);
        match t {
            Type::Struct(i) => {
                for (_, ft) in self.p.structs[*i].fields.clone() {
                    self.need(&ft);
                }
            }
            Type::Array(e, _) => {
                self.need(e);
                self.need(&Type::Option(e.clone()));
            }
            Type::RingBuf(e, _) => {
                self.need(e);
                self.need(&Type::Option(e.clone()));
            }
            Type::Option(e) => self.need(e),
            Type::Result(a, b) => {
                self.need(a);
                self.need(b);
            }
            _ => {}
        }
        self.type_order.push(t.clone());
    }

    fn collect_types(&mut self) {
        for s in (0..self.p.structs.len()).filter(|s| !self.p.structs[*s].generic) {
            self.need(&Type::Struct(s));
        }
        for e in 0..self.p.enums.len() {
            self.need(&Type::Enum(e));
        }
        for f in 0..self.p.fsms.len() {
            self.need(&Type::Fsm(f));
        }
        for st in &self.p.statics {
            self.need(&st.ty);
        }
        for c in &self.p.consts {
            self.need(&c.ty);
        }
        for f in &self.p.fns {
            for l in &f.locals {
                self.need(&l.ty);
            }
            self.need(&f.ret);
            if let Some(b) = &f.body {
                let mut tys = Vec::new();
                visit_block(b, &mut |e| collect_expr_types(e, &mut tys));
                for t in tys {
                    self.need(&t);
                }
            }
        }
    }

    /// Emit the typedef for `t` into `out`, and push its helper functions
    /// (name, definition) into `helpers`.
    fn emit_type(&self, t: &Type, out: &mut String, helpers: &mut Vec<(String, String)>) {
        let name = self.cty(t);
        match t {
            Type::Struct(i) => {
                let s = &self.p.structs[*i];
                let _ = writeln!(out, "typedef struct {} {{", name);
                for (fname, ft) in &s.fields {
                    let _ = writeln!(out, "    {} {};", self.cfield(ft), cident(fname));
                }
                let _ = writeln!(out, "}} {};\n", name);
            }
            Type::Enum(_) | Type::Fsm(_) => {
                let (vars, names) = match t {
                    Type::Enum(i) => (&self.p.enums[*i].variants, &self.cn.variants[*i]),
                    Type::Fsm(i) => (&self.p.fsms[*i].states, &self.cn.states[*i]),
                    _ => unreachable!(),
                };
                let items: Vec<String> = names.iter().enumerate().map(|(i, n)| format!("{} = {}", n, i)).collect();
                let _ = writeln!(out, "typedef enum {{ {} }} {};\n", items.join(", "), name);
                let mut d = String::new();
                let _ = writeln!(d, "static inline const char *tyrt_name__{}({} v) {{", self.mangle(t), name);
                let _ = writeln!(d, "    switch (v) {{");
                for (v, n) in vars.iter().zip(names) {
                    let _ = writeln!(d, "    case {}: return \"{}\";", n, v);
                }
                let _ = writeln!(d, "    }}\n    return \"?\";\n}}");
                helpers.push((format!("tyrt_name__{}", self.mangle(t)), d));
            }
            Type::Array(e, n) => {
                let ec = self.cfield(e);
                let oc = self.cty(&Type::Option(e.clone()));
                let _ = writeln!(out, "typedef struct {} {{ {} data[{}]; }} {};\n", name, ec, n, name);
                helpers.push((
                    format!("{name}__get"),
                    format!(
                        "static inline {oc} {name}__get(const {name} *a, int64_t i) {{\n    \
                         if (i < 0 || i >= {n}) {{ return ({oc}){{ .is_some = false }}; }}\n    \
                         return ({oc}){{ .is_some = true, .value = a->data[i] }};\n}}\n"
                    ),
                ));
                helpers.push((
                    format!("{name}__set"),
                    format!(
                        "static inline bool {name}__set({name} *a, int64_t i, {ec} v) {{\n    \
                         if (i < 0 || i >= {n}) {{ return false; }}\n    a->data[i] = v;\n    return true;\n}}\n"
                    ),
                ));
            }
            Type::RingBuf(e, n) => {
                let ec = self.cfield(e);
                let oc = self.cty(&Type::Option(e.clone()));
                let _ =
                    writeln!(out, "typedef struct {name} {{ {ec} data[{n}]; uint32_t head; uint32_t len; }} {name};\n");
                helpers.push((
                    format!("{name}__push"),
                    format!(
                        "static inline void {name}__push({name} *r, {ec} v) {{\n    \
                         if (r->len < {n}u) {{ r->data[(r->head + r->len) % {n}u] = v; r->len++; }}\n    \
                         else {{ r->data[r->head] = v; r->head = (r->head + 1u) % {n}u; }}\n}}\n"
                    ),
                ));
                helpers.push((
                    format!("{name}__get"),
                    format!(
                        "static inline {oc} {name}__get(const {name} *r, int64_t i) {{\n    \
                         if (i < 0 || i >= (int64_t)r->len) {{ return ({oc}){{ .is_some = false }}; }}\n    \
                         return ({oc}){{ .is_some = true, .value = r->data[(r->head + (uint32_t)i) % {n}u] }};\n}}\n"
                    ),
                ));
                helpers.push((
                    format!("{name}__latest"),
                    format!(
                        "static inline {oc} {name}__latest(const {name} *r) {{\n    \
                         if (r->len == 0u) {{ return ({oc}){{ .is_some = false }}; }}\n    \
                         return ({oc}){{ .is_some = true, .value = r->data[(r->head + r->len - 1u) % {n}u] }};\n}}\n"
                    ),
                ));
                helpers.push((
                    format!("{name}__clear"),
                    format!("static inline void {name}__clear({name} *r) {{ r->head = 0u; r->len = 0u; }}\n"),
                ));
                if matches!(**e, Type::Num(k, _) if k.is_float()) {
                    helpers.push((
                        format!("{name}__average"),
                        format!(
                            "static inline {oc} {name}__average(const {name} *r) {{\n    \
                             if (r->len == 0u) {{ return ({oc}){{ .is_some = false }}; }}\n    \
                             {ec} acc = 0;\n    \
                             for (uint32_t i = 0; i < r->len; i++) {{ acc += r->data[(r->head + i) % {n}u]; }}\n    \
                             return ({oc}){{ .is_some = true, .value = acc / ({ec})r->len }};\n}}\n"
                        ),
                    ));
                }
            }
            Type::Option(e) => {
                let ec = self.cfield(e);
                let _ = writeln!(out, "typedef struct {name} {{ bool is_some; {ec} value; }} {name};\n");
                helpers.push((
                    format!("{name}__unwrap_or"),
                    format!("static inline {ec} {name}__unwrap_or({name} o, {ec} d) {{ return o.is_some ? o.value : d; }}\n"),
                ));
            }
            Type::Result(a, b) => {
                let (ac, bc) = (self.cfield(a), self.cfield(b));
                let _ = writeln!(out, "typedef struct {name} {{ bool is_ok; {ac} ok; {bc} err; }} {name};\n");
                helpers.push((
                    format!("{name}__unwrap_or"),
                    format!(
                        "static inline {ac} {name}__unwrap_or({name} r, {ac} d) {{ return r.is_ok ? r.ok : d; }}\n"
                    ),
                ));
            }
            _ => {}
        }
    }

    // ================================================================ output helpers
    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    /// Record use of a runtime/type helper so that only used helpers are emitted.
    fn h(&mut self, name: String) -> String {
        if let Some(k) = name.strip_prefix("tyrt_abs_") {
            if k.starts_with('i') {
                self.used_helpers.insert(format!("tyrt_neg_{}", k));
            }
        }
        self.used_helpers.insert(name.clone());
        name
    }

    fn silence(&mut self, id: usize) {
        if self.unread.contains(&id) {
            let l = format!("(void){};", self.names[id]);
            self.line(&l);
        }
    }

    fn fresh(&mut self) -> String {
        let n = format!("_t{}", self.tmp);
        self.tmp += 1;
        n
    }

    fn zero(&self, t: &Type) -> String {
        match t {
            Type::Num(k, _) if k.is_float() => float_lit(0.0, *k),
            Type::Num(..) => "0".into(),
            Type::Bool => "false".into(),
            Type::Str => "\"\"".into(),
            Type::Enum(_) | Type::Fsm(_) => format!("({})0", self.cty(t)),
            _ => format!("({}){}", self.cty(t), self.zero_braces(t)),
        }
    }

    /// Fully braced, designated zero initializer (warning-free everywhere).
    fn zero_braces(&self, t: &Type) -> String {
        match t {
            Type::Struct(i) => {
                let (f, ft) = &self.p.structs[*i].fields[0];
                format!("{{ .{} = {} }}", cident(f), self.zero_braces(ft))
            }
            Type::Array(e, _) => format!("{{ .data = {{ {} }} }}", self.zero_braces(e)),
            Type::RingBuf(..) => "{ .head = 0u, .len = 0u }".into(),
            Type::Option(_) => "{ .is_some = false }".into(),
            Type::Result(..) => "{ .is_ok = false }".into(),
            Type::Bool => "false".into(),
            Type::Str => "\"\"".into(),
            Type::Num(k, _) if k.is_float() => float_lit(0.0, *k),
            _ => "0".into(),
        }
    }

    /// Declare an initialised temporary of type `t` and return its name.
    fn temp(&mut self, t: &Type, init: Option<String>) -> String {
        let n = self.fresh();
        let init = init.unwrap_or_else(|| self.zero(t));
        let decl = format!("{} {} = {};", self.cfield(t), n, init);
        self.line(&decl);
        n
    }

    // ================================================================ analysis predicates
    fn needs_stmts(&self, e: &Expr) -> bool {
        let own = match &e.kind {
            ExprKind::If(..)
            | ExprKind::Match(..)
            | ExprKind::Block(..)
            | ExprKind::Try(..)
            | ExprKind::Return(..)
            | ExprKind::Break
            | ExprKind::Continue => true,
            ExprKind::ArrayRepeat(x, _) => !is_zero(x, self.p),
            ExprKind::Method(m, r, _) => method_takes_ptr(*m) && place_of(r).is_none(),
            _ => false,
        };
        // hoisted operands need statements too: a condition containing them
        // can't be emitted as a plain C expression
        if own || order::hoisted(&order::operands(e), &self.p.fns[self.fid].locals).contains(&true) {
            return true;
        }
        let mut any = false;
        visit_children(e, &mut |c| any |= self.needs_stmts(c));
        any
    }

    // ================================================================ expressions
    /// Evaluate operands strictly left to right, using temporaries wherever C
    /// could observe a different order (see `order::hoisted`).
    fn operands(&mut self, ops: &[Operand]) -> Vec<String> {
        let hoist = order::hoisted(ops, &self.p.fns[self.fid].locals);
        let mut out = Vec::new();
        for (op, h) in ops.iter().zip(hoist) {
            let s = self.expr(op.expr);
            out.push(if h && !s.is_empty() { self.temp(&op.expr.ty, Some(s)) } else { s });
        }
        out
    }

    fn local(&self, id: usize) -> String {
        let f = &self.p.fns[self.fid];
        if f.locals[id].by_ref {
            format!("(*{})", self.names[id])
        } else {
            self.names[id].clone()
        }
    }

    /// Address of a value, hoisting non-places into a temporary.
    fn addr(&mut self, e: &Expr) -> String {
        if place_of(e).is_some() {
            let s = self.expr(e);
            return format!("&{}", s);
        }
        let s = self.expr(e);
        let t = self.temp(&e.ty, Some(s));
        format!("&{}", t)
    }

    fn expr(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => match &e.ty {
                Type::Num(k, _) => int_lit(*v, *k),
                _ => v.to_string(),
            },
            ExprKind::Float(v) => match &e.ty {
                Type::Num(k, _) => float_lit(*v, *k),
                _ => float_lit(*v, NumKind::F64),
            },
            ExprKind::Bool(b) => (if *b { "true" } else { "false" }).into(),
            ExprKind::Str(s) => c_str(s),
            ExprKind::Local(id) => self.local(*id),
            ExprKind::Static(id) => {
                self.used_statics.insert(*id);
                self.cn.statics[*id].clone()
            }
            ExprKind::Const(id) => {
                self.used_consts.insert(*id);
                self.cn.consts[*id].clone()
            }
            ExprKind::Field(b, i) => {
                let bs = self.expr(b);
                let fname = match &b.ty {
                    Type::Struct(s) => cident(&self.p.structs[*s].fields[*i].0),
                    _ => "?".into(),
                };
                format!("{}.{}", bs, fname)
            }
            ExprKind::Index(..) => {
                let v = self.operands(&order::operands(e));
                format!("{}.data[{}]", v[0], v[1])
            }
            ExprKind::Unary(op, x) => {
                let xs = self.expr(x);
                match (op, &x.ty) {
                    (UnOp::Not, Type::Bool) => format!("(!{})", xs),
                    // GCC warns about some comparisons of `~a`, but not of a call
                    (UnOp::Not, Type::Num(k, _)) => {
                        format!("{}({})", self.h(format!("tyrt_not_{}", kind_name(*k))), xs)
                    }
                    (UnOp::Neg, Type::Num(k, _)) if k.is_float() => format!("(-{})", xs),
                    (UnOp::Neg, Type::Num(k, _)) => {
                        if let ExprKind::Int(v) = x.kind {
                            // fold literal negation
                            return format!("({})", int_lit(-v, *k));
                        }
                        format!("{}({})", self.h(format!("tyrt_neg_{}", kind_name(*k))), xs)
                    }
                    _ => xs,
                }
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, &e.ty),
            ExprKind::Assign(place, val) => {
                let v = self.expr(val);
                let p = self.expr(place);
                if v.is_empty() {
                    return String::new();
                }
                if p == v {
                    // `x = x`: C compilers warn about a self-assignment
                    self.line(&format!("(void){};", p));
                    return String::new();
                }
                format!("{} = {}", p, v)
            }
            ExprKind::Transition(place, fsm, s) => {
                let p = self.expr(place);
                let f = &self.p.fsms[*fsm];
                let _ = f;
                format!("{} = {}", p, self.cn.states[*fsm][*s])
            }
            ExprKind::Call(fid, args) => {
                let name = self.cn.fns[*fid].clone();

                // mutable arguments are places: take their address after evaluation
                let mut vals = self.operands(&order::operands(e));
                for (i, a) in args.iter().enumerate() {
                    if a.mutable {
                        vals[i] = format!("&{}", vals[i]);
                    }
                }
                if self.p.fns[*fid].attrs.test && self.p.fns[self.fid].is_test_case() {
                    self.uses_from = true;
                    let (lo, hi) = (e.span.lo, e.span.hi);
                    self.line(&format!("tyrt_from[0] = {}u;", lo));
                    self.line(&format!("tyrt_from[1] = {}u;", hi));
                }
                format!("{}({})", name, vals.join(", "))
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, &e.ty),
            ExprKind::Print { newline, failure, pieces, args } => self.print(*newline, *failure, pieces, args),
            ExprKind::Trace(tag, x) => {
                self.uses_trace = true;
                let xs = self.expr(x);
                let v = match &x.ty {
                    Type::Num(..) => format!("(double){}", xs),
                    Type::Bool => format!("({} ? 1.0 : 0.0)", xs),
                    _ => format!("(double)(int){}", xs),
                };
                format!("tyrt_trace({}, {})", c_str(tag), v)
            }
            ExprKind::Method(m, r, args) => self.method(*m, r, args, &e.ty),
            ExprKind::Convert(x, scale) => {
                let xs = self.expr(x);
                let k = match &e.ty {
                    Type::Num(k, _) => *k,
                    _ => NumKind::F64,
                };
                if scale.is_one() {
                    return xs;
                }
                if k.is_float() {
                    format!("({} * {})", xs, float_lit(scale.to_f64(), k))
                } else {
                    let f = scale.as_integer().unwrap_or(1);
                    format!("{}({}, {})", self.h(format!("tyrt_mul_{}", kind_name(k))), xs, int_lit(f, k))
                }
            }
            ExprKind::Cast(x) => {
                let xs = self.expr(x);
                match (&x.ty, &e.ty) {
                    (Type::Num(fk, _), Type::Num(tk, _)) => {
                        if fk.is_float() && tk.is_int() {
                            format!("{}((double){})", self.h(format!("tyrt_f2i_{}", kind_name(*tk))), xs)
                        } else {
                            format!("(({}){})", kind_c(*tk), xs)
                        }
                    }
                    _ => xs,
                }
            }
            ExprKind::StructLit(si, _) => {
                let vals = self.operands(&order::operands(e));
                let s = &self.p.structs[*si];
                let inits: Vec<String> =
                    s.fields.iter().zip(vals).map(|((n, _), v)| format!(".{} = {}", cident(n), v)).collect();
                format!("({}){{ {} }}", self.cty(&e.ty), inits.join(", "))
            }
            ExprKind::ArrayLit(_) => {
                let vals = self.operands(&order::operands(e));
                format!("({}){{ .data = {{ {} }} }}", self.cty(&e.ty), vals.join(", "))
            }
            ExprKind::ArrayRepeat(x, n) => {
                if is_zero(x, self.p) {
                    return format!("({}){}", self.cty(&e.ty), self.zero_braces(&e.ty));
                }
                let v = self.expr(x);
                let vt = self.temp(&x.ty, Some(v));
                let arr = self.temp(&e.ty, None);
                let i = self.fresh();
                self.line(&format!("for (uint32_t {i} = 0; {i} < {n}u; {i}++) {{ {arr}.data[{i}] = {vt}; }}"));
                arr
            }
            ExprKind::EnumVariant(i, v) => self.cn.variants[*i][*v].clone(),
            ExprKind::FsmState(i, s) => self.cn.states[*i][*s].clone(),
            ExprKind::FsmNew(i) => {
                let f = &self.p.fsms[*i];
                self.cn.states[*i][f.initial].clone()
            }
            ExprKind::Some(x) => {
                let v = self.payload(x);
                format!("({}){{ .is_some = true, .value = {} }}", self.cty(&e.ty), v)
            }
            ExprKind::None => format!("({}){{ .is_some = false }}", self.cty(&e.ty)),
            ExprKind::Ok(x) => {
                let v = self.payload(x);
                format!("({}){{ .is_ok = true, .ok = {} }}", self.cty(&e.ty), v)
            }
            ExprKind::Err(x) => {
                let v = self.payload(x);
                format!("({}){{ .is_ok = false, .err = {} }}", self.cty(&e.ty), v)
            }
            ExprKind::RingNew => format!("({}){{ .head = 0u, .len = 0u }}", self.cty(&e.ty)),
            ExprKind::If(c, t, els) => self.if_expr(c, t, els.as_deref(), &e.ty),
            ExprKind::Match(s, arms) => self.match_expr(s, arms, &e.ty),
            ExprKind::Block(b) if b.stmts.is_empty() && b.tail.is_none() => String::new(),
            ExprKind::Block(b) => {
                if matches!(e.ty, Type::Void | Type::Never) {
                    self.line("{");
                    self.indent += 1;
                    self.block_stmts(b, None);
                    self.indent -= 1;
                    self.line("}");
                    String::new()
                } else {
                    let t = self.temp(&e.ty, None);
                    self.line("{");
                    self.indent += 1;
                    self.block_stmts(b, Some(&t));
                    self.indent -= 1;
                    self.line("}");
                    t
                }
            }
            ExprKind::Try(x) => {
                let xs = self.expr(x);
                let t = self.temp(&x.ty, Some(xs));
                let ret = self.cty(&self.p.fns[self.fid].ret);
                match &x.ty {
                    Type::Option(_) => {
                        self.line(&format!("if (!{t}.is_some) {{ return ({ret}){{ .is_some = false }}; }}"));
                        format!("{}.value", t)
                    }
                    _ => {
                        self.line(&format!(
                            "if (!{t}.is_ok) {{ return ({ret}){{ .is_ok = false, .err = {t}.err }}; }}"
                        ));
                        format!("{}.ok", t)
                    }
                }
            }
            ExprKind::Return(v) => {
                match v {
                    Some(v) if !matches!(v.ty, Type::Void | Type::Never) => {
                        let s = self.expr(v);
                        if !s.is_empty() {
                            self.line(&format!("return {};", s));
                        }
                    }
                    Some(v) => {
                        let s = self.expr(v);
                        self.stmt_str(v, s);
                        // an operand of type `!` has left already, on every path
                        if v.ty != Type::Never {
                            self.line("return;");
                        }
                    }
                    None => {
                        let is_main_void = self.p.fns[self.fid].ret == Type::Void;
                        self.line(if is_main_void { "return;" } else { "return 0;" });
                    }
                }
                String::new()
            }
            ExprKind::Break => {
                self.line("break;");
                String::new()
            }
            ExprKind::Continue => {
                self.line("continue;");
                String::new()
            }
            ExprKind::Error | ExprKind::Length(_) => "0".into(),
        }
    }

    fn payload(&mut self, x: &Expr) -> String {
        if matches!(x.ty, Type::Void | Type::Never) {
            let s = self.expr(x);
            self.stmt_str(x, s);
            "0".into()
        } else {
            self.expr(x)
        }
    }

    fn binary(&mut self, op: BinOp, l: &Expr, r: &Expr, ty: &Type) -> String {
        if matches!(op, BinOp::And | BinOp::Or) && self.needs_stmts(r) {
            let ls = self.expr(l);
            let t = self.temp(&Type::Bool, Some(ls));
            self.line(&format!("if ({}{}) {{", if op == BinOp::And { "" } else { "!" }, t));
            self.indent += 1;
            let rs = self.expr(r);
            self.line(&format!("{} = {};", t, rs));
            self.indent -= 1;
            self.line("}");
            return t;
        }
        // C sequences `&&` / `||` itself, so their operands are never hoisted
        let v = if matches!(op, BinOp::And | BinOp::Or) {
            vec![self.expr(l), self.expr(r)]
        } else {
            self.operands(&[Operand::value(l), Operand::value(r)])
        };
        let (a, b) = (&v[0], &v[1]);
        let k = match &l.ty {
            Type::Num(k, _) => Some(*k),
            _ => None,
        };
        if let (BinOp::BitXor, ExprKind::Int(x), ExprKind::Int(y), Some(k)) = (op, &l.kind, &r.kind, k) {
            // GCC and Clang take `2 ^ 6` for a mistyped power
            return format!("({})", int_lit(x ^ y, k));
        }
        match (op, k) {
            (BinOp::And, _) => format!("({} && {})", a, b),
            (BinOp::Or, _) => format!("({} || {})", a, b),
            (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, _) => {
                format!("({} {} {})", a, op.symbol(), b)
            }
            (BinOp::Rem, Some(k)) if k.is_float() => {
                self.uses_math = true;
                let f = if k.defaulted() == NumKind::F32 { "fmodf" } else { "fmod" };
                format!("{}({}, {})", f, a, b)
            }
            // GCC turns `0.0 - x` into `-x`, which is -0.0 for zero, when it sees
            // the constant next to a cast or `fabs`; a function hides it
            (BinOp::Sub, Some(k)) if k.is_float() && is_constant(l) => {
                format!("{}({}, {})", self.h(format!("tyrt_sub_{}", kind_name(k))), a, b)
            }
            (_, Some(k)) if k.is_float() => format!("({} {} {})", a, op.symbol(), b),
            (_, Some(k)) => {
                let rk = match ty {
                    Type::Num(rk, _) => *rk,
                    _ => k,
                };
                let n = kind_name(rk);
                let helper = match op {
                    BinOp::Add => Some("add"),
                    BinOp::Sub => Some("sub"),
                    BinOp::Mul => Some("mul"),
                    BinOp::Div => Some("div"),
                    BinOp::Rem => Some("rem"),
                    BinOp::Shl => Some("shl"),
                    BinOp::Shr => Some("shr"),
                    _ => None,
                };
                if let Some(hn) = helper {
                    let f = self.h(format!("tyrt_{}_{}", hn, n));
                    return if matches!(op, BinOp::Shl | BinOp::Shr) {
                        format!("{}({}, (uint32_t)({}))", f, a, b)
                    } else {
                        format!("{}({}, {})", f, a, b)
                    };
                }
                format!("(({})({} {} {}))", kind_c(rk), a, op.symbol(), b)
            }
            _ => format!("({} {} {})", a, op.symbol(), b),
        }
    }

    fn builtin(&mut self, b: Builtin, args: &[Expr], ty: &Type) -> String {
        let ops: Vec<Operand> = args.iter().map(Operand::value).collect();
        let v = self.operands(&ops);
        let k = match &args[0].ty {
            Type::Num(k, _) => k.defaulted(),
            _ => NumKind::F64,
        };
        let _ = ty;
        let f32 = k == NumKind::F32;
        let mathf = |name: &str| if f32 { format!("{}f", name) } else { name.to_string() };
        match b {
            Builtin::Abs => {
                if k.is_float() {
                    self.uses_math = true;
                    format!("{}({})", mathf("fabs"), v[0])
                } else {
                    format!("{}({})", self.h(format!("tyrt_abs_{}", kind_name(k))), v[0])
                }
            }
            Builtin::Min => format!("{}({}, {})", self.h(format!("tyrt_min_{}", kind_name(k))), v[0], v[1]),
            Builtin::Max => format!("{}({}, {})", self.h(format!("tyrt_max_{}", kind_name(k))), v[0], v[1]),
            Builtin::Clamp => {
                format!("{}({}, {}, {})", self.h(format!("tyrt_clamp_{}", kind_name(k))), v[0], v[1], v[2])
            }
            Builtin::Sqrt | Builtin::Sin | Builtin::Cos | Builtin::Tan => {
                self.uses_math = true;
                let n = match b {
                    Builtin::Sqrt => "sqrt",
                    Builtin::Sin => "sin",
                    Builtin::Cos => "cos",
                    _ => "tan",
                };
                format!("{}({})", mathf(n), v[0])
            }
            Builtin::Atan2 => {
                self.uses_math = true;
                format!("{}({}, {})", mathf("atan2"), v[0], v[1])
            }
        }
    }

    fn method(&mut self, m: Method, r: &Expr, args: &[Expr], _ty: &Type) -> String {
        let tn = self.cty(&r.ty);
        if method_takes_ptr(m) {
            let mut ops = vec![Operand { expr: r, by_addr: m.mutates() }];
            ops.extend(args.iter().map(Operand::value));
            // a read-only receiver changed by a later argument is copied first
            let rp = if order::hoisted(&ops, &self.p.fns[self.fid].locals)[0] {
                let s = self.expr(r);
                format!("&{}", self.temp(&r.ty, Some(s)))
            } else {
                self.addr(r)
            };
            let v = self.operands(&ops[1..]);
            let mut call = |name: &str, extra: &[String]| {
                let mut all = vec![rp.clone()];
                all.extend(extra.iter().cloned());
                let f = self.h(format!("{}__{}", tn, name));
                format!("{}({})", f, all.join(", "))
            };
            return match m {
                Method::ArrGet | Method::RbGet => call("get", &[format!("(int64_t)({})", v[0])]),
                Method::ArrSet => call("set", &[format!("(int64_t)({})", v[0]), v[1].clone()]),
                Method::RbPush => call("push", &[v[0].clone()]),
                Method::RbLatest => call("latest", &[]),
                Method::RbAverage => call("average", &[]),
                Method::RbClear => call("clear", &[]),
                _ => unreachable!(),
            };
        }
        let mut ops = vec![Operand::value(r)];
        ops.extend(args.iter().map(Operand::value));
        let v = self.operands(&ops);
        match m {
            Method::Value => v[0].clone(),
            Method::RbLen => format!("((int32_t){}.len)", v[0]),
            Method::RbCap => "0".into(),
            Method::RbIsEmpty => format!("({}.len == 0u)", v[0]),
            Method::RbIsFull => {
                let n = match &r.ty {
                    Type::RingBuf(_, n) => *n,
                    _ => 0,
                };
                format!("({}.len == {}u)", v[0], n)
            }
            Method::OptIsSome => format!("{}.is_some", v[0]),
            Method::OptIsNone => format!("(!{}.is_some)", v[0]),
            Method::ResIsOk => format!("{}.is_ok", v[0]),
            Method::ResIsErr => format!("(!{}.is_ok)", v[0]),
            Method::OptUnwrapOr | Method::ResUnwrapOr => {
                format!("{}({}, {})", self.h(format!("{}__unwrap_or", tn)), v[0], v[1])
            }
            _ => unreachable!(),
        }
    }

    fn print(&mut self, newline: bool, failure: bool, pieces: &[String], args: &[Expr]) -> String {
        self.uses_stdio = true;
        let ops: Vec<Operand> = args.iter().map(Operand::value).collect();
        let vals = self.operands(&ops);
        let mut fmt = String::new();
        let mut cargs = Vec::new();
        let esc = |s: &str| s.replace('%', "%%");
        for (i, piece) in pieces.iter().enumerate() {
            fmt.push_str(&esc(piece));
            if i < args.len() {
                let a = &args[i];
                let v = &vals[i];
                match &a.ty {
                    Type::Num(k, u) => {
                        if k.is_float() {
                            // the sides of a failed comparison can be very close
                            fmt.push_str(match (failure, k.defaulted()) {
                                (false, _) => "%g",
                                (true, NumKind::F32) => testing::EXACT_F32,
                                (true, _) => testing::EXACT_F64,
                            });
                            self.uses_math = true;
                            cargs.push(format!("{}((double){})", self.h("tyrt_shown".into()), v));
                        } else if k.is_signed() {
                            fmt.push_str("%lld");
                            cargs.push(format!("(long long){}", v));
                        } else {
                            fmt.push_str("%llu");
                            cargs.push(format!("(unsigned long long){}", v));
                        }
                        if !u.is_dimensionless() {
                            fmt.push(' ');
                            fmt.push_str(&esc(&u.to_string()));
                        }
                    }
                    Type::Bool => {
                        fmt.push_str("%s");
                        cargs.push(format!("({} ? \"true\" : \"false\")", v));
                    }
                    Type::Str => {
                        fmt.push_str("%s");
                        cargs.push(v.clone());
                    }
                    Type::Enum(_) | Type::Fsm(_) => {
                        fmt.push_str("%s");
                        let f = self.h(format!("tyrt_name__{}", self.mangle(&a.ty)));
                        cargs.push(format!("{}({})", f, v));
                    }
                    _ => {}
                }
            }
        }
        if newline {
            fmt.push('\n');
        }
        if failure && !self.p.fns[self.fid].is_test_case() {
            // in a helper: also say which line of the test called it
            self.uses_from = true;
            fmt = fmt.replacen('\n', " %lu %lu\n", 1);
            cargs.splice(0..0, ["tyrt_from[0]".to_string(), "tyrt_from[1]".to_string()]);
        }
        if fmt.is_empty() {
            return "((void)0)".into(); // `print("")`; C compilers warn about it
        }
        let mut all = vec![c_str(&fmt)];
        all.extend(cargs);
        if failure {
            self.uses_failures = true;
            return format!("(void)(tyrt_failed() && printf({}) > 0)", all.join(", "));
        }
        format!("printf({})", all.join(", "))
    }

    fn if_expr(&mut self, c: &Expr, t: &Block, els: Option<&Expr>, ty: &Type) -> String {
        let cs = self.expr(c);
        let result =
            if matches!(ty, Type::Void | Type::Never | Type::Error) { None } else { Some(self.temp(ty, None)) };
        self.line(&format!("if ({}) {{", strip_parens(&cs)));
        self.indent += 1;
        self.block_stmts(t, result.as_deref());
        self.indent -= 1;
        match els {
            None => self.line("}"),
            Some(e) => {
                self.line("} else {");
                self.indent += 1;
                self.value_into(e, result.as_deref());
                self.indent -= 1;
                self.line("}");
            }
        }
        result.unwrap_or_default()
    }

    /// Evaluate `e`, assigning its value to `dest` if given, else as a statement.
    fn value_into(&mut self, e: &Expr, dest: Option<&str>) {
        if let ExprKind::Block(b) = &e.kind {
            self.block_stmts(b, dest);
            return;
        }
        let s = self.expr(e);
        match dest {
            Some(d) if !s.is_empty() && e.ty != Type::Never => self.line(&format!("{} = {};", d, s)),
            _ => self.stmt_str(e, s),
        }
    }

    fn pat_cond(&self, p: &Pat, s: &str, ty: &Type) -> Option<String> {
        match p {
            Pat::Wild | Pat::Bind(_) => None,
            Pat::Int(v) => Some(format!("{} == {}", s, int_lit(*v, ty.int_kind().unwrap_or(NumKind::I64)))),
            Pat::Bool(true) => Some(s.to_string()),
            Pat::Bool(false) => Some(format!("!{}", s)),
            Pat::Enum(v) => match ty {
                Type::Enum(i) => Some(format!("{} == {}", s, self.cn.variants[*i][*v])),
                _ => None,
            },
            Pat::Fsm(v) => match ty {
                Type::Fsm(i) => Some(format!("{} == {}", s, self.cn.states[*i][*v])),
                _ => None,
            },
            Pat::None => Some(format!("!{}.is_some", s)),
            Pat::Some(sub) => {
                let inner = match ty {
                    Type::Option(t) => self.pat_cond(sub, &format!("{}.value", s), t),
                    _ => None,
                };
                Some(match inner {
                    Some(c) => format!("{}.is_some && ({})", s, c),
                    None => format!("{}.is_some", s),
                })
            }
            Pat::Ok(sub) | Pat::Err(sub) => {
                let ok = matches!(p, Pat::Ok(_));
                let (field, t) = match ty {
                    Type::Result(a, b) => {
                        (if ok { "ok" } else { "err" }, if ok { (**a).clone() } else { (**b).clone() })
                    }
                    _ => ("ok", Type::Error),
                };
                let inner = self.pat_cond(sub, &format!("{}.{}", s, field), &t);
                let head = if ok { format!("{}.is_ok", s) } else { format!("!{}.is_ok", s) };
                Some(match inner {
                    Some(c) => format!("{} && ({})", head, c),
                    None => head,
                })
            }
        }
    }

    fn pat_binds(&mut self, p: &Pat, s: &str, ty: &Type) {
        match p {
            Pat::Bind(id) => {
                let decl = format!("{} {} = {};", self.cfield(ty), self.names[*id], s);
                self.line(&decl);
                self.silence(*id);
            }
            Pat::Some(sub) => {
                if let Type::Option(t) = ty {
                    let t = (**t).clone();
                    self.pat_binds(sub, &format!("{}.value", s), &t);
                }
            }
            Pat::Ok(sub) => {
                if let Type::Result(a, _) = ty {
                    let a = (**a).clone();
                    self.pat_binds(sub, &format!("{}.ok", s), &a);
                }
            }
            Pat::Err(sub) => {
                if let Type::Result(_, b) = ty {
                    let b = (**b).clone();
                    self.pat_binds(sub, &format!("{}.err", s), &b);
                }
            }
            _ => {}
        }
    }

    fn match_expr(&mut self, s: &Expr, arms: &[Arm], ty: &Type) -> String {
        let ss = self.expr(s);
        let scrut =
            if place_of(s).is_some() || matches!(s.kind, ExprKind::Const(_)) { ss } else { self.temp(&s.ty, Some(ss)) };
        let result =
            if matches!(ty, Type::Void | Type::Never | Type::Error) { None } else { Some(self.temp(ty, None)) };
        let n = arms.len();
        for (i, arm) in arms.iter().enumerate() {
            let cond = if i + 1 == n { None } else { self.pat_cond(&arm.pat, &scrut, &s.ty) };
            let head = match (i, &cond) {
                (0, Some(c)) => format!("if ({}) {{", c),
                (0, None) => "{".to_string(),
                (_, Some(c)) => format!("}} else if ({}) {{", c),
                (_, None) => "} else {".to_string(),
            };
            self.line(&head);
            self.indent += 1;
            self.pat_binds(&arm.pat, &scrut, &s.ty);
            self.value_into(&arm.body, result.as_deref());
            self.indent -= 1;
            if cond.is_none() {
                break;
            }
        }
        if n > 0 {
            self.line("}");
        }
        result.unwrap_or_default()
    }

    // ================================================================ statements
    fn stmt_str(&mut self, e: &Expr, s: String) {
        if s.is_empty() {
            return;
        }
        let direct = matches!(
            e.kind,
            ExprKind::Call(..)
                | ExprKind::Assign(..)
                | ExprKind::Transition(..)
                | ExprKind::Print { .. }
                | ExprKind::Trace(..)
        ) || matches!(e.kind, ExprKind::Method(m, ..) if m.mutates() || method_takes_ptr(m));
        if direct {
            self.line(&format!("{};", s));
        } else {
            self.line(&format!("(void)({});", strip_parens(&s)));
        }
    }

    /// The statements of `b`, assigning the value of its tail to `dest` if given.
    fn block_stmts(&mut self, b: &Block, dest: Option<&str>) {
        for s in &b.stmts {
            self.stmt(s);
        }
        // a tail that is never reached can have any type, so it is no value
        let dest = dest.filter(|_| b.ty != Type::Never);
        if let Some(t) = &b.tail {
            self.value_into(t, dest);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let(id, e) => {
                let lty = self.p.fns[self.fid].locals[*id].ty.clone();
                let v = self.expr(e);
                if matches!(lty, Type::Void | Type::Error) || e.ty == Type::Never || v.is_empty() {
                    self.stmt_str(e, v);
                    return;
                }
                let decl = format!("{} {} = {};", self.cfield(&lty), self.names[*id], v);
                self.line(&decl);
                self.silence(*id);
            }
            Stmt::Expr(e) => {
                let v = self.expr(e);
                self.stmt_str(e, v);
            }
            Stmt::While { cond, body, .. } => {
                if self.needs_stmts(cond) {
                    self.line("for (;;) {");
                    self.indent += 1;
                    let c = self.expr(cond);
                    self.line(&format!("if (!({})) {{ break; }}", strip_parens(&c)));
                } else {
                    let c = self.expr(cond);
                    self.line(&format!("while ({}) {{", strip_parens(&c)));
                    self.indent += 1;
                }
                self.block_stmts(body, None);
                self.indent -= 1;
                self.line("}");
            }
            Stmt::For { var, start, end, body, .. } => {
                let ty = self.p.fns[self.fid].locals[*var].ty.clone();
                let ct = self.cfield(&ty);
                let a = self.expr(start);
                let name = self.names[*var].clone();
                self.line("{");
                self.indent += 1;
                self.line(&format!("{} {} = {};", ct, name, a));
                let b = self.expr(end);
                let end_t = self.fresh();
                self.line(&format!("const {} {} = {};", ct, end_t, b));
                self.line(&format!("for (; {} < {}; {}++) {{", name, end_t, name));
                self.indent += 1;
                self.block_stmts(body, None);
                self.indent -= 1;
                self.line("}");
                self.indent -= 1;
                self.line("}");
            }
            Stmt::Critical { body, .. } => {
                // interrupts off; the fences stop the C compiler from moving
                // shared-memory accesses across the section boundaries
                self.uses_critical = true;
                let t = self.fresh();
                self.line("{");
                self.indent += 1;
                self.line(&format!("const uint32_t {} = tyrt_irq_save();", t));
                self.line("TYRT_FENCE();");
                self.block_stmts(body, None);
                self.line("TYRT_FENCE();");
                self.line(&format!("tyrt_irq_restore({});", t));
                self.indent -= 1;
                self.line("}");
            }
            Stmt::Loop { max, body, .. } => {
                match max {
                    Some(n) => {
                        let c = self.fresh();
                        let ct = if *n > u32::MAX as u64 { "uint64_t" } else { "uint32_t" };
                        self.line(&format!("for ({ct} {c} = 0; {c} < {n}u; {c}++) {{"));
                    }
                    None => self.line("for (;;) {"),
                }
                self.indent += 1;
                self.block_stmts(body, None);
                self.indent -= 1;
                self.line("}");
            }
        }
    }

    // ================================================================ functions
    /// The functions that C has to define, for the C compiler to compare with
    /// their definitions. Opt-in, since it refuses types that merely have the
    /// same size (`int` for an `int32_t` that is `long`), and outside the
    /// include guard, so that an earlier plain inclusion cannot disable it.
    fn expected_from_c(&self, guard: &str, out: &mut String) {
        let mut decls = String::new();
        let mut seen = HashSet::new();
        for (fid, f) in self.p.fns.iter().enumerate() {
            if !f.is_extern || !seen.insert(&f.name) {
                continue;
            }
            let proto = self.declaration(fid);
            if HEADER_RESERVED.contains(&f.name.as_str()) {
                // a name that C++ code cannot define
                let _ = writeln!(decls, "#ifndef __cplusplus\n{}\n#endif", proto);
            } else {
                let _ = writeln!(decls, "{}", proto);
            }
        }
        if self.p.fns.iter().filter_map(|f| f.body.as_ref()).any(has_critical) {
            decls.push_str("uint32_t tyrt_irq_save(void);\nvoid tyrt_irq_restore(uint32_t state);\n");
        }
        if decls.is_empty() {
            return;
        }
        let _ = write!(
            out,
            "\n/* Functions this program expects from C. Define TY_DECLARE_EXTERNS before\n   \
             including this file where they are defined, and the compiler checks them. */\n\
             #if defined(TY_DECLARE_EXTERNS) && !defined({guard}_EXTERNS)\n#define {guard}_EXTERNS\n\n\
             #ifdef __cplusplus\nextern \"C\" {{\n#endif\n\n{decls}\n\
             #ifdef __cplusplus\n}}\n#endif\n\n#endif /* {guard}_EXTERNS */\n"
        );
    }

    /// A prototype for the header, with the `where` clause as a comment.
    fn declaration(&self, fid: usize) -> String {
        let mut clauses = Vec::new();
        for c in &self.p.fns[fid].contracts {
            let def = &self.p.fsms[c.fsm];
            let entry = if c.entry == def.all_states() { "_".to_string() } else { def.show(c.entry) };
            let exit = c.exit.map(|e| format!(" -> {}", def.show(e))).unwrap_or_default();
            clauses.push(format!("{} in {}{}", c.shown, entry, exit));
        }
        let proto = self.signature(fid, None);
        if clauses.is_empty() {
            format!("{};", proto)
        } else {
            format!("/* where {} */\n{};", clauses.join(", "), proto)
        }
    }

    fn signature(&self, fid: usize, names: Option<&[String]>) -> String {
        let f = &self.p.fns[fid];
        let name = self.cn.fns[fid].clone();
        let ret = self.cty(&f.ret);
        let params: Vec<String> = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let pn = match names {
                    Some(n) => n[i].clone(),
                    None => cident(&p.name),
                };
                if p.mutable {
                    format!("{} *{}", self.cfield(&p.ty), pn)
                } else {
                    format!("{} {}", self.cfield(&p.ty), pn)
                }
            })
            .collect();
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        format!("{} {}({})", ret, name, params)
    }

    fn function(&mut self, fid: usize) {
        let f = &self.p.fns[fid];
        let Some(body) = &f.body else { return };
        self.fid = fid;
        self.tmp = 0;
        self.used_names.clear();
        self.names.clear();
        for g in &self.p.fns {
            if g.is_extern {
                self.used_names.insert(g.name.clone());
            }
        }
        for l in &f.locals {
            let base = cident(&l.name);
            let mut n = base.clone();
            let mut k = 1;
            while self.used_names.contains(&n) {
                n = format!("{}_{}", base, k);
                k += 1;
            }
            self.used_names.insert(n.clone());
            self.names.push(n);
        }
        let mut read = HashSet::new();
        visit_block(body, &mut |e| reads(e, &f.locals, &mut read));
        self.unread =
            (0..f.locals.len()).filter(|i| !read.contains(i) && f.locals[*i].kind != LocalKind::ForVar).collect();
        let sig = self.signature(fid, Some(&self.names.clone()));
        self.line(&format!("{} {{", sig));
        self.indent += 1;
        for i in 0..f.params.len() {
            self.silence(i);
        }
        for s in &body.stmts {
            self.stmt(s);
        }
        if let Some(t) = &body.tail {
            let v = self.expr(t);
            // in a body that has left already, the tail is not what it returns
            if f.ret == Type::Void || body.ty == Type::Never || v.is_empty() {
                self.stmt_str(t, v);
            } else {
                self.line(&format!("return {};", v));
            }
        }
        self.indent -= 1;
        self.line("}\n");
    }
}

fn strip_parens(s: &str) -> &str {
    if s.starts_with('(') && s.ends_with(')') {
        // only strip if the outer parens match each other
        let inner = &s[1..s.len() - 1];
        let mut depth = 0i32;
        for c in inner.chars() {
            if c == '(' {
                depth += 1;
            } else if c == ')' {
                depth -= 1;
                if depth < 0 {
                    return s;
                }
            }
        }
        if depth == 0 {
            return inner;
        }
    }
    s
}

fn method_takes_ptr(m: Method) -> bool {
    matches!(
        m,
        Method::ArrGet
            | Method::ArrSet
            | Method::RbGet
            | Method::RbPush
            | Method::RbLatest
            | Method::RbAverage
            | Method::RbClear
    )
}

fn is_zero(e: &Expr, p: &Program) -> bool {
    match &e.kind {
        ExprKind::Int(0) | ExprKind::Bool(false) | ExprKind::None | ExprKind::RingNew => true,
        ExprKind::Float(v) => *v == 0.0 && v.is_sign_positive(),
        ExprKind::FsmNew(i) => p.fsms[*i].initial == 0,
        ExprKind::EnumVariant(_, 0) | ExprKind::FsmState(_, 0) => true,
        ExprKind::StructLit(_, fs) => fs.iter().all(|f| is_zero(f, p)),
        ExprKind::ArrayLit(xs) => xs.iter().all(|x| is_zero(x, p)),
        ExprKind::ArrayRepeat(x, _) => is_zero(x, p),
        _ => false,
    }
}

/// Whether a C compiler sees a constant in the code generated for `e`.
fn is_constant(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Const(_) => true,
        ExprKind::Field(x, _) | ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Convert(x, _) => is_constant(x),
        ExprKind::Index(x, y) | ExprKind::Binary(_, x, y) => is_constant(x) && is_constant(y),
        ExprKind::Method(Method::Value, x, _) => is_constant(x),
        ExprKind::Builtin(_, xs) => xs.iter().all(is_constant),
        _ => false,
    }
}

fn collect_expr_types(e: &Expr, out: &mut Vec<Type>) {
    out.push(e.ty.clone());
    if let ExprKind::Try(x) = &e.kind {
        out.push(x.ty.clone());
    }
    visit_children(e, &mut |c| collect_expr_types(c, out));
}

fn const_init(g: &Gen, v: &ConstVal, t: &Type) -> String {
    match (v, t) {
        (ConstVal::Int(i), Type::Num(k, _)) => int_lit(*i, *k),
        (ConstVal::Float(f), Type::Num(k, _)) => float_lit(*f, *k),
        (ConstVal::Int(i), _) => i.to_string(),
        (ConstVal::Float(f), _) => float_lit(*f, NumKind::F64),
        (ConstVal::Bool(b), _) => (if *b { "true" } else { "false" }).into(),
        (ConstVal::Enum(i), Type::Enum(e)) => g.cn.variants[*e][*i].clone(),
        (ConstVal::Enum(i), Type::Fsm(f)) => g.cn.states[*f][*i].clone(),
        (ConstVal::Struct(vs), Type::Struct(s)) => {
            let fields: Vec<String> = g.p.structs[*s]
                .fields
                .iter()
                .zip(vs)
                .map(|((n, ft), v)| format!(".{} = {}", cident(n), const_init(g, v, ft)))
                .collect();
            format!("{{ {} }}", fields.join(", "))
        }
        (ConstVal::Array(vs), Type::Array(e, _)) => {
            let items: Vec<String> = vs.iter().map(|v| const_init(g, v, e)).collect();
            format!("{{ .data = {{ {} }} }}", items.join(", "))
        }
        (ConstVal::None, _) => "{ .is_some = false }".into(),
        (ConstVal::EmptyRing, _) => "{ .head = 0u, .len = 0u }".into(),
        (ConstVal::Some(x), Type::Option(t)) => format!("{{ .is_some = true, .value = {} }}", const_init(g, x, t)),
        _ => "0".into(),
    }
}

/// Runtime helpers giving integer arithmetic Tachyon's defined semantics.
/// Returned as (name, definition); only used helpers are emitted.
fn prelude() -> Vec<(String, String)> {
    let mut hs: Vec<(String, String)> = Vec::new();
    let mut add = |name: String, def: String| hs.push((name, def + "\n"));
    for k in INT_KINDS {
        let t = kind_c(k);
        let n = kind_name(k);
        let bits = k.size() * 8;
        let u = if bits == 64 { "uint64_t" } else { "uint32_t" };
        let m = bits - 1;
        add(
            format!("tyrt_add_{n}"),
            format!("static inline {t} tyrt_add_{n}({t} a, {t} b) {{ return ({t})(({u})a + ({u})b); }}"),
        );
        add(
            format!("tyrt_sub_{n}"),
            format!("static inline {t} tyrt_sub_{n}({t} a, {t} b) {{ return ({t})(({u})a - ({u})b); }}"),
        );
        add(
            format!("tyrt_mul_{n}"),
            format!("static inline {t} tyrt_mul_{n}({t} a, {t} b) {{ return ({t})(({u})a * ({u})b); }}"),
        );
        add(
            format!("tyrt_neg_{n}"),
            format!("static inline {t} tyrt_neg_{n}({t} a) {{ return ({t})(({u})0 - ({u})a); }}"),
        );
        add(format!("tyrt_not_{n}"), format!("static inline {t} tyrt_not_{n}({t} a) {{ return ({t})~a; }}"));
        add(
            format!("tyrt_shl_{n}"),
            format!("static inline {t} tyrt_shl_{n}({t} a, uint32_t s) {{ return ({t})(({u})a << (s & {m}u)); }}"),
        );
        add(
            format!("tyrt_shr_{n}"),
            format!("static inline {t} tyrt_shr_{n}({t} a, uint32_t s) {{ return ({t})(a >> (s & {m}u)); }}"),
        );
        if k.is_signed() {
            let min = format!("INT{}_MIN", bits);
            let max = format!("INT{}_MAX", bits);
            let lo = format!("{:.1}", -(2f64.powi(bits as i32 - 1)));
            let hi = format!("{:.1}", 2f64.powi(bits as i32 - 1) - if bits == 64 { 0.0 } else { 1.0 });
            add(format!("tyrt_div_{n}"), format!("static inline {t} tyrt_div_{n}({t} a, {t} b) {{ if (b == 0) {{ return 0; }} if (a == {min} && b == -1) {{ return a; }} return ({t})(a / b); }}"));
            add(format!("tyrt_rem_{n}"), format!("static inline {t} tyrt_rem_{n}({t} a, {t} b) {{ if (b == 0 || b == -1) {{ return 0; }} return ({t})(a % b); }}"));
            add(
                format!("tyrt_abs_{n}"),
                format!("static inline {t} tyrt_abs_{n}({t} a) {{ return a < 0 ? tyrt_neg_{n}(a) : a; }}"),
            );
            add(format!("tyrt_f2i_{n}"), format!("static inline {t} tyrt_f2i_{n}(double x) {{ if (x != x) {{ return 0; }} if (x <= {lo}) {{ return {min}; }} if (x >= {hi}) {{ return {max}; }} return ({t})x; }}"));
        } else {
            let max = format!("UINT{}_MAX", bits);
            let hi = format!("{:.1}", 2f64.powi(bits as i32) - if bits == 64 { 0.0 } else { 1.0 });
            add(
                format!("tyrt_div_{n}"),
                format!("static inline {t} tyrt_div_{n}({t} a, {t} b) {{ return b == 0 ? 0 : ({t})(a / b); }}"),
            );
            add(
                format!("tyrt_rem_{n}"),
                format!("static inline {t} tyrt_rem_{n}({t} a, {t} b) {{ return b == 0 ? 0 : ({t})(a % b); }}"),
            );
            add(format!("tyrt_abs_{n}"), format!("static inline {t} tyrt_abs_{n}({t} a) {{ return a; }}"));
            add(format!("tyrt_f2i_{n}"), format!("static inline {t} tyrt_f2i_{n}(double x) {{ if (!(x > 0.0)) {{ return 0; }} if (x >= {hi}) {{ return {max}; }} return ({t})x; }}"));
        }
    }
    for k in INT_KINDS.iter().copied().chain([NumKind::F32, NumKind::F64]) {
        let t = kind_c(k);
        let n = kind_name(k);
        add(
            format!("tyrt_min_{n}"),
            format!("static inline {t} tyrt_min_{n}({t} a, {t} b) {{ return a < b ? a : b; }}"),
        );
        add(
            format!("tyrt_max_{n}"),
            format!("static inline {t} tyrt_max_{n}({t} a, {t} b) {{ return a > b ? a : b; }}"),
        );
        add(
            format!("tyrt_clamp_{n}"),
            format!(
                "static inline {t} tyrt_clamp_{n}({t} x, {t} lo, {t} hi) {{ return x < lo ? lo : (x > hi ? hi : x); }}"
            ),
        );
    }
    for k in [NumKind::F32, NumKind::F64] {
        let (t, n) = (kind_c(k), kind_name(k));
        add(format!("tyrt_sub_{n}"), format!("static inline {t} tyrt_sub_{n}({t} a, {t} b) {{ return a - b; }}"));
    }
    // the sign of a NaN depends on the C compiler
    add("tyrt_shown".into(), "static inline double tyrt_shown(double x) { return x != x ? (double)NAN : x; }".into());
    hs
}

/// Keeps the C compiler from changing floating-point results: GCC (outside
/// `-std=c11`) and Clang fuse `a * b + c` into one rounding step, and fast-math
/// deletes the NaN checks that keep float→int casts defined.
const IEEE_ONLY: &str = "\
/* ---- floating point: every operation rounds once, as specified ---- */
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error \"Tachyon code needs IEEE arithmetic: build it without -ffast-math and -ffinite-math-only\"
#endif
#if defined(__clang__) || !defined(__GNUC__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__FP_FAST_FMA) || defined(__FP_FAST_FMAF)
#pragma GCC optimize(\"fp-contract=off\")
#endif

";

/// Generate the complete C11 translation unit for a verified program.
pub fn generate(p: &Program, opts: &CodegenOptions) -> String {
    let (p, emit_main) = (p.clone(), opts.emit_main);
    crate::driver::with_stack(move || generate_here(&p, &CodegenOptions { emit_main }, &[]))
}

/// The same with a `main` that runs the test whose number it gets.
pub fn generate_tests(p: &Program, tests: &[usize]) -> String {
    let (p, tests) = (p.clone(), tests.to_vec());
    crate::driver::with_stack(move || generate_here(&p, &CodegenOptions { emit_main: false }, &tests))
}

fn generate_here(p: &Program, opts: &CodegenOptions, tests: &[usize]) -> String {
    let mut g = Gen {
        cn: CNames::new(p),
        p,
        type_order: Vec::new(),
        type_seen: HashSet::new(),
        uses_math: false,
        uses_stdio: false,
        uses_failures: false,
        uses_from: false,
        uses_trace: false,
        used_consts: HashSet::new(),
        used_statics: HashSet::new(),
        uses_critical: false,
        out: String::new(),
        indent: 0,
        names: Vec::new(),
        used_names: HashSet::new(),
        tmp: 0,
        fid: 0,
        unread: HashSet::new(),
        used_helpers: HashSet::new(),
    };
    g.collect_types();
    // function bodies first (to learn which features/consts are used)
    for fid in 0..p.fns.len() {
        g.function(fid);
    }
    let bodies = std::mem::take(&mut g.out);
    // constants may reference other constants only via folded values
    let mut used: Vec<usize> = g.used_consts.iter().copied().collect();
    used.sort_unstable();

    let mut out = String::new();
    out.push_str("/* Generated by tyc (Tachyon compiler). Do not edit.\n");
    out.push_str(" * Units are erased; all static proofs were discharged at compile time. */\n");
    out.push_str("#include <stdint.h>\n#include <stdbool.h>\n");
    if g.uses_math {
        out.push_str("#include <math.h>\n");
    }
    if g.uses_stdio || !tests.is_empty() {
        out.push_str("#include <stdio.h>\n");
    }
    if !tests.is_empty() {
        out.push_str("#include <stdlib.h>\n");
    }
    out.push('\n');
    let after_includes = out.len();
    out.push_str("/* ---- types ---- */\n");
    let mut type_helpers = Vec::new();
    for t in g.type_order.clone() {
        g.emit_type(&t, &mut out, &mut type_helpers);
    }
    let mut helpers = prelude();
    helpers.extend(type_helpers);
    let used_helpers: Vec<&(String, String)> = helpers.iter().filter(|(n, _)| g.used_helpers.contains(n)).collect();
    if !used_helpers.is_empty() {
        out.push_str("/* ---- runtime helpers (defined semantics: wrapping, total division, saturation) ---- */\n");
        for (_, d) in used_helpers {
            out.push_str(d);
        }
        out.push('\n');
    }
    if g.uses_failures || !tests.is_empty() {
        let _ = write!(
            out,
            "/* ---- tests: counts a failed `assert`, and says whether to report it ---- */\n\
             static unsigned long tyrt_failures;\n\
             static inline bool tyrt_failed(void) {{ return ++tyrt_failures <= {}u; }}\n\n",
            testing::MAX_REPORTS
        );
    }
    if g.uses_from {
        out.push_str("/* where the test called a helper */\nstatic unsigned long tyrt_from[2];\n\n");
    }
    if g.uses_trace {
        out.push_str(
            "/* ---- real-time trace ring: lock-free, fixed size, never blocks ----\n \
             * TYRT_TRACE_NEXT() adds 1 to tyrt_trace_head and returns the old value. It\n \
             * reserves a slot, so it must be atomic: an interrupt handler may trace too. */\n\
             #if defined(TYRT_TRACE_NEXT)\n\
             /* supplied by the port */\n\
             uint32_t tyrt_trace_head;\n\
             #elif !defined(__STDC_NO_ATOMICS__)\n\
             #include <stdatomic.h>\n\
             _Atomic uint32_t tyrt_trace_head;\n\
             #define TYRT_TRACE_NEXT() atomic_fetch_add_explicit(&tyrt_trace_head, 1u, memory_order_relaxed)\n\
             #else\n\
             #error \"no <stdatomic.h>: define TYRT_TRACE_NEXT() as an atomic increment of tyrt_trace_head\"\n\
             #endif\n\
             #ifdef TY_TRACE_ECHO\n\
             #include <math.h>\n\
             #include <stdio.h>\n\
             /* whole numbers in full */\n\
             static void tyrt_trace_echo(const char *tag, double value) {\n    \
             double size = fabs(value);\n    \
             bool whole = size < 9007199254740992.0 ? value == (double)(int64_t)value : size <= 18446744073709551616.0;\n    \
             printf(whole ? \"[trace] %s = %.0f\\n\" : \"[trace] %s = %g\\n\", tag, value != value ? (double)NAN : value);\n\
             }\n\
             #endif\n\
             typedef struct tyrt_trace_rec { const char *tag; double value; } tyrt_trace_rec;\n\
             tyrt_trace_rec tyrt_trace_ring[64];\n\
             static inline void tyrt_trace(const char *tag, double value) {\n    \
             uint32_t n = TYRT_TRACE_NEXT();\n    \
             tyrt_trace_ring[n & 63u] = (tyrt_trace_rec){ .tag = tag, .value = value };\n\
             #ifdef TY_TRACE_ECHO\n    \
             tyrt_trace_echo(tag, value);\n\
             #endif\n\
             }\n\n",
        );
    }
    if g.uses_critical {
        out.push_str(
            "/* ---- critical sections: interrupt masking supplied by the platform port ---- */\n\
             #if defined(TYRT_FENCE)\n\
             /* supplied by the port */\n\
             #elif !defined(__STDC_NO_ATOMICS__)\n\
             #include <stdatomic.h>\n\
             #define TYRT_FENCE() atomic_signal_fence(memory_order_seq_cst)\n\
             #else\n\
             #error \"no <stdatomic.h>: define TYRT_FENCE() as a compiler memory barrier\"\n\
             #endif\n\
             #ifdef TY_HOST\n\
             static inline uint32_t tyrt_irq_save(void) { return 0u; }\n\
             static inline void tyrt_irq_restore(uint32_t state) { (void)state; }\n\
             #else\n\
             /* e.g. Cortex-M: { uint32_t p = __get_PRIMASK(); __disable_irq(); return p; } / __set_PRIMASK(state) */\n\
             uint32_t tyrt_irq_save(void);\n\
             void tyrt_irq_restore(uint32_t state);\n\
             #endif\n\n",
        );
    }
    let mut used_statics: Vec<usize> = g.used_statics.iter().copied().collect();
    used_statics.sort_unstable();
    if !used_statics.is_empty() {
        out.push_str("/* ---- shared state (`static mut`; races excluded by the static proof) ---- */\n");
        for id in used_statics {
            let st = &p.statics[id];
            let _ = writeln!(
                out,
                "static {} {} = {};",
                g.cfield(&st.ty),
                g.cn.statics[id],
                const_init(&g, &st.value, &st.ty)
            );
        }
        out.push('\n');
    }
    if !used.is_empty() {
        out.push_str("/* ---- constants (folded at compile time) ---- */\n");
        for id in used {
            let c = &p.consts[id];
            let _ = writeln!(
                out,
                "static const {} {} = {};",
                g.cfield(&c.ty),
                g.cn.consts[id],
                const_init(&g, &c.value, &c.ty)
            );
        }
        out.push('\n');
    }
    let isrs: Vec<usize> = (0..p.fns.len()).filter(|&i| p.fns[i].attrs.isr_priority.is_some()).collect();
    if !isrs.is_empty() {
        out.push_str("/* ---- interrupt handlers (install in the vector table at these priorities) ---- */\n");
        for fid in isrs {
            let _ = writeln!(
                out,
                "#define TY_ISR_{}_PRIORITY {}u",
                g.cn.task_macro(fid),
                p.fns[fid].attrs.isr_priority.unwrap_or(0)
            );
        }
        out.push('\n');
    }
    let tasks: Vec<usize> = (0..p.fns.len()).filter(|&i| p.fns[i].attrs.is_task).collect();
    if !tasks.is_empty() {
        out.push_str("/* ---- periodic tasks (wire these into your RTOS / timer ISR) ---- */\n");
        for fid in tasks {
            let hz = p.fns[fid].attrs.task_rate_hz.unwrap_or(0.0);
            let up = g.cn.task_macro(fid);
            let _ = writeln!(out, "#define TY_TASK_{}_RATE_HZ {}", up, float_lit(hz, NumKind::F64));
            let _ = writeln!(out, "#define TY_TASK_{}_PERIOD_US {}u", up, (1e6 / hz).round() as u64);
        }
        out.push('\n');
    }
    out.push_str("/* ---- prototypes ---- */\n");
    let mut seen_ext: HashMap<String, ()> = HashMap::new();
    for (fid, f) in p.fns.iter().enumerate() {
        if f.is_extern && seen_ext.insert(f.name.clone(), ()).is_some() {
            continue;
        }
        let _ = writeln!(out, "{};", g.signature(fid, None));
    }
    out.push_str("\n/* ---- functions ---- */\n");
    out.push_str(&bodies);
    if opts.emit_main {
        if let Some(m) = p.main {
            if p.fns[m].ret == Type::Void {
                let _ = write!(out, "int main(void) {{\n    {}();\n    return 0;\n}}\n", g.cn.fns[m]);
            } else {
                let _ = write!(out, "int main(void) {{\n    return (int){}();\n}}\n", g.cn.fns[m]);
            }
        }
    }
    if !tests.is_empty() {
        out.push_str("int main(int argc, char **argv) {\n    (void)setvbuf(stdout, NULL, _IOLBF, BUFSIZ);\n");
        out.push_str("    switch (argc > 1 ? atoi(argv[1]) : -1) {\n");
        for (i, t) in tests.iter().enumerate() {
            let _ = writeln!(out, "    case {}: {}(); break;", i, g.cn.fns[*t]);
        }
        let _ = write!(
            out,
            "    default: return 2;\n    }}\n    if (tyrt_failures > {max}u) {{\n        \
             printf(\"\\001+%lu\\n\", tyrt_failures - {max}u);\n    }}\n    \
             return tyrt_failures ? {} : {};\n}}\n",
            testing::BAD,
            testing::GOOD,
            max = testing::MAX_REPORTS,
        );
    }
    if out.contains("float") || out.contains("double") {
        out.insert_str(after_includes, IEEE_ONLY);
    }
    out
}

/// The include guard of the header `file`: `API_H` for `api.h`.
pub fn header_guard(file: &str) -> String {
    let mut g = String::new();
    for c in file.chars() {
        match c {
            _ if c.is_ascii_alphanumeric() => g.push(c.to_ascii_uppercase()),
            _ if c.is_ascii() => g.push('_'),
            // told apart, so that two such headers can be used together
            _ => {
                let _ = write!(g, "U{:X}", c as u32);
            }
        }
    }
    if g.starts_with(|c: char| c.is_ascii_uppercase()) {
        g
    } else {
        format!("TY_{}", g)
    }
}

/// A C header, usable from C++, declaring the program's types and exported
/// functions.
pub fn header(p: &Program, guard: &str) -> String {
    let mut g = Gen {
        cn: CNames::new(p),
        p,
        type_order: Vec::new(),
        type_seen: HashSet::new(),
        uses_math: false,
        uses_stdio: false,
        uses_failures: false,
        uses_from: false,
        uses_trace: false,
        used_consts: HashSet::new(),
        used_statics: HashSet::new(),
        uses_critical: false,
        out: String::new(),
        indent: 0,
        names: Vec::new(),
        used_names: HashSet::new(),
        tmp: 0,
        fid: 0,
        unread: HashSet::new(),
        used_helpers: HashSet::new(),
    };
    g.collect_types();
    let mut out = String::new();
    let _ = writeln!(out, "/* Generated by tyc. Do not edit. */\n#ifndef {g}\n#define {g}\n", g = guard);
    out.push_str("#include <stdint.h>\n#include <stdbool.h>\n\n");
    let mut helpers = Vec::new();
    for t in g.type_order.clone() {
        g.emit_type(&t, &mut out, &mut helpers);
    }
    for fid in (0..p.fns.len()).filter(|&i| p.fns[i].attrs.isr_priority.is_some()) {
        let prio = p.fns[fid].attrs.isr_priority.unwrap_or(0);
        let _ = writeln!(out, "#define TY_ISR_{}_PRIORITY {}u", g.cn.task_macro(fid), prio);
    }
    for fid in (0..p.fns.len()).filter(|&i| p.fns[i].attrs.is_task) {
        let hz = p.fns[fid].attrs.task_rate_hz.unwrap_or(0.0);
        let up = g.cn.task_macro(fid);
        let _ = writeln!(out, "#define TY_TASK_{}_RATE_HZ {}", up, float_lit(hz, NumKind::F64));
        let _ = writeln!(out, "#define TY_TASK_{}_PERIOD_US {}u", up, (1e6 / hz).round() as u64);
    }
    out.push_str("\n#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n");
    for (fid, f) in p.fns.iter().enumerate() {
        if !f.is_extern {
            let _ = writeln!(out, "{}", g.declaration(fid));
        }
    }
    out.push_str("\n#ifdef __cplusplus\n}\n#endif\n");
    let _ = writeln!(out, "\n#endif /* {} */", guard);
    g.expected_from_c(guard, &mut out);
    out
}

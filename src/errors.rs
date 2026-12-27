//! The stable error-code catalog used by `tyc explain <CODE>`.

pub struct ErrorInfo {
    pub code: &'static str,
    pub title: &'static str,
    pub explanation: &'static str,
}

macro_rules! catalog {
    ($( $code:literal => $title:literal : $expl:literal ),* $(,)?) => {
        pub const CATALOG: &[ErrorInfo] = &[
            $( ErrorInfo { code: $code, title: $title, explanation: $expl } ),*
        ];
    };
}

catalog! {
    // ---- lexical & syntax ------------------------------------------------
    "E0001" => "unexpected character":
        "The lexer met a character that cannot start any Tachyon token.",
    "E0002" => "unterminated literal or comment":
        "A string literal or block comment was not closed before end of file, or a string has\n\
         an escape sequence that does not exist or a NUL character, which would end it in C.",
    "E0003" => "malformed numeric literal":
        "A numeric literal is out of range or has an invalid digit/exponent.",
    "E0101" => "syntax error":
        "The parser expected a different token. The message names what was expected.",
    "E0102" => "invalid attribute":
        "Unknown attribute, attribute on the wrong item, or malformed attribute arguments.\n\
         Known attributes: @realtime, @stack_max(BYTES), @wcet_max(CYCLES),\n\
         @task(rate = F[Hz]), @isr(priority = N), @test.",
    // ---- names -----------------------------------------------------------
    "E1001" => "undefined name":
        "A variable, constant, function or variant was referenced but never declared in scope.",
    "E1002" => "duplicate definition":
        "Two items, fields, parameters, variants or fsm states share the same name. Also\n\
         reported if a type implements the same trait twice, whatever its arguments.",
    "E1003" => "undefined type":
        "A type name does not refer to a primitive, struct, enum, fsm or built-in container, or\n\
         an `impl` block names a type that is not declared in the same module. Also reported\n\
         for the wrong number or kind of generic arguments (`Pid<f32, [m]>`), for an unknown\n\
         bound or trait, for an `impl` that does not repeat the parameters of its generic\n\
         type, and for a trait that is used as a type: `fn f<S: Sensor>(s: S)` takes any type\n\
         that implements it. Only structs, enums and state machines implement traits.",
    "E1004" => "unknown, missing or duplicate field":
        "A struct literal or field access names a field the struct does not have, omits a\n\
         field, or initialises a field twice.",
    "E1005" => "unknown unit":
        "A unit annotation names an unknown unit symbol. See SPEC.md section 3 for the table.",
    "E1006" => "unknown method":
        "The receiver type has no built-in or `impl` method of that name, or the function\n\
         is an associated function (no `self`), which is called as `Type::f(..)`. Also\n\
         reported if two traits of the type have it: name one, as in `Sensor::read(mut x)`.",
    "E1007" => "wrong number of arguments":
        "A call passes a different number of arguments than the callee declares.",
    "E1008" => "reserved identifier":
        "Identifiers containing `__` are reserved for the compiler's C name mangling, and\n\
         `extern \"C\"` functions may not use the `ty` prefixes the compiler emits, be called\n\
         `main`, or have the name of a C keyword.",
    "E1009" => "unresolved module":
        "An `import` names a module whose file does not exist (`import a::b;` loads `a/b.ty`\n\
         relative to the root file's directory, or to that of `tachyon.toml`; if `a` is a\n\
         package, `b.ty` in that package), or a path uses a module name that was not imported\n\
         in this file.",
    "E1010" => "private item":
        "An item of another module is used but not declared `pub` there. Items are private to\n\
         their module unless marked `pub`.",
    // ---- types & units ---------------------------------------------------
    "E2001" => "type mismatch":
        "An expression's type differs from the type required by its context.\n\
         Tachyon performs no implicit numeric conversions; use `as`.",
    "E2002" => "unit mismatch between operands":
        "`+`, `-`, `%`, comparisons, `min`, `max` and `clamp` require operands with the same\n\
         dimension AND the same scale. `1.0[m] + 50.0[cm]` is rejected: convert explicitly\n\
         with `.to[m]()`.",
    "E2003" => "unit mismatch at a typed boundary":
        "A value with one unit was passed, returned, assigned or bound where another unit is\n\
         declared, e.g. `f32[deg]` where `f32[rad]` is expected (trig functions require rad).\n\
         Convert explicitly with `.to[unit]()`.",
    "E2004" => "square root of a non-square unit":
        "`sqrt` halves every dimension exponent; an odd exponent (or a non-square scale)\n\
         has no physical square root.",
    "E2005" => "invalid unit conversion":
        "`.to[u]()` only rescales between units of identical dimension; integer conversions\n\
         must have an exact integer factor.",
    "E2006" => "unit on a non-unit type":
        "Units may only annotate f32, f64, i32 and i64.",
    "E2007" => "unit out of range":
        "A unit's exponents are limited to -127..=127 and its scale factor to an exact ratio of\n\
         127-bit integers. Convert to base units with `.to[..]()` before combining further.",
    "E2008" => "cannot infer type":
        "`None`, `Ok(..)`, `Err(..)`, `RingBuf::new()` and empty arrays need an expected type\n\
         from an annotation, parameter or return type. The arguments of a generic function or\n\
         struct are found from the values passed to it and then from the expected type; write\n\
         them out (`f::<f32[m], 8>(..)`) if those do not settle all of them.",
    "E2009" => "non-exhaustive match":
        "A `match` over an enum, bool, Option or Result does not cover every case.\n\
         Add the missing arms or a `_` arm.",
    "E2010" => "invalid `?` operator":
        "`?` applies to Option/Result inside a function returning a compatible Option/Result\n\
         (same error type for Result).",
    "E2011" => "unsupported operation for type":
        "The operator, builtin or formatting directive is not defined for this type.",
    "E2012" => "invalid cast":
        "`as` converts only between numeric types (units are preserved or must match).",
    "E2013" => "missing return value":
        "A function with a non-unit return type can reach its end without returning a value.",
    "E2014" => "not a compile-time constant":
        "Constant initialisers, array sizes and repeat counts must be evaluable at compile time.",
    "E2015" => "format string mismatch":
        "The number of `{}` placeholders differs from the number of arguments, or the format\n\
         is not a string literal. Also reported if a text for `print` or a tag for `trace` is\n\
         longer than the 4095 bytes that every C compiler accepts.",
    "E2016" => "recursive type has infinite size":
        "A struct contains itself by value (directly or through containers).",
    "E2017" => "invalid program entry point":
        "`fn main` must take no parameters and return `()` or `i32`.",
    "E2018" => "operand never produces a value":
        "An expression that always leaves the function or loop (`return`, `break`, `continue`)\n\
         is used where a value is needed. Write it as a statement of its own.",
    "E2019" => "generic argument breaks a bound":
        "A type parameter with a bound accepts only some types: `T: Num` any number, `Signed`\n\
         signed integers and floats, `Int` integers, `Float` f32 and f64. `T: Float[1]` also\n\
         fixes the unit. `S: Sensor` accepts the types with an `impl Sensor for ..`. In a\n\
         generic function, the caller's own parameter needs a bound that is at least as strict.\n\
         `()` and `str` are never generic arguments.",
    "E2020" => "endless generic instances":
        "Each use of a generic item with new arguments makes a new instance of it. An item that\n\
         uses itself with ever larger arguments (`f([x, x])` inside `f(x)`) would need\n\
         infinitely many.",
    "E2021" => "implementation does not match the trait":
        "An `impl Trait for Type` block defines every function of the trait that has no\n\
         default, and no others. Each takes and returns what the trait says, with the same\n\
         `mut`, and promises at least as much: `@realtime` if the trait has it, limits for\n\
         `@stack_max` and `@wcet_max` that are no higher, and `where` clauses that accept every\n\
         state the trait allows and leave none that it excludes.",
    "E2022" => "recursion that can never return":
        "A function that calls itself, directly or through others, needs a path that returns\n\
         without doing so. Here every path leads to that call again, or to an endless loop or C's\n\
         `exit` or `abort`. Conditions that cannot be true, or cannot be false, are taken into\n\
         account. Return before the recursive call, or use `loop` for work that never ends.",
    // ---- memory safety ---------------------------------------------------
    "E3001" => "exclusivity violation":
        "Law of Exclusivity: while a place is passed as `mut`, no other argument of the same\n\
         call may access an overlapping place (`swap(mut a, mut a)`, `update(mut s, s.x)`).\n\
         Disjoint struct fields (`f(mut s.a, s.b)`) are allowed. A static that is passed\n\
         `mut` may not be used by its own name either while the call runs: not by the\n\
         called function, nor by a function that another argument calls.",
    "E3002" => "mutation of an immutable place":
        "Only `let mut` bindings and `mut` parameters may be assigned or passed as `mut`.",
    "E3003" => "`mut` marker mismatch":
        "A `mut` parameter must receive `mut place` at the call site, and `mut` may only be\n\
         written for `mut` parameters. The argument must be a place (variable/field/element).",
    "E3004" => "constant index out of bounds":
        "An index known at compile time lies outside `0..N` of an `Array<T, N>`.",
    "E3005" => "index not provably in bounds":
        "`[]` indexing is allowed only when the index is proven to be in range. The proof follows\n\
         integer variables through assignments, conditions and loops, so checking a variable\n\
         first is enough: `if i >= 0 && i < 8 { xs[i] }`. So is `xs[clamp(i, 0, 7)]`, or `% 8` on\n\
         an unsigned index. Fields and statics are not followed: copy them into a variable.\n\
         Otherwise use `.get(i)` (returns `Option<T>`) or `.set(i, v)`.",
    "E3006" => "invalid assignment target":
        "Only variables, fields and array elements can be assigned.",
    // ---- real-time verifier ----------------------------------------------
    "E3007" => "index of a `mut` place is not settled":
        "The index of a place that is passed `mut` has a side effect, or another argument may\n\
         change it. Put the index into a variable first.",
    "E4001" => "recursion in real-time code":
        "Functions marked @realtime/@stack_max/@task, and everything they call, must form an\n\
         acyclic call graph so that stack depth is statically bounded.",
    "E4002" => "call to non-real-time function":
        "Real-time functions may only call other @realtime functions, real-time-safe builtins\n\
         and `@realtime extern \"C\"` functions.",
    "E4003" => "unbounded loop in real-time code":
        "`while` and bare `loop` are forbidden in real-time code. Use `for i in A..B` with\n\
         compile-time constant bounds or `loop(max = N) { .. }`.",
    "E4004" => "allocation, blocking I/O or untrusted FFI in real-time code":
        "print/println may block and allocate inside libc; `extern \"C\"` functions are untrusted\n\
         unless marked @realtime. Use `trace(tag, value)` for real-time logging.",
    "E4005" => "stack budget exceeded":
        "The worst-case stack depth of the call DAG rooted at a @stack_max(N) function\n\
         exceeds N bytes under the target's frame model. The diagnostic lists the offending\n\
         call chain with a per-function byte breakdown.",
    "E4006" => "invalid real-time attribute":
        "@stack_max and @wcet_max need a positive integer (bytes / cycles); @isr needs\n\
         `priority = N` (1..=255),\n\
         takes no parameters and returns `()`; @task needs `rate = X[Hz]` with a\n\
         frequency unit and a positive rate; a task takes no parameters or a single `mut`\n\
         state parameter, and returns `()`.",
    "E4007" => "program stack too small":
        "With `--stack-size N`: `main`, one task of each rate and one handler of each priority\n\
         can all be on the stack at once, each interrupted at its deepest point, and together\n\
         they may need more than N bytes. Also reported if a part has no bound.",
    // ---- verified FSMs ---------------------------------------------------
    "E4101" => "illegal state transition":
        "`place -> State` is only legal if EVERY state the place may hold at that program point\n\
         (from flow analysis) declares `State` as a successor. Narrow with `match` or `==`.",
    "E4102" => "unreachable state":
        "A declared state cannot be reached from the fsm's initial state.",
    "E4103" => "unintended sink state":
        "A state without outgoing transitions must be declared `terminal state X;`.",
    "E4104" => "non-exhaustive match on fsm":
        "A `match` over an fsm value must cover every state (or use `_`).",
    "E4105" => "forged fsm state":
        "FSM values are created only with `Fsm::new()` (initial state) and change only via\n\
         `place -> State`. Assigning a value of a type containing an fsm, or constructing a\n\
         state value outside a pattern or comparison, is rejected.",
    "E4106" => "malformed fsm declaration":
        "Duplicate state, unknown target or initial state, a `terminal` state with outgoing\n\
         transitions, or more than 64 states.",
    "E4107" => "argument in the wrong state":
        "The function's `where` clause lists the states it accepts (`where m in A | B`), and\n\
         the argument may be in another one. Narrow with `match` or `==` before the call.",
    "E4108" => "broken state promise":
        "The function's `where` clause promises a state on return (`where m in A -> B`), but on\n\
         some path (`return`, `?` or the end of the body) the machine may be in another one.",
    "E4109" => "malformed state clause":
        "A `where` clause names each machine and state at most once, says something about it,\n\
         promises a state only for a `mut` parameter, and is not used on a `@task`.",
    "E4201" => "data race on shared state":
        "A `static mut` is accessed outside `critical { .. }` while a context that can preempt\n\
         it (a faster task, or a higher-priority interrupt handler) also accesses it, and one\n\
         of the two accesses writes. Contexts: main < tasks (by rate) < `@isr` (by priority).\n\
         Accesses reached only from inside a critical section count as protected.",
    "E4202" => "control flow leaves a critical section":
        "`return`, `?`, or `break`/`continue` to a loop outside the block would leave\n\
         `critical { .. }` with interrupts still disabled.",
    "E4203" => "invalid static":
        "A `static mut` cannot hold a verified fsm: an interrupt could change the state behind\n\
         the transition proof. Keep fsm values in task state passed as `mut` parameters.",
    "E4204" => "interrupt handler called directly":
        "`@isr` functions are invoked by hardware only; calling one from code would hide its real\n\
         execution context from the race proof. Share the logic through a `@realtime` function.",
    "E4301" => "execution time budget exceeded":
        "The worst-case execution time of a `@wcet_max(N)` function, under the target's abstract\n\
         cycle cost model (SPEC.md section 7.3), exceeds N cycles, or cannot be bounded at all\n\
         (`while`/unbounded `loop`, recursion, `print`, or an extern without `@wcet_max`).\n\
         The diagnostic breaks the worst case down into own code and callees.",
    "E4302" => "task set not schedulable":
        "With `--cpu-mhz`, every `@task`, and every `@isr` with a `rate`, must be done before it\n\
         is due again. Its worst case counts everything that can preempt it and the longest\n\
         `critical` section of lower priority. Also reported if one of these has no bound, or\n\
         if the total load is above 100%.",
    "E4303" => "interrupt left out of the timing proof":
        "A warning. With `--cpu-mhz`, an `@isr` without a `rate` is assumed never to come. Say how\n\
         often it can come at most: `@isr(priority = 3, rate = 1[kHz])`.",
    // ---- tests -----------------------------------------------------------
    "E4401" => "test code outside of a test":
        "`assert`, and functions marked `@test`, can only be used in `@test` functions. They are\n\
         left out of the program that `tyc build`, `run` and `emit-c` make. In a program, an\n\
         error is a value: return `Option` or `Result`."
}

/// The catalog rendered as Markdown (the source of `docs/ERRORS.md`).
pub fn markdown() -> String {
    let mut out = String::from(
        "# Tachyon error index\n\n\
         Every diagnostic carries a stable code. Run `tyc explain <CODE>` for the text below.\n\
         This file is generated from `src/errors.rs` (`TACHYON_BLESS=1 cargo test --test docs`).\n",
    );
    let groups = [
        ("E0", "Lexical and syntax"),
        ("E1", "Names"),
        ("E2", "Types and physical units"),
        ("E3", "Memory safety"),
        ("E40", "Real-time verifier"),
        ("E41", "Verified finite state machines"),
        ("E42", "Interrupts and shared state"),
        ("E43", "Execution time"),
        ("E44", "Tests"),
    ];
    for (prefix, title) in groups {
        out.push_str(&format!("\n## {}\n", title));
        for e in CATALOG.iter().filter(|e| e.code.starts_with(prefix)) {
            if prefix == "E4" {
                continue;
            }
            out.push_str(&format!("\n### {} — {}\n\n{}\n", e.code, e.title, e.explanation.replace('\n', " ")));
        }
    }
    out
}

pub fn lookup(code: &str) -> Option<&'static ErrorInfo> {
    let code = code.trim().to_ascii_uppercase();
    CATALOG.iter().find(|e| e.code == code)
}

#[cfg(test)]
mod tests {
    #[test]
    fn codes_unique_and_sorted() {
        let codes: Vec<_> = super::CATALOG.iter().map(|e| e.code).collect();
        let mut sorted = codes.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(codes, sorted);
    }
}

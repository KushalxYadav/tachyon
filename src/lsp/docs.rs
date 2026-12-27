//! Descriptions of what is built into the language.

use crate::units::Unit;

/// Name, how it is written, and what it does.
pub type Entry = (&'static str, &'static str, &'static str);

pub const KEYWORDS: &[Entry] = &[
    ("fn", "fn name(x: T) -> R { .. }", "A function."),
    ("let", "let mut x: T = value;", "A variable. Only a `mut` one can change."),
    ("mut", "mut x", "Can be changed. A `mut` argument is passed by reference, and the call says so too."),
    ("const", "const NAME: T = value;", "A constant, computed while the program is compiled."),
    ("struct", "struct Name { field: T }", "A type with fields. Values are copied."),
    ("enum", "enum Name { A, B }", "A type with a fixed set of values."),
    (
        "fsm",
        "fsm Name initial(A) { state A -> B; state B -> A; }",
        "A state machine. Every transition in the program is proven to be one of those declared.",
    ),
    ("extern", "extern \"C\" fn name(x: T) -> R;", "A function written in C."),
    ("if", "if cond { .. } else { .. }", "Runs one of two blocks. It can also give a value."),
    ("else", "if cond { .. } else { .. }", "The other branch of an `if`."),
    ("while", "while cond { .. }", "A loop without a bound. It is not allowed in `@realtime` code."),
    ("for", "for i in 0..n { .. }", "Counts from the first number up to, but without, the second."),
    ("in", "for i in 0..n { .. }", "Before the range of a `for`, or the states in a `where` clause."),
    ("loop", "loop(max = 100) { .. }", "Repeats until `break`, at most `max` times. Without `max` it has no bound."),
    ("match", "match x { A => .., B => .. }", "Chooses by the value. Every case has to be covered."),
    ("return", "return value;", "Leaves the function with a value."),
    ("break", "break;", "Leaves the loop."),
    ("continue", "continue;", "Goes on with the next round of the loop."),
    ("true", "true", "A `bool`."),
    ("false", "false", "A `bool`."),
    ("as", "x as f32", "Converts between number types. The unit stays."),
    ("pub", "pub fn name() { .. }", "Visible to other modules."),
    ("import", "import control::pid;", "Loads `control/pid.ty`, relative to the main file, as `pid`."),
    ("impl", "impl Type { fn .. }", "Functions of a type, or with `impl Trait for Type` those that a trait asks for."),
    (
        "static",
        "static mut NAME: T = value;",
        "State shared by `main`, tasks and interrupt handlers. Every access is proven free of data races.",
    ),
    ("critical", "critical { .. }", "Runs with interrupts disabled."),
    ("trait", "trait Name { fn f(self); }", "Functions that a type can have, to ask for in `T: Name`."),
    ("where", "fn f(mut d: Door) where d in Open -> Shut", "The states that a function needs, and those it leaves."),
    ("state", "state A -> B | C;", "A state of an `fsm`, and the states that can follow it."),
    ("terminal", "terminal state Done;", "A state that the machine never leaves."),
    ("initial", "fsm Name initial(A) { .. }", "The state in which a new machine starts."),
];

pub const ATTRIBUTES: &[Entry] = &[
    (
        "realtime",
        "@realtime",
        "Proven to be real-time code: no unbounded loops, no recursion, no blocking I/O, and only calls of other \
         `@realtime` functions.",
    ),
    ("stack_max", "@stack_max(512)", "The worst-case stack of this function and all that it calls, in bytes."),
    ("wcet_max", "@wcet_max(2000)", "The worst-case time of this function and all that it calls, in cycles."),
    ("task", "@task(rate = 100.0[Hz])", "Runs periodically. With a clock, its deadline is proven too."),
    ("isr", "@isr(priority = 2)", "An interrupt handler. A higher priority interrupts a lower one."),
    ("test", "@test", "A test, which `tyc test` runs. With parameters or a result, a helper for tests."),
];

pub const TYPES: &[Entry] = &[
    ("i8", "i8", "A signed integer, 8 bits."),
    ("i16", "i16", "A signed integer, 16 bits."),
    ("i32", "i32", "A signed integer, 32 bits. It can have a unit: `i32[mV]`."),
    ("i64", "i64", "A signed integer, 64 bits. It can have a unit."),
    ("u8", "u8", "An unsigned integer, 8 bits."),
    ("u16", "u16", "An unsigned integer, 16 bits."),
    ("u32", "u32", "An unsigned integer, 32 bits."),
    ("u64", "u64", "An unsigned integer, 64 bits."),
    ("f32", "f32[unit]", "A float in single precision. It can have a unit: `f32[m/s]`."),
    ("f64", "f64[unit]", "A float in double precision. It can have a unit."),
    ("bool", "bool", "`true` or `false`."),
    ("str", "str", "Text, only as an argument of `print`, `println` and `trace`."),
    ("Array", "Array<T, N>", "`N` values of type `T`. Every index is proven to be in bounds."),
    ("RingBuf", "RingBuf<T, N>", "The last `N` values of type `T`. A new one replaces the oldest."),
    ("Option", "Option<T>", "`Some(value)` or `None`."),
    ("Result", "Result<T, E>", "`Ok(value)` or `Err(error)`. `?` hands an error on to the caller."),
    ("Num", "T: Num", "Any number type, with any unit."),
    ("Signed", "T: Signed", "Signed integers and floats."),
    ("Int", "T: Int", "Integers."),
    ("Float", "T: Float", "`f32` or `f64`. `T: Float[1]` has no unit."),
];

pub const FUNCTIONS: &[Entry] = &[
    ("abs", "abs(x)", "The value without its sign."),
    ("min", "min(a, b)", "The smaller one; `b` if either is NaN."),
    ("max", "max(a, b)", "The larger one; `b` if either is NaN."),
    ("clamp", "clamp(x, lo, hi)", "`x`, but at least `lo` and at most `hi`. NaN stays NaN."),
    ("sqrt", "sqrt(x)", "The square root. That of `m^2` is in `m`."),
    ("sin", "sin(x)", "The sine of an angle in `rad`."),
    ("cos", "cos(x)", "The cosine of an angle in `rad`."),
    ("tan", "tan(x)", "The tangent of an angle in `rad`."),
    ("atan2", "atan2(y, x)", "The angle of the point `(x, y)`, in `rad`."),
    ("print", "print(\"x = {}\", x)", "Prints without a new line. Not in `@realtime` code; use `trace` there."),
    ("println", "println(\"x = {}\", x)", "Prints a line, with units. Not in `@realtime` code; use `trace` there."),
    ("trace", "trace(\"tag\", x)", "Records a value in a ring of 64, also in `@realtime` code. See `tyc run --trace`."),
    ("assert", "assert(condition)", "In a `@test` function: reports a failure if this is false, and goes on."),
    ("Some", "Some(value)", "An `Option` with a value."),
    ("None", "None", "An `Option` without a value."),
    ("Ok", "Ok(value)", "A `Result` that holds a value."),
    ("Err", "Err(error)", "A `Result` that holds an error."),
];

pub const METHODS: &[Entry] = &[
    ("to", "x.to[unit]()", "The same quantity in another unit: `90.0[deg].to[rad]()`."),
    ("value", "x.value()", "The number without its unit."),
    ("len", "xs.len()", "How many values there are."),
    ("get", "xs.get(i)", "The value at `i`, or `None`. In a `RingBuf`, 0 is the oldest."),
    ("set", "xs.set(i, value)", "Stores a value. `false` if `i` is out of bounds."),
    ("push", "ring.push(value)", "Adds a value, in place of the oldest if the ring is full."),
    ("capacity", "ring.capacity()", "How many values fit."),
    ("is_empty", "ring.is_empty()", "Whether there are no values."),
    ("is_full", "ring.is_full()", "Whether the next value replaces the oldest."),
    ("latest", "ring.latest()", "The newest value, or `None`."),
    ("average", "ring.average()", "The mean of all values, with their unit, or `None`."),
    ("clear", "ring.clear()", "Removes all values."),
    ("is_some", "x.is_some()", "Whether there is a value."),
    ("is_none", "x.is_none()", "Whether there is no value."),
    ("is_ok", "x.is_ok()", "Whether there is a value."),
    ("is_err", "x.is_err()", "Whether there is an error."),
    ("unwrap_or", "x.unwrap_or(default)", "The value, or `default` if there is none."),
    ("new", "Type::new()", "A state machine in its initial state, or an empty `RingBuf`."),
];

const UNIT_NAMES: &[(&str, &str)] = &[
    ("kg", "kilogram"),
    ("g", "gram"),
    ("m", "metre"),
    ("km", "kilometre"),
    ("cm", "centimetre"),
    ("mm", "millimetre"),
    ("um", "micrometre"),
    ("s", "second"),
    ("ms", "millisecond"),
    ("us", "microsecond"),
    ("min", "minute"),
    ("h", "hour"),
    ("A", "ampere"),
    ("mA", "milliampere"),
    ("K", "kelvin"),
    ("rad", "radian"),
    ("deg", "degree"),
    ("rpm", "revolutions per minute"),
    ("Hz", "hertz"),
    ("kHz", "kilohertz"),
    ("N", "newton"),
    ("J", "joule"),
    ("W", "watt"),
    ("V", "volt"),
    ("mV", "millivolt"),
    ("Pa", "pascal"),
    ("hPa", "hectopascal"),
    ("kPa", "kilopascal"),
];

pub fn find(list: &'static [Entry], name: &str) -> Option<&'static Entry> {
    list.iter().find(|e| e.0 == name)
}

pub fn unit_name(sym: &str) -> Option<&'static str> {
    UNIT_NAMES.iter().find(|u| u.0 == sym).map(|u| u.1)
}

/// What a unit measures, and how much it is in SI base units.
pub fn unit(sym: &str) -> Option<String> {
    let u = Unit::named(sym)?;
    let base: Vec<String> = ["kg", "m", "s", "A", "K", "rad"]
        .iter()
        .zip(u.dims)
        .filter(|(_, e)| *e != 0)
        .map(|(n, e)| if e == 1 { n.to_string() } else { format!("{}^{}", n, e) })
        .collect();
    let base = base.join("*");
    let mut out = format!("**{}**", unit_name(sym).unwrap_or(sym));
    if base != sym {
        let (n, d, pi) = (u.scale.num, u.scale.den, u.scale.pi);
        let factor = match (n, d, pi) {
            (1, 1, 0) => String::new(),
            (n, 1, 0) => format!("{} ", n),
            (n, d, 0) => format!("{}/{} ", n, d),
            (1, d, _) => format!("pi/{} ", d),
            (n, d, _) => format!("{}*pi/{} ", n, d),
        };
        out += &format!("\n\n`1 {}` = `{}{}`", sym, factor, base);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn everything_built_in_is_described() {
        for t in crate::check::RESERVED_TYPES.iter().filter(|t| **t != "Self") {
            assert!(find(TYPES, t).is_some(), "{}", t);
        }
        for f in crate::check::RESERVED_VALUES {
            assert!(find(FUNCTIONS, f).is_some(), "{}", f);
        }
        for b in crate::hir::NumClass::ALL {
            assert!(find(TYPES, b).is_some(), "{}", b);
        }
        for u in Unit::known_symbols() {
            assert!(unit_name(u).is_some(), "{}", u);
        }
        assert_eq!(UNIT_NAMES.len(), Unit::known_symbols().count());
        // every keyword of the lexer
        let words = "fn let mut const struct enum fsm extern if else while for in loop match return break continue \
                     true false as pub import impl static critical";
        for w in words.split_whitespace() {
            assert!(find(KEYWORDS, w).is_some(), "{}", w);
        }
    }

    #[test]
    fn units_in_base_units() {
        assert_eq!(unit("deg").unwrap(), "**degree**\n\n`1 deg` = `pi/180 rad`");
        assert_eq!(unit("N").unwrap(), "**newton**\n\n`1 N` = `kg*m*s^-2`");
        assert_eq!(unit("km").unwrap(), "**kilometre**\n\n`1 km` = `1000 m`");
        assert_eq!(unit("m").unwrap(), "**metre**");
        assert_eq!(unit("x"), None);
    }
}

# Tachyon Language Specification (v0.1)

Tachyon (`.ty`) is a compiled, statically typed systems language for robotics,
autonomous drones and hard real-time embedded systems. `tyc` compiles Tachyon to
portable, freestanding-friendly **C11**, then (optionally) invokes a C compiler.

Design goals, in priority order:

1. **Zero-cost compile-time SI dimensional analysis** — `f32[m/s^2]`.
2. **Memory safety without GC or lifetimes** — value semantics, `mut`
   exclusivity, fixed-capacity stack containers, no heap.
3. **Hard real-time static proofs** — `@realtime`, `@stack_max(N)`, `@task(rate = F[Hz])`.
4. **Verified finite state machines** — `fsm` with transition, reachability,
   sink-state and exhaustiveness proofs.

---

## 1. Lexical structure

* Comments: `// line` and nestable `/* block */`.
* Identifiers: `[A-Za-z_][A-Za-z0-9_]*`. Identifiers containing `__` are
  reserved for the compiler's C name mangling (`E1008`); a function or
  constant may not share its name with a type (`E1002`).
* Nesting (parentheses, blocks, operator and postfix chains, generic types,
  `else if` chains) is limited to 256 levels (`E0101`), which bounds the
  recursion of every compiler pass.
* Keywords: `fn let mut const struct enum fsm extern if else while for in loop
  match return break continue true false as pub import impl static critical`.
  Contextual words (ordinary identifiers elsewhere): `where`, `state`, `terminal`,
  `initial` (inside `fsm`), `max` (inside `loop(...)`), `rate` (inside `@task`),
  `trait` (before the name of an item). `Self` is a type name of its own.
* Integer literals: `42`, `1_000`, `0xFF`, `0b1010`.
  Float literals: `1.0`, `9.81`, `1e-3`, `2.5E6`.
* String literals: `"..."` with escapes `\n \t \r \\ \"`. Strings only appear
  as arguments of `print`, `println` and `trace`, cannot contain a NUL character
  (`E0002`), and may take 4095 bytes in the generated C (`E2015`).
* Operators: `+ - * / % == != < <= > >= && || ! & | ^ << >> = += -= *= /= %=
  -> => . .. :: ? @`.

## 2. Items

```tachyon
const NAME: Type = const_expr;
struct Name { field: Type, ... }
enum Name { A, B, C }
fsm Name initial(S0) { state S0 -> S1 | S2; ...; terminal state Done; }
@attrs fn name(mut p: T, q: U) -> R { ... }      // `where` clause: §6.1
fn larger<T: Num>(a: T, b: T) -> T { ... }       // generic items: §2.4
trait Sensor { fn read(mut self) -> f32[m]; }    // what a type can do: §2.5
impl Sensor for Lidar { ... }
@realtime extern "C" fn hal_read() -> f32[Pa];
import sensors::imu;          // see §2.2
pub fn exported() { ... }     // `pub` makes an item visible to other modules
```

Items may appear in any order (whole-program name resolution). Duplicate names
within a module are `E1002`.

### 2.1 Attributes

| Attribute | Applies to | Meaning |
|---|---|---|
| `@realtime` | `fn`, `extern "C" fn` | function is verified (fn) / trusted (extern) real-time code |
| `@stack_max(N)` | `fn`, `extern "C" fn` | fn: verified worst-case stack ≤ N bytes (implies `@realtime`). extern: *declared* worst-case stack usage |
| `@task(rate = F[Hz])` | `fn` | periodic task; implies `@realtime`; takes no parameters or one `mut` state parameter; returns `()`; rate must be a positive frequency. The C output defines `TY_TASK_<NAME>_RATE_HZ` and `TY_TASK_<NAME>_PERIOD_US` |

Unknown or misplaced attributes are `E0102`; malformed real-time attributes are `E4006`.

### 2.2 Modules

A program is a root file plus the modules it imports, transitively.

```tachyon
import control::pid;            // loads control/pid.ty, referred to as `pid`
import flight::vehicle as v;    // loads flight/vehicle.ty, referred to as `v`

fn step(mut s: v::Vehicle) -> f32[m/s^2] {
    return pid::compute(mut s.pid, 10.0[m], s.alt, pid::DT);
}
```

* In a package (§2.6), paths start at its `tachyon.toml`. Otherwise
  `import a::b::c;` loads `a/b/c.ty` **relative to the root file's
  directory**, whichever module contains the import. A missing file is
  `E1009`. Each module is loaded once, so import cycles are allowed.
* An import binds a local module name: the last path segment, or the name
  after `as`. Two imports with the same local name, or an item named like an
  imported module, are `E1002`. Module names are not transitive: a module
  must import what it uses.
* Items are **private** to their module unless declared `pub`
  (`pub fn`, `pub struct`, `pub enum`, `pub fsm`, `pub const`, `pub trait`,
  `pub extern "C" fn`). Using another module's private item is `E1010`.
  Struct fields, enum variants and fsm states are visible wherever their
  type is.
* Qualified paths: `m::f(..)`, `m::CONST`, `m::Type` (in types and struct
  literals), `m::Enum::Variant`, `m::Fsm::new()`, `m::Fsm::State` (in
  patterns, comparisons and transitions). An unknown qualifier is `E1009`.
* Every proof is whole-program: units, exclusivity, fsm transitions,
  recursion (across modules) and stack budgets (along call chains through
  any number of modules). Diagnostics point into whichever file holds the
  offending code, and qualified names (`control::pid::step`) appear in
  messages and reports.
* `fn main` is the entry point only in the root file.
* In C, module items are named `ty_<module>__<item>` with `::` spelled `__`
  (e.g. `ty_control__pid__compute`). User identifiers can never contain
  `__`, and a name registry suffixes the rare remaining clash (such as
  `a::_f` with `a_::f`), so every emitted symbol is unique. The `TY_TASK_` and
  `TY_ISR_` macros of functions whose names differ only in case are told apart
  the same way. Identical `extern "C"` declarations may appear in
  several modules; conflicting ones are `E1002`.

### 2.3 Methods

```tachyon
struct Pid { kp: f32[1/s^2], prev: f32[m] }

impl Pid {
    pub fn new(kp: f32[1/s^2]) -> Pid { return Pid { kp: kp, prev: 0.0[m] }; }   // associated fn
    @realtime
    pub fn update(mut self, err: f32[m]) -> f32[m/s^2] {                        // mutating method
        self.prev = err;
        return self.kp * err;
    }
    pub fn gain(self) -> f32[1/s^2] { return self.kp; }                         // by-value method
}

let mut p = Pid::new(2.0[1/s^2]);
let a = p.update(1.0[m]);           // method call
let b = Pid::update(mut p, 2.0[m]); // the same call, with an explicit receiver
```

* `impl T { .. }` adds functions to a struct, enum or fsm `T` declared **in
  the same module** (otherwise `E1003`). A first parameter `self` (by value)
  or `mut self` (by reference) makes a *method*; without it the function is
  an *associated function*, called `T::f(..)` or `m::T::f(..)`. Inside the block
  `Self` is the type: `-> Self`, `Self { .. }`, `Self::f(..)`.
* `x.f(..)` calls a method; `T::f(x, ..)` calls it with an explicit receiver
  (which then follows the ordinary `mut` marker rule, `E3003`). Calling an
  associated function with method syntax is `E1006`.
* A `mut self` method needs a mutable place as receiver (`E3002`/`E3006`),
  exactly like the built-in mutating methods (`buf.push(v)`), and the
  receiver takes part in the Law of Exclusivity (`p.update(p.prev)` is
  `E3001`).
* Methods and associated functions are private to their module unless `pub`
  (`E1010`). Duplicate names are `E1002`; an fsm's built-in `new` cannot be
  redefined.
* Methods are ordinary functions to every later pass: attributes
  (`@realtime`, `@stack_max`, `@task`) apply, a `mut self` fsm receiver starts
  in "any state" for the transition proof, a call with a `mut self` receiver
  resets what is known about it, and in C a method is the function
  `ty_<Type>__<method>` taking `self` first (a pointer for `mut self`).

### 2.4 Generics

Functions, methods and structs can take types, units and sizes as parameters:

```tachyon
fn larger<T: Num>(a: T, b: T) -> T { return if a > b { a } else { b }; }

struct Pid<T: Float[1], [E], [O]> {          // a number type, two units
    kp: T[O/E],
    ki: T[O/(E*s)],
    sum: T[E*s],
}

impl Pid<T, [E], [O]> {                      // repeats the parameters of the struct
    fn new(kp: T[O/E], ki: T[O/(E*s)]) -> Pid<T, [E], [O]> {
        return Pid { kp: kp, ki: ki, sum: 0.0[E*s] };
    }
    @realtime
    fn step(mut self, err: T[E], dt: T[s]) -> T[O] {
        self.sum += err * dt;
        return self.kp * err + self.ki * self.sum;
    }
}

fn mean<T: Float[1], const N>(xs: Array<T, N>) -> T {
    let mut sum = xs[0];
    for i in 1..N { sum += xs[i]; }
    return sum / N;
}

let a = larger(2.5[m], 1.0[m]);
let mut heading = Pid::<f32, [deg], [V]>::new(2.0[V/deg], 0.5[V/(deg*s)]);
let mut altitude: Pid<f32, [m], [N]> = Pid::new(1.0[N/m], 0.0[N/(m*s)]);
```

| Parameter | Stands for |
|---|---|
| `T` | any type that can be stored. Its values can only be copied, assigned, passed and returned |
| `T: Num` | any number type, with any unit |
| `T: Signed`, `T: Int`, `T: Float` | the same for signed integers and floats, for integers, for `f32` and `f64` |
| `T: Num[u]` (also `Signed`, `Int`, `Float`) | a number with the unit `u`; `T: Float[1]` is a plain `f32` or `f64` |
| `T: Sensor<[m]> + Reset` | a type that implements these traits (§2.5) |
| `[U]` | a unit |
| `const N` | a size, 1 to 2³¹ |

* Units are always in brackets, where they are declared, given and used.
  `T[U]` is `T` **times** `U`: with `T: Float[1]` it is a number with the unit
  `U`, and with `T: Float` the type `T[1/s]` is a rate of `T`.
* `a * a` has the unit of `T` squared, so it is not a `T` unless the bound fixes
  the unit as 1. Messages write the unit of `T` as `unit(T)`.
* In an expression, `N` acts like an integer literal of that value: it takes the
  number type of its context.
* A parameter may not be named like a type, constant, static, imported module or
  another parameter of the item, nor a `[U]` like a unit (`E1002`); `V`, `N` and
  `W` are units, so `[V]` cannot be a parameter. `const N` is no unit, and
  `f32[N]` is still a force.
* An `impl` block of a generic struct repeats its parameters, with their names,
  and declares none of its own (`E1003`). Its methods may have more:
  `fn with<C>(self, c: C) -> Pair<A, C>`.
* Enums, state machines, `extern "C"` functions and `main` (`E2017`) cannot be
  generic, nor can tasks and interrupt handlers (`E4006`).

**Arguments** are written `f::<f32[m], 8>(..)`, `Type::<..>::f(..)`,
`x.method::<..>(..)` and `Type::<..> { .. }` in expressions, and `Type<..>` in
types. All of the list is given, or none of it. If none is, they are found from
the values passed, then from the type that is expected of the result. A literal
takes the number type that the other values settle, or its default. A unit is
found if it is the only unknown of a parameter's type and has the exponent ±1 or
±2. What remains open is `E2008`. An argument that breaks a bound is `E2019`.

**Checking.** The body is checked once with the parameters left open, so an error
in it is reported there, whether or not the item is used, and holds for every
argument: a definition that is accepted does not fail for some type because it
lacks an operator. Then each distinct list of arguments makes one *instance*, an
ordinary function or struct, and everything that depends on sizes and types is
proven for that instance: that literals fit (`x + 300` for `u8`), that narrow
integers get no unit, array indices (§5.1), states (§6), stack, time and calls
of `@realtime` functions (§7). Such a message names the use that asked for the
instance:

```
error[E3005]: index may be out of bounds: its range [0, 3] exceeds 0..3
  --> demo.ty:2:35
   |
 2 |     if i >= 0 && i < 4 { return a[i]; }
   |                                   ^
  ::: demo.ty:7:5
   |
 7 |     small([1, 2, 3], i);
   |     ------------------- `small<i32, 3>` is needed here
```

A generic function that is never used has no instance, so its attributes are not
verified.

A function may call itself with the same arguments. One that needs an instance
for ever larger arguments is `E2020`: instances may lead to one another at most
128 levels deep, and a program have 10 000 of functions and as many of structs.

In C, an instance is named after its arguments, `ty_larger__f32_m`; a number is
added if two of them would have the same name.

### 2.5 Traits

A trait names functions that a type can have. A bound asks for it, so that one
function serves every type with that trait:

```tachyon
trait Sensor<[U]> {
    @realtime
    fn read(mut self) -> f32[U];                     // every type defines it
    fn rate() -> f32[Hz];
    fn mean(mut self) -> f32[U] {                    // unless a type has its own
        return (self.read() + self.read()) / 2.0;
    }
}

impl Sensor<[m]> for Lidar {
    @realtime
    fn read(mut self) -> f32[m] { return self.raw * 0.01[m]; }
    fn rate() -> f32[Hz] { return 100.0[Hz]; }
}

impl Sensor<[U]> for Smooth<S, [U]> { ... }          // repeats the parameters of `Smooth`

fn climb<S: Sensor<[m]> + Check>(mut s: S, target: f32[m]) -> f32[m] {
    return target - s.mean();
}
```

**A trait** can have type, unit and size parameters. Its functions are as visible
as it is, and may lack `self`, have a default body, parameters of their own,
attributes and a `where` clause (§6.1). `Self` is the type that implements it. A
trait is not a type: `x: Sensor` is `E1003`, and a call always runs a function
that is known when the program is compiled.

**An `impl Trait for Type`** can be in any module that sees both; either can be
`m::Name`. The type is a struct, enum or fsm. It implements a trait once, so its
type settles the arguments of the trait: a second `impl`, even with other
arguments, is `E1002`. The block defines the functions of the trait and no
others, without `pub`. Each must have what the trait declares (`E2021`):

* the same `self`, parameters, `mut` markers, units and result, and as many
  parameters of its own with the same bounds; names may differ;
* `@realtime`, `@stack_max` and `@wcet_max` where the trait has them, with the
  same limit or a lower one. It may promise more than the trait;
* a `where` clause that demands no state that the trait does not demand, and
  promises at least what the trait promises.

**Bounds.** `T: A + B` is a type that implements both. The bounds of numbers
cannot be combined with others. A bound that is not met is `E2019`. A trait cannot
require another one; ask for both. Parameters that only the bounds mention are
found from the types: in `fn f<S: Sensor<[U]>, [U]>(s: S)`, `f(lidar)` makes `U`
metres.

**Calls** are `x.read()`, `S::rate()`, `Lidar::rate()` or `Sensor::read(mut x)`.

* On a value whose type is a parameter `S`, only the traits in its bounds count
  (`E1006`). What the call means is settled there: an instance for a type that
  happens to have a `read` of its own still calls the one of the trait.
* On any other type, a function in its own `impl` block comes first, then those
  of its traits, except traits that are private to another module (`E1010`). If
  two traits have the function, `x.read()` is `E1006`; name one,
  `Sensor::read(mut x)`.

**Checking.** As in §2.4, a body with a bound is checked once, against what the
trait declares, and then proven for each instance. A call of a trait's function in
`@realtime` code needs the function of every type that is really used to be
`@realtime`. Write the attribute in the trait to have each `impl` checked where it
stands. States follow the clauses of the function that is called.

In C, and in reports, a function is named after the type, `Lidar::read`; if the
type has another function of that name, the trait is added: `Lidar::Sensor::read`.

### 2.6 Packages

A directory with a `tachyon.toml` is a package. It can use modules of others:

```toml
[package]
name = "drone"
version = "0.3.0"                 # optional; a release is a tag in git
c = ["hal/imu.c"]                 # C code for its `extern "C"` functions

[dependencies]
filters = { git = "https://github.com/someone/filters", version = "1.2.0" }
motors  = { git = "https://github.com/someone/motors", rev = "<commit, 40 digits>" }
control = { path = "../control" }
```

```tachyon
import filters;                  // lib.ty of the package
import filters::dsp::lowpass;    // dsp/lowpass.ty of the package
import flight::mode;             // flight/mode.ty of this one
```

* A name is one that `import` can use: letters, digits and `_`. The name of a
  dependency is the one in its own manifest.
* Imports are relative to the directory of the nearest `tachyon.toml` at or above
  the main file, not to the main file. In a package, they mean its own modules and
  its own dependencies: one that only another package asks for cannot be imported.
* Only `pub` items can be used, as between modules. Everything is checked together,
  so units, stack, time and states are proven through packages too. In messages and
  in C, a module has the name of its package in front: `filters::dsp::lowpass::f`.
* C files of all packages are compiled by `tyc build` and `tyc run`.

**Which release.** `version = "1.2.0"` means the tag `v1.2.0` (or `1.2.0`) or a later
compatible one: the first number that is not 0 is the same. A program has each
package once, in the latest release that anybody asks for: the program, a package,
or any release that is asked for on the way. A newer one that nobody asks for is not
used, so nothing changes by itself. Incompatible releases, or one name from two
places, are an error. What the program itself writes for a name decides where that
package comes from, for all others as well; with `path` or `rev` it is used whatever
others ask for.

**`tachyon.lock`** has the commits. `tyc` writes it, and it belongs into version
control with the program. A tag that is moved later has no effect. With `--locked`,
which is meant for CI, a lock file that does not fit is an error instead of being
updated.

Packages are downloaded with `git`, once for each commit, to `~/.tachyon` (or
`$TACHYON_HOME`). Afterwards the network is not needed. Nothing in a package runs
while it is downloaded or checked. Its C code does run in the program, and is not
verified. A downloaded package cannot use paths outside of its repository.

| Command | |
|---|---|
| `tyc new dir [--lib]` | make a package with a program, or a library |
| `tyc add address [--version V]` | add the latest release of a git repository, or this one |
| `tyc add address --rev R` | add a commit, or what a branch or tag is now |
| `tyc add dir` | add a directory |
| `tyc remove name` | |
| `tyc update [name]` | raise releases in `tachyon.toml` to the latest compatible ones |
| `tyc fetch` | download everything and write the lock file; `check`, `build` and `run` do so too |
| `tyc tree` | show which package needs which |

### 2.7 Tests

```tachyon
@test
fn climbs() { assert(thrust(9.0[m]) > 0.0[N]); }

@test
fn near<[U]>(a: f32[U], b: f32[U]) {              // a helper
    assert(abs(a - b) < 0.01[U], "{} is not near {}", a, b);
}
```

`@test` marks a function that is only there for tests. Without parameters and result
it is a test; otherwise it helps tests, and can be generic and `pub`. It stands outside
of `impl` blocks and has no other attributes (`E0102`).

`assert(condition)` and `assert(condition, "format", ..)` report a failure if the
condition is false; for a comparison also both sides, each computed once. The test
then **goes on**: no operation can crash, so later assertions still make sense. Of one
test, 10 failures are shown and the rest are counted. `assert` and `@test` functions
can only be used in `@test` functions (`E4401`).

A test may call `@isr` and `@task` functions, as the hardware would. Nothing runs at
the same time, so tests are left out of the race proof (§7.2). All other rules hold.

`tyc test` runs the tests in all files of the package, but not those of its
dependencies or of a package in a subdirectory; `tyc test file.ty` runs those in one
file. Each runs in a process of its own: `static mut` items start with their initial
values, and a crash in C code or a test that takes longer than 60 seconds
(`--timeout`) fails alone. `--only NAME` chooses tests with this name, or else those
that contain it. What a test prints is shown if it fails, or with `--show-output`.
The exit code is 0 if all pass, 1 if one fails or there are errors, 2 for wrong usage.

`tyc build`, `run` and `emit-c` leave out all `@test` functions, unchecked. `tyc check`
and editors check them.

## 3. Types and physical units

### 3.1 Primitive types

`i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 bool`, the unit type `()`, and
`str` (string literals, formatting only).

### 3.2 Units

Square brackets *directly attached* to `f32`, `f64`, `i32`, `i64` (in types)
or to a numeric literal (in expressions) denote a physical unit:

```tachyon
let g: f32[m/s^2] = 9.81[m/s^2];
```

Because primitive type names and numeric literals can never be indexed, this is
LL(1)-unambiguous with indexing (`a[i]`), comparisons and generics
(`Array<f32[m], 8>`). Units on any other type are `E2006`.

Unit expression grammar:

```
unit  := term (('*' | '/') term)*        // left associative
term  := atom ('^' '-'? INT)?
atom  := IDENT | '1' | '(' unit ')'
```

A unit is an integer exponent vector over the base dimensions
**[M (kg), L (m), T (s), I (A), Θ (K), Angle (rad)]** plus an exact scale factor,
stored as a reduced rational times a power of π (so `deg = π/180 rad` is exact).

| Symbol | Dimension | Scale | | Symbol | Dimension | Scale |
|---|---|---|---|---|---|---|
| `kg` | M | 1 | | `rad` | Angle | 1 |
| `g` | M | 1/1000 | | `deg` | Angle | π/180 |
| `m` | L | 1 | | `rpm` | Angle·T⁻¹ | π/30 |
| `km` | L | 1000 | | `Hz` | T⁻¹ | 1 |
| `cm` | L | 1/100 | | `kHz` | T⁻¹ | 1000 |
| `mm` | L | 1/1000 | | `N` | M·L·T⁻² | 1 |
| `um` | L | 1/10⁶ | | `J` | M·L²·T⁻² | 1 |
| `s` | T | 1 | | `W` | M·L²·T⁻³ | 1 |
| `ms` | T | 1/1000 | | `V` | M·L²·T⁻³·I⁻¹ | 1 |
| `us` | T | 1/10⁶ | | `mV` | M·L²·T⁻³·I⁻¹ | 1/1000 |
| `min` | T | 60 | | `Pa` | M·L⁻¹·T⁻² | 1 |
| `h` | T | 3600 | | `hPa` | M·L⁻¹·T⁻² | 100 |
| `A` | I | 1 | | `kPa` | M·L⁻¹·T⁻² | 1000 |
| `mA` | I | 1/1000 | | `K` | Θ | 1 |

`f32[1]` and bare `f32` are the same (dimensionless) type. Two units are equal
iff their dimension vectors **and** scales are equal, so `f32[N]` and
`f32[kg*m/s^2]` are the same type, while `f32[m]` and `f32[cm]` are not.

### 3.3 Unit algebra (compile time only)

| Operation | Rule | Error |
|---|---|---|
| `+ - %`, `== != < <= > >=`, `min max clamp` | identical dimension **and** scale | `E2002` |
| `*` | exponents add, scales multiply | – |
| `/` | exponents subtract, scales divide | – |
| unary `-`, `abs` | unit preserved | – |
| `sqrt(x)` | every exponent halved; scale must be a perfect square | `E2004` |
| `sin cos tan` | argument must be exactly `[rad]`; result dimensionless | `E2003` |
| `atan2(y, x)` | `y`, `x` same unit; result `[rad]` | `E2002` |
| `x.to[u]()` | same dimension required; lowers to a constant multiply | `E2005` |
| `x.value()` | explicit unit erasure → dimensionless | – |
| typed boundary (argument, return, `let` annotation, assignment, field init) | identical unit | `E2003` |

Exponents are limited to -127..=127 and scales to exact ratios of 127-bit
integers; a unit outside that range is `E2007`, never rounded or clamped.

Integer `.to[u]()` requires an exact integer factor (`i32[m].to[mm]()` is fine,
`i32[mm].to[m]()` is `E2005`) that fits the integer type (`i32[h].to[us]()` is
`E2005`; use `i64`). Units are erased before C emission; the only
runtime trace of a unit is the constant factor of an explicit `.to[u]()`.

### 3.4 Numeric literals

Unsuffixed literals are *flexible*: an integer literal adopts any integer or
float type demanded by context, a float literal any float type. Without
context integers default to `i32` and floats to `f64`. A literal's unit is part
of its type (`2.0` is dimensionless; `2.0[m]` has unit `m`). The target of a
cast is a context too: in `(1 << n) as i64` the literal, and so the shift, is
`i64`. Write `((1 as i32) << n) as i64` to shift an `i32`.
Context reaches a literal through `[i]`, `.get(i)`, `.unwrap_or(d)`, branches
and blocks: `let x: i64 = [1, 2][0];` indexes an array of `i64`. An untyped
receiver of `.unwrap_or(d)` also takes the type of `d`.
There are no implicit conversions between distinct numeric types: use `as`.
`x as T` converts the numeric kind and **preserves** the unit when `T` has no
unit annotation; with an annotation the units must match (`E2012`).
Float→int casts saturate (NaN → 0).

Floats are IEEE 754 single and double precision, rounded to nearest after every
operation: `a * b + c` rounds twice, also on a CPU with fused multiply-add.
`sin`, `cos`, `tan` and `atan2` are those of the C library.
On a CPU without the hardware, the C toolchain supplies the arithmetic: GCC's
software `double` for Cortex-M3/M4 is off by one unit in the last place when a
power of two and a value of the opposite sign, with an exponent smaller by
exactly 33, are added.
Integer arithmetic wraps (two's complement). Integer division or remainder by
zero yields `0` (no traps, no exceptions).

### 3.5 Compound and built-in generic types

| Type | Description |
|---|---|
| `struct S { .. }` | product type, value semantics; can be generic (§2.4) |
| `enum E { A, B }` | C-like enumeration |
| `fsm F initial(S) {..}` | verified state machine value (§6) |
| `Array<T, N>` | fixed array, `N` = integer literal, integer `const` or `const` parameter |
| `RingBuf<T, N>` | O(1) fixed-capacity circular buffer |
| `Option<T>` | `Some(v)` / `None` |
| `Result<T, E>` | `Ok(v)` / `Err(e)` |

## 4. Expressions and statements

```
let [mut] x [: T] = e;           // bindings are immutable unless `mut`
place = e;  place op= e;         // place := local | place.field | place[idx]
place -> State;                  // fsm transition (§6)
if c { .. } else { .. }          // expression
match e { pat => e, .. }         // expression; exhaustive
{ stmts; tail }                  // block expression
while c { .. }
for i in a..b { .. }             // half-open; bounds evaluated once
loop { .. }                      // unbounded
loop(max = N) { .. }             // runs the body at most N times
return [e]; break; continue;
e?                               // Option/Result propagation
()                               // the unit value, e.g. `Ok(())`
```

Precedence (high → low): postfix (`()` `.f` `.m()` `[i]` `?`), unary (`-` `!`),
`as`, `* / %`, `+ -`, `<< >>`, `&`, `^`, `|`, comparisons, `&&`, `||`,
assignment / transition. Struct literals are not allowed in `if`/`while`/`match`
heads (as in Rust). Evaluation order is strictly left to right; the fields of
a struct literal are evaluated in the order they are written, whatever order
the struct declares them in.
An assignment evaluates the indices on its left side first, and only once, also
in `a[i] += x`. Reading `a[i]` evaluates `a` first: `a[f(mut a)]` is an element of
`a` as it was before the call.

An expression that always leaves (`return`, `break`, `continue`, or a block
ending in one) may be a statement, a branch, a block tail or the operand of
`return`. Where a value is needed, as in a condition or an argument, it is an
error (`E2018`).

A function that calls itself, directly or through others, must be able to return
without doing so (`E2022`):

```
fn sum(n: i32) -> i32 { return n + sum(n - 1); }                            // E2022
fn sum(n: i32) -> i32 { if n <= 0 { return 0; } return n + sum(n - 1); }    // ok
```

An endless loop is not a way to return, nor is a call of a function that never
returns, such as C's `exit` or `abort`. A path does not count if its condition can
never hold: because it is a constant, or by the ranges of section 5.1. Whether
recursion that can end does end is not checked. Real-time functions may not be
recursive at all (section 7).

Patterns: `_`, a binding name, integer/bool literals, `Some(p)`, `None`,
`Ok(p)`, `Err(p)`, `Enum::Variant`, `Fsm::State` or a bare state/variant name.

### 4.1 Built-in functions

| Builtin | Real-time safe | Notes |
|---|---|---|
| `abs(x)`, `min(a,b)`, `max(a,b)`, `clamp(x,lo,hi)` | yes | numeric, unit rules §3.3 |
| `sqrt(x)` | yes | float only |
| `sin(x) cos(x) tan(x)`, `atan2(y,x)` | yes | float, radians |
| `trace("tag", x)` | yes | lock-free fixed ring of 64 records; `tyc run --trace` echoes it; see below |
| `print(fmt, ..)`, `println(fmt, ..)` | **no** (`E4004`) | `{}` placeholders; units are printed after the value |

`trace` takes a number, `bool`, enum value or state machine and records it as an
`f64`: `false` and `true` are 0 and 1, variants and states count from 0 in the
order of their declaration, and integers above 2^53 are rounded. Units are not
recorded. In C, record number `n` is `tyrt_trace_ring[n % 64]`, with the fields
`tag` and `value`, and `tyrt_trace_head` counts all records so far.

`main`, tasks and interrupt handlers may all trace: each record reserves its
slot with an atomic increment, so none is lost or mixed with another. Two limits
remain. A record that is interrupted while 64 others are written lands on top of
the newest ones, and code that reads the ring while a record is being written can
see half of it; masking interrupts in the background avoids that. For a C
compiler without `<stdatomic.h>`, define `TYRT_TRACE_NEXT()` as an atomic
increment of `tyrt_trace_head` that returns the old value.

`tyc run --trace` prints `[trace] tag = value` as it happens: whole numbers up to
2^64 in full, others with 6 significant digits.

`min(a, b)` is `a` when `a < b` and `b` otherwise; `max(a, b)` is `a` when
`a > b` and `b` otherwise. `clamp(x, lo, hi)` is `lo` when `x < lo`, `hi` when
`x > hi` and `x` otherwise. Every comparison with NaN is false, so `min` and
`max` return their second argument if either is NaN, and `clamp` passes a NaN
`x` on. Test a value that may be NaN with `x != x` before it reaches an
actuator.

### 4.2 Built-in methods

| Receiver | Method | Result |
|---|---|---|
| numeric | `.to[u]()` | rescaled value |
| numeric | `.value()` | dimensionless value |
| `Array<T,N>` | `.len()` | `i32` (constant `N`; the receiver is still evaluated) |
| `Array<T,N>` | `.get(i)` | `Option<T>` |
| `Array<T,N>` | `.set(i, v)` | `bool` (false if out of range; mutates) |
| `RingBuf<T,N>` | `RingBuf::new()` | empty buffer (type from context) |
| `RingBuf<T,N>` | `.push(v)` | `()` – overwrites the oldest element when full (mutates) |
| `RingBuf<T,N>` | `.len()`, `.capacity()` | `i32` |
| `RingBuf<T,N>` | `.is_empty()`, `.is_full()` | `bool` |
| `RingBuf<T,N>` | `.get(i)` | `Option<T>`; `0` = oldest |
| `RingBuf<T,N>` | `.latest()` | `Option<T>` |
| `RingBuf<T,N>` | `.average()` | `Option<T>` (float `T` only), unit preserved |
| `RingBuf<T,N>` | `.clear()` | `()` (mutates) |
| `Option<T>` | `.is_some()`, `.is_none()`, `.unwrap_or(d)` | |
| `Result<T,E>` | `.is_ok()`, `.is_err()`, `.unwrap_or(d)` | |
| fsm value | `F::new()` | the initial state |

There is no `unwrap`: no operation in Tachyon can panic.

## 5. Memory safety

* **Value semantics.** Assignment and argument passing copy. There is no heap,
  no GC, no exceptions and no unwinding. All storage is static or on the stack.
* **`mut` at both ends.** A parameter declared `mut p: T` is passed by
  reference; the caller must write `f(mut place)`, where `place` is a mutable
  local, `mut` parameter, field or element (`E3003`). Writing to an immutable
  binding is `E3002`.
* **Law of Exclusivity (`E3001`).** In one call, a place passed `mut` may not
  overlap any place accessed by another argument (or by the receiver of a
  mutating method). Places overlap when one is a prefix of the other;
  distinct fields of a struct are disjoint, as are distinct constant indices.
  A static that is passed `mut` may not be used by its own name either while the
  call runs: not by the called function, nor by a function that another argument
  calls, directly or through further calls. A `mut` parameter is therefore the
  only name of its memory in the function.
* **Bounds.** `a[i]` on `Array<T, N>` must be *proven* in bounds at compile
  time (`E3005`); otherwise use `.get(i)` / `.set(i, v)`. A constant index out
  of range is `E3004`.
* **Settled places (`E3007`).** The index of a place that is passed `mut` (or
  is the receiver of a mutating method) may not have side effects, and no other
  argument may change a variable that it reads.

### 5.1 How bounds are proven

The compiler follows the range of every integer variable of a function, in
evaluation order:

* **Values.** Literals, constants, `+ - * / %`, `& | ^ << >>`, `-`, `!`, casts,
  `abs`, `min`, `max`, `clamp`, `.len()` and `if`/`match` have the range that
  follows from their operands. A result that could wrap has the full range of
  its type, as has everything else: fields, elements, statics, results of
  calls, parameters.
* **Conditions.** A comparison narrows the variables on both sides, also as
  part of `x + 1` or of a cast that keeps the value. `&&`, `||`, `!`, `if`,
  `while` and integer patterns of `match` are understood, and so is leaving
  early: after `if i >= 8 { return; }`, `i` is below 8.
* **Loops.** A `for` variable is within its bounds, which need not be constant.
  What holds for other variables must hold in every iteration:
  `while i < 8 { s = s + a[i]; i = i + 1; }` is accepted.
* **References.** A `mut` argument has any value after the call. A `mut`
  parameter is followed like any other variable: nothing else can change it
  while the function runs (`E3001`).

Relations between two variables are not followed: `if n <= 8 { if i < n {..} }`
proves `i < 8`, `if i < n { if n <= 8 {..} }` does not. Fields and statics can
change at any time as far as the proof is concerned: copy one into a variable,
check that, and use it as the index.

## 6. Verified finite state machines

```tachyon
fsm FlightMode initial(Idle) {
    state Idle     -> Armed;
    state Armed    -> Takeoff | Idle;
    ...
    terminal state Crashed;
}
```

Declaration proofs:

* `E4106` duplicate state, unknown target/initial, `terminal` with targets, or
  more than 64 states.
* `E4102` every state must be reachable from `initial(..)`.
* `E4103` a state without successors must be marked `terminal`.

Use-site proofs:

* Values: `F::new()` yields the initial state. `F::S` may appear only in
  patterns and as an operand of `==`/`!=`; assigning to any place whose type
  contains an fsm is forbidden (`E4105`). The **only** way to change state is
  the transition statement `place -> S`.
* `E4101`: a flow-sensitive analysis tracks, for every fsm-typed place, the set
  of states it may hold. `place -> S` is legal only if **every** possible
  current state declares `S` as a successor. `match place { .. }` arms and
  `if place == F::S` / `!=` narrow the set (conditions are analysed in
  execution order, so a later change in the same condition discards it); a copy
  starts out with what is known about the original at the moment it is taken;
  joins take the union; loops are iterated to a fixpoint (a place still
  changing after 64 rounds is taken to be in any state); places of unknown
  provenance (parameters, call results) may hold any state; passing a place
  `mut` resets its knowledge. A `where` clause (§6.1) says more about both.
* `E4104`: a `match` over an fsm must cover all states (or have `_`), even
  states that the analysis has ruled out.

### 6.1 States of parameters

Every function is checked on its own. A `where` clause after the return type
tells its callers which states it accepts, and in which it leaves a machine:

```tachyon
impl Vehicle {
    fn launch(mut self, t: f32) where self.mode in Armed -> Takeoff {
        self.mode -> Takeoff;       // legal: `mode` is known to be Armed
        self.thrust = t;
    }
}
```

```
fn f(..) -> T where <place> in <states> [-> <states>], ..  { .. }
```

A place is a parameter, or a field reached from one (`d.nav.mode`); it must be
an fsm. States are joined with `|`; `_` before the arrow means any state.

* `m in A | B`: the machine is in one of these states on entry. The body starts
  with that knowledge, and every call must prove it (`E4107`). An argument
  passed by value is a copy, so its state is the one it had when it was
  evaluated.
* `-> C | D`: the machine is in one of these states on return. Every `return`,
  every `?` and the end of the body must prove it (`E4108`), and the caller
  knows it after the call. Without it, a machine passed `mut` may be in any state
  afterwards. The promise does not depend on the state on entry.
* `E4109`: a clause that names a machine or a state twice, says nothing
  (`m in _`), makes a promise about a parameter passed by value, or stands on a
  `@task`, which the scheduler calls in whatever state its data is in.

The clause has no effect on the generated code. On an `extern "C"` function the
accepted states are checked at each call, but the promise is trusted: `tyc` does
not see the C code. C code that calls a Tachyon function is not checked either;
the generated header repeats the clause as a comment.

## 7. Real-time verification

A function is *real-time* if it carries `@realtime`, `@stack_max(N)` or `@task`.
For every real-time function the compiler proves on the typed HIR:

1. **E4001 no recursion** – Tarjan SCC over the whole-program call graph; any
   real-time function in a cycle is rejected with the cycle path.
2. **E4002 real-time calls only** – callees must be real-time functions or
   `@realtime extern "C"` declarations.
3. **E4003 bounded loops only** – `while` and bare `loop` are rejected; `for`
   ranges must have compile-time constant bounds; `loop(max = N)` is bounded
   by construction.
4. **E4004 no allocation / blocking / untrusted FFI** – `print`, `println`
   and non-`@realtime` externs are rejected.
5. **E4005 static stack budget** – the worst-case stack depth of the call DAG
   rooted at each `@stack_max(N)` function must be ≤ N. Real-time externs
   reachable from a budgeted function must declare their own `@stack_max(K)`.

### 7.1 Frame model

The verifier uses an explicit, documented, conservative abstract frame model
for the selected target (`--target cortex-m` default, or `host`):

```
frame(f) = round_up(overhead + Σ slots, stack_align)
slots    = every parameter (mut params = one pointer), every `let`,
           pattern binding, `for` variable and its bound, `loop(max)`
           counter, every compiler temporary, every aggregate literal and
           aggregate-typed call result, by-value arguments of externs, and
           the function's own aggregate return value — each aligned to its
           natural alignment, with NO slot reuse
worst(f) = frame(f) + max(worst(callee) for callee in calls(f))
           where library routines count as callees
```

| Target | pointer | f64/i64 align | overhead (prologue) | frame rounding (incl. realignment) |
|---|---|---|---|---|
| `cortex-m` | 4 | 8 | 40 (`push {r4-r11, lr}` + pad) | 8 |
| `host` (x86-64/AArch64) | 8 | 8 | 64 (return address + callee-saved GPRs) | +64 B realignment slack, rounded to 64 (AVX-512 frames) |

The model is deliberately conservative and is *checked against reality*:
`tyc stack-check file.ty` compiles the generated C with `-O2 -fstack-usage`
and verifies, per function and along every worst-case chain, that the C
compiler's actual frames never exceed the model. The test suite does this for
every example and run test with GCC (and Clang when present), both for the
compiler's default target and for `-march=x86-64-v3` / `-march=x86-64-v4`,
whose AVX stores make compilers realign frames to 32/64 bytes.

Library routines have a fixed stack cost, measured and rounded up:

| Library stack (bytes) | `cortex-m` (newlib, libgcc) | `host` (glibc) |
|---|---|---|
| `f64` arithmetic, 64-bit division, conversions with `f64`/64-bit integers, float→int, `trace` | 96 | 0 (inline) |
| `sqrt`, `atan2`, float `%` | 128 | 256 |
| `sin`/`cos`/`tan` f32 · f64 (reduction of large arguments) | 512 · 896 | 256 · 256 |

An extern's `@stack_max(K)` covers its own frame and callees; arguments passed
to it by value are charged to the caller. `tests/target.rs` runs random
programs on an emulated Cortex-M4F and on the host and checks that the deepest
stack write never exceeds the bound. `tyc check --stack-report` prints the
per-function frame and worst-case chain.

The port's `tyrt_irq_save` and `tyrt_irq_restore` (§7.2) may each use 32 bytes
on `cortex-m`.

#### The whole program

On `cortex-m` the report ends with a bound for the whole program, for the case
that `main`, all tasks and all handlers share one stack:

```
total = Σ over levels of max(worst(f) for f in level) + 108 · (levels - 1)
```

A level is a set of contexts that do not preempt each other (§7.2): `main`, the
tasks of one rate, or the handlers of one priority. Each level is taken to be
preempted at its deepest point. An interrupt entry pushes 108 bytes: 26 words,
including the floating-point registers, and one word of alignment.

`tyc check --stack-size N` (bytes, or `NK` for KiB) rejects a program whose
total is above N (`E4007`). There is no total if a level has no bound: if it
reaches recursion, `print`/`println`, or an extern without `@stack_max`. If that
is only `main`, the report says how much the other levels add to it.

Not included, because `tyc` does not see it: C code that runs before `main` or
between a vector and a task or handler (a scheduler, for example), and handlers
written in C. Under an RTOS that gives each task its own stack, add up only the
levels that share one; the report lists each.

### 7.2 Interrupts and shared state

```tachyon
static mut SAMPLES: RingBuf<f32[V], 8> = RingBuf::new();

@isr(priority = 3)                       // interrupt handler
fn adc_isr() { SAMPLES.push(adc_read()); }

@task(rate = 100[Hz])
fn filter() {
    let mut avg: Option<f32[V]> = None;
    critical { avg = SAMPLES.average(); SAMPLES.clear(); }   // interrupts off
}
```

* `static mut NAME: T = const_expr;` declares mutable global state (it may be
  `pub` and is accessed as `NAME` or `m::NAME`). Initialisers are
  compile-time constants (`E2014`); statics may not hold an fsm (`E4203`).
* `@isr(priority = N)` (N in 1..=255, higher preempts lower) marks an
  interrupt handler: real-time verified, no parameters, returns `()`
  (`E4006`), and never called from code (`E4204`). It can also have a `rate`
  (§7.3). The C output defines `TY_ISR_<NAME>_PRIORITY`.
* `critical { .. }` runs with interrupts disabled. Control flow may not leave
  it early (`return`, `?`, or `break`/`continue` to an outer loop: `E4202`).
* **Race proof (`E4201`).** Execution contexts are `main` (background),
  every `@task` and every `@isr`, ordered for preemption as
  `main < tasks (by rate) < interrupt handlers (by priority)`; contexts of
  equal priority do not preempt each other. Each static access is attributed
  to every context whose call graph reaches it, and counts as *protected* if
  it is inside `critical`, or in a function reached only from inside one. An
  unprotected access is rejected if a context that can preempt it also
  accesses the same static and either access writes (read/read is fine).
  The highest-priority accessor therefore needs no critical section.
* A function that no context reaches is still callable from C (every function
  has external linkage), so it is analysed as a background context of its own.
* A task called directly from `main` runs in both contexts and is checked in
  both; on a host, simulate the scheduler and interrupts from C instead.
* In C, statics are internal-linkage globals `tys_<name>`, and `critical`
  lowers to `tyrt_irq_save()` / `tyrt_irq_restore()` around
  `atomic_signal_fence` compiler fences. The platform port supplies the two
  hooks (on Cortex-M: save `PRIMASK` and `__disable_irq()`, then restore it);
  compiling with `-DTY_HOST` (as `tyc build`/`run` do) provides no-op host
  versions. The fences keep the C compiler from moving shared data out of the
  section, so the hooks need not be compiler barriers themselves. With a C
  compiler that has no `<stdatomic.h>`, define `TYRT_FENCE()` as such a barrier;
  the generated file refuses to compile without one.
* Scope: one core, and interrupt masking as the only lock.

### 7.3 Execution time

`tyc` estimates the worst-case execution time (WCET) of every function whose
control flow is bounded, in abstract cycles from a per-target cost table:

* sequences add; `if` and `match` take their most expensive branch, plus the
  comparisons and branch penalties that reach it; calls add the callee's
  worst case plus call overhead;
* moving an aggregate (assignment, `let`, by-value argument, return, literal,
  `match` scrutinee, `unwrap_or`, ...) costs one load and store per word, plus
  a `memcpy` call for more than eight words; using a field or element in place
  copies nothing;
* `for` loops with constant bounds and `loop(max = N)` multiply their body
  cost (plus per-iteration overhead) by the trip count;
* `while`, unbounded `loop`, recursion, `print`/`println` and externs
  without a declared `@wcet_max` make the estimate unbounded.

`@wcet_max(N)` on a function is a verified budget (implies `@realtime`);
exceeding it, or being unbounded, is `E4301`, with a breakdown into own code
and each callee (call count bound × callee worst case). On an
`extern "C"` function, `@wcet_max(N)` *declares* its worst case.

`--wcet-report` prints the cycles of each function, and with a clock the time.

#### Deadlines

With `tyc check --cpu-mhz F`, every `@task`, and every `@isr` with a `rate`,
must be done before it is due again; otherwise it is `E4302`. `rate` says how
often an interrupt comes *at most*:

```tachyon
@isr(priority = 3, rate = 8[kHz])
fn adc_isr() { .. }
```

The worst-case response `R` of a context `i` is the smallest solution of

```
R = B + C(i) + Σ over other contexts j of equal or higher priority of ceil(R / T(j)) · C(j)
C = worst case of the function + interrupt entry and exit
B = the longest `critical` section of any context of lower priority
T = 1 / rate
```

with the priorities of §7.2. It must not exceed `T(i)`. `main` counts for `B`,
and so does a function that only C can call; it does not matter if `main` itself
has no bound. A `critical` section that has none is `E4302` too, as is a task or
rated handler without one, or a total load above 100%. An `@isr` without a
`rate` is assumed never to come, which is a warning (`E4303`). `--wcet-report`
lists the response and the longest wait for a `critical` section per context.

The proof assumes that each task starts as soon as it is due, and that C code
neither masks interrupts for longer than the longest `critical` section nor
takes time of its own: a scheduler or a handler in C is not counted.
`tests/timing.rs` measures the responses of random programs on an emulated
Cortex-M4F; the longest come within 1% of the bound.

| Operation (cycles) | `cortex-m` (M4F-like) | `host` |
|---|---|---|
| integer add/sub/logic/compare · multiply | 1 · 1 | 1 · 3 |
| integer divide/remainder (total division adds a branch) | 12 + 3 | 25 + 15 |
| 64-bit integer arithmetic · divide/remainder | 12 · 160 + 3 | 3 · 40 + 15 |
| `f32` add/mul · divide · compare | 1 · 14 · 3 | 4 · 12 · 3 |
| `f64` add · mul · divide · compare | 160 · 1000 · 1450 · 90 (software) | 4 · 4 · 15 · 3 |
| float `%` f32 · f64 (library loop) | 2800 · 35000 | 1500 · 12000 |
| load · store · taken branch · call | 2 · 1 · 3 · 6 | 4 · 1 · 15 · 5 |
| `sqrt` f32 · f64; `atan2` f32 · f64 | 50 · 1900; 200 · 4800 | 15 · 20; 200 · 600 |
| `sin`/`cos`/`tan` f32 · f64 | 3000 · 20000 | 200 · 600 |
| float→int cast to 32 · 64 bits (saturating helper, plus call); other conversions with `f64`/`i64` | 400 · 1100; 80 | 12 · 12; 5 |
| loop iteration · `critical` entry+exit | 3 · 6 | 2 · 30 |
| atomic increment (`trace`) · interrupt entry+exit | 10 · 70 | 25 · 200 |

The `cortex-m` library costs are 1.5 times the worst instruction count
measured on newlib and libgcc over ordinary, huge, tiny and subnormal
operands. Typical calls are much cheaper; the worst case is usually set by the
reduction of a huge argument or by subnormal numbers.
`tests/target.rs` checks that the instructions executed by random programs on
an emulated Cortex-M4F never exceed the estimate. The `host` column is a rough
guide and is not measured.

The model ignores caches, wait states and bus contention: it is a design-time budget, not a certified WCET.
Validate tight budgets on target (cycle counter or trace).

## 8. FFI

```tachyon
@realtime @stack_max(48) extern "C" fn hal_baro_read_pa() -> f32[Pa];
extern "C" fn log_blackbox(v: f32);
```

Units are erased in the C signature. `mut` parameters become pointers.
Tachyon functions are emitted as `ty_<name>` with external linkage, so C code
(an ISR, an RTOS task, a HAL callback) can call them; `tyc emit-c --header`
writes the matching prototypes and types, in a header that C (C99 or later)
and C++ (C++11 or later) can include. Types are spelled `ty_<name>`, and
containers `tyc_<..>`. A field or parameter keeps its name unless that is a
keyword of C or C++, a common macro or library name, all upper case, or starts
with `_` or `ty`; then it ends in `__` (`class__`, `KP__`).

An `extern "C"` function has the same name in C, so it cannot be called `main`
or have the name of a C keyword (`E1008`). Its C definition must match the
declared types. `tyc` does not see that definition, but the C compiler can check
it against the generated header, in the file that defines the function:

```c
#define TY_DECLARE_EXTERNS
#include "fc.h"

float hal_baro_read_pa(void) { .. }     // an error if the types differ
```

This also declares the `critical` hooks of section 7.2 if the program needs
them. The types must be the same, not just the same size: where `int32_t` is
`long`, as with `arm-none-eabi-gcc`, a function declared to return `i32` must be
defined with `int32_t`, not `int`. Without the macro the header does not mention
these functions.

`tyc` cannot check what C code does with the pointers of `mut` parameters. The
proofs rely on C code to keep the Law of Exclusivity too:

* pointers that it passes to one `ty_<name>` function do not overlap;
* it does not keep a pointer that an `extern "C"` function received after that
  function returns;
* an `extern "C"` function does not call back a Tachyon function that uses a
  static which is passed `mut` in a call that is still running.

## 9. Code generation (C11)

* All types map to fixed-width C types (`<stdint.h>`, `<stdbool.h>`);
  containers and Option/Result monomorphise to `typedef struct`s, and each
  instance of a generic item is a C function or struct of its own.
* No `malloc`, no VLAs, no GNU extensions; the output builds warning-free with
  `-std=c11 -pedantic -Wall -Wextra -Werror` under GCC and Clang
  (`-Wno-type-limits -Wno-tautological-compare` are passed so that comparisons
  the *user* writes, such as `u >= 0` on an unsigned value or the NaN check
  `x != x`, are not fatal). What these compilers report as infinite recursion is
  an error in Tachyon (`E2022`, section 4), unless it takes a contradiction that
  only they see, such as `a < b && a >= b`.
* Integer arithmetic is lowered through tiny `static inline` helpers with
  defined semantics (wrapping, total division, saturating float→int casts),
  so arithmetic in the generated C contains no undefined behaviour. Only the
  helpers a program uses are emitted.
* Floating-point results do not depend on compiler flags: the generated file
  turns off fused multiply-add contraction, which Clang and GCC (outside
  `-std=c11`) otherwise apply, and refuses to build with `-ffast-math` or
  `-ffinite-math-only`, which would delete the NaN check in float→int casts.
* Evaluation order is preserved: whenever one operand has side effects and
  another reads mutable state (a `mut` variable, by-reference parameter or
  static), the earlier one is evaluated into a temporary first. Loop conditions
  re-evaluate such temporaries on every iteration, and the right-hand side of
  `&&` / `||` runs only when it is needed.
* Constants are folded with run-time semantics: integers wrap, shift counts are
  masked, and every `f32` intermediate is rounded to single precision.
  (Trigonometric constants may differ from the C library in the last digit.)
* `<math.h>` and `<stdio.h>` are included only when used.
* Units are fully erased: `.to[u]()` lowers to a multiplication by an exact
  constant; everything else is plain arithmetic.
* `fn main()` becomes C `int main(void)`.

## 10. Tooling

| Command | Purpose |
|---|---|
| `tyc check f.ty [--target T] [--stack-report] [--wcet-report] [--cpu-mhz F]` | run every static proof; print the stack and execution-time reports; with a clock, check task schedulability |
| `tyc emit-c f.ty [-o f.c] [--header f.h]` | emit the C11 translation unit (and a C header for integration) |
| `tyc build f.ty [-o exe] [--link hal.c] [--cflag F]` | verify, emit C and compile it with the strict flags |
| `tyc run f.ty [--link hal.c] [--trace]` | build and run on the host; `--trace` echoes `trace()` records |
| `tyc stack-check f.ty [--cc CC]` | compare the frame model with `CC -O2 -fstack-usage` |
| `tyc explain E2002` | explain an error code |
| `tyc test [f.ty] [--only NAME]` | run tests, §2.7 |
| `tyc new dir --board B`, `tyc flash` | firmware for a board, §10.1 |
| `tyc new`, `add`, `remove`, `update`, `fetch`, `tree` | packages, §2.6 |
| `tyc lsp` | a server for the Language Server Protocol 3.17, on standard input and output |

The language server checks the text in the editor, not the files on disk. A module
is checked as a part of the programs that import it: their main files are looked for
in the directories above it, up to the open folder. Besides the standard requests it
answers `tachyon/emitC` and `tachyon/report`, with a `textDocument`, by the C code
and by the stack and time reports as text, and `tachyon/main` by the `uri` of the
main file. The `initializationOptions` are `target`, `cpuMhz` and `stackSize`, which
mean the same as the options of `tyc check`.

### 10.1 Boards

`[board]` in `tachyon.toml` makes a package firmware for an STM32F4 board:

```toml
[board]
name = "blackpill-f411"
crystal = 25                                  # MHz; only if yours has another one
interrupts = { EXTI0 = "button_pressed" }     # an `@isr` function, by its full name
```

`tyc new dir --board name` makes such a package. `board.ty` and `board/hal.c` in it
are its own, to be changed: what they declare with `@stack_max` and `@wcet_max` is
trusted (§8). `tyc check` and editors use the clock of the board (§7.3).

`tyc build` makes `build/<package>.elf` and `.bin` with `arm-none-eabi-gcc` (or `--cc`),
from the program, the C files of all packages, and generated code:

* **Tasks.** Each different rate has a hardware timer of its own, up to six (TIM5, TIM2,
  TIM4, TIM9 to TIM11), whose interrupt calls the tasks of that rate. A period is never
  shorter than declared, and at most 0.02% longer.
* **Priorities** of tasks and `@isr` functions are those of §7.2, up to 16 levels.
* **State.** A task with a parameter of struct type `S` gets what `S::new()` returns,
  which must be a function without parameters. An fsm begins in its initial state.
* **`main`** runs first, before any task, with the clock at full speed. The tasks start
  when it ends, or when it calls `board_start_tasks` (`board::start()`). When it has
  ended, the processor sleeps between interrupts.
* **Stack.** It has the size proven for the whole program (§7.1), plus 32 bytes for each
  level and 128 for the start. A `main` without a bound, because it prints for example,
  gets 6 KiB. The stack is at the start of the memory, so that one that is too deep
  after all stops the program instead of changing data.
* **Faults** of C code or the hardware, and interrupts that nobody handles, end in
  `board_fault` in `board/hal.c`, on a new stack and with interrupts off. Then
  everything stops.
* Lines of `EXTI` interrupts are acknowledged before the handler runs. Other interrupts
  must be switched on in the device, and acknowledged there, by C code.

An interrupt handler that is not connected, a task whose state has no `new`, and a stack
without a bound (except that of `main`) are errors of `tyc build`.

`tyc run` runs the firmware in `qemu-system-arm`, with an STM32F405 whatever the board;
`--seconds N` ends it after this time in the program, and `--fast` does not wait for
the real time. Rates up to 1 kHz are at most 1% too low there, and an instruction takes
4 ns, so do not measure speed with it. The emulator has timers for three rates and
serial ports, but no pins, pulses, converter, I2C or receiver, and does not run the clock setup.
`tyc flash` builds the firmware and writes it with
`st-flash`, `openocd` or `dfu-util`, the first of them that succeeds.

The proof of deadlines ignores wait states of flash and buses (§7.3), which matter at
these clocks: leave a margin, and measure on the board.

## 11. Diagnostics

Every diagnostic has a stable code; `tyc explain E2002` prints its
documentation. See `docs/ERRORS.md` for the catalog.

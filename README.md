# Tachyon

**Tachyon** (`.ty`) is a compiled, statically typed systems language for
robotics, autonomous drones and hard real-time embedded systems. The `tyc`
compiler proves physical-unit correctness, memory safety, real-time
schedulability properties and state-machine correctness at compile time, then
emits portable, dependency-free **C11** that builds warning-free under GCC
and Clang with `-std=c11 -pedantic -Wall -Wextra -Werror`.

```tachyon
const GRAVITY: f32[m/s^2] = 9.81[m/s^2];
const MAX_THRUST: f32[m/s^2] = 24.0[m/s^2];

struct PidController {
    kp: f32[1/s^2],
    ki: f32[1/s^3],
    kd: f32[1/s],
    integral: f32[m*s],
    prev_error: f32[m],
}

fsm FlightMode initial(Idle) {
    state Idle     -> Armed;
    state Armed    -> Takeoff | Idle;
    state Takeoff  -> Hover | Failsafe;
    state Hover    -> Land | Failsafe;
    state Land     -> Idle | Failsafe;
    state Failsafe -> Idle;
}

@realtime
@stack_max(256)
fn compute_vertical_accel(
    mut pid: PidController,
    target_alt: f32[m],
    current_alt: f32[m],
    dt: f32[s]
) -> f32[m/s^2] {
    let err: f32[m] = target_alt - current_alt;
    pid.integral = clamp(pid.integral + err * dt, -10.0[m*s], 10.0[m*s]);
    let deriv: f32[m/s] = (err - pid.prev_error) / dt;
    pid.prev_error = err;

    let command: f32[m/s^2] =
        (pid.kp * err) +
        (pid.ki * pid.integral) +
        (pid.kd * deriv) +
        GRAVITY;

    return clamp(command, 0.0[m/s^2], MAX_THRUST);
}
```

compiles to (units fully erased, zero runtime cost):

```c
float ty_compute_vertical_accel(ty_PidController *pid, float target_alt, float current_alt, float dt) {
    float err = (target_alt - current_alt);
    (*pid).integral = tyrt_clamp_f32(((*pid).integral + (err * dt)), (-10.0f), 10.0f);
    float deriv = ((err - (*pid).prev_error) / dt);
    (*pid).prev_error = err;
    float command = (((((*pid).kp * err) + ((*pid).ki * (*pid).integral)) + ((*pid).kd * deriv)) + tyk_GRAVITY);
    return tyrt_clamp_f32(command, 0.0f, tyk_MAX_THRUST);
}
```

**New here? The [tutorial](docs/TUTORIAL.md) goes from the first line to an autopilot for a
simulated drone, step by step.**

## The four pillars

### 1. Zero-cost compile-time SI dimensional analysis

Units are exponent vectors over `[kg, m, s, A, K, rad]` plus an **exact**
scale (a reduced rational times a power of π, so `deg = π/180 rad` is exact).
`f32[N]` *is* `f32[kg*m/s^2]`; `f32[m]` is *not* `f32[cm]`.

```
error[E2002]: unit mismatch in `+`: `f32[m]` vs `f32[cm]`
 --> demo.ty:4:13
  |
4 |     let x = a + b;
  |             ^^^^^
  |             - this has unit `m`
  |                 - this has unit `cm`
  |
  = help: convert explicitly with `.to[m]()`

error[E2003]: unit mismatch: expected `f32[rad]`, found `f32[deg]`
 --> demo.ty:5:21
  |
5 |     let h = heading(yaw);
  |                     ^^^ argument has unit `deg`
  |
  = help: convert explicitly with `.to[rad]()`
```

`*` and `/` combine exponents, `sqrt` halves them (odd exponents are `E2004`),
trigonometry demands `rad`, and `.to[u]()` lowers to one multiplication by an
exact constant. `println("{}", v)` prints `12.5 m/s`.

### 2. Memory safety without GC or lifetimes

Value semantics, no heap, no pointers in the language. Mutation is visible at
**both ends** (`fn f(mut p: T)` / `f(mut x)`), and the **Law of Exclusivity**
forbids aliasing a `mut` argument for as long as the call runs, also through a
static that the called function uses itself (disjoint struct fields are fine):

```
error[E3001]: overlapping access to `pid` violates the Law of Exclusivity
  --> demo2.ty:11:16
   |
11 |     update(mut pid, pid.prev);
   |                ^^^ `pid` is passed as `mut` here
   |                     -------- while it is also accessed here
```

Fixed-capacity `Array<T, N>` and `RingBuf<T, N>` live on the stack. `a[i]`
must be **proven** in bounds. The compiler follows integer variables through
assignments, conditions and loops, so `if i >= 0 && i < 8 { xs[i] }` and
`xs[clamp(i, 0, 7)]` are fine; otherwise use `.get(i) -> Option<T>`.
`Option`/`Result` with exhaustive `match` and `?`. Nothing can panic.

### 3. Hard real-time static proofs

`@realtime`, `@stack_max(N)` and `@task(rate = 400[Hz])` functions are verified
on the typed HIR: no recursion (Tarjan SCC, `E4001`), only real-time callees
(`E4002`), only bounded loops (`E4003`), no allocation/blocking I/O/untrusted
FFI (`E4004`), and a **worst-case stack budget over the whole call DAG**
(`E4005`) with a per-function byte breakdown:

```
error[E4005]: stack budget exceeded: worst case 608 bytes > @stack_max(256)
  --> demo4.ty:12:4
   |
12 | fn vision_task(f: Frame) -> f32 {
   |    ^^^^^^^^^^^
  ::: demo4.ty:11:1
   |
11 | @stack_max(256)
   | --------------- budget declared here
   |
   = note: worst-case call chain (target `cortex-m`):
                vision_task                296 B  (params 256, locals 0, temps 0, overhead 40)
             -> blur                       312 B  (params 256, locals 8, temps 4, overhead 44)
             total 608 B > budget 256 B (over by 352 B)
```

The frame model is explicit (SPEC §7.1) and **checked against reality**:
`tyc stack-check` compiles the generated C with `-fstack-usage` and the test
suite asserts that GCC's and Clang's real frames never exceed the model.

`--stack-report` also adds up the whole program, with `main`, tasks and nested
interrupt handlers on one stack, and `--stack-size 4K` turns that total into a
checked limit (`E4007`):

```
whole program on one stack, each level preempted at its deepest point
  `main`                                          140 B
  interrupt entry                                 108 B
  task `filter` (100 Hz)                          176 B
  interrupt entry                                 108 B
  handler `adc_isr` (priority 3)                   56 B
  total                                           588 B
```

### 4. Verified finite state machines

`fsm` declarations are checked for reachability (`E4102`) and unintended sink
states (`E4103`). A flow-sensitive analysis tracks the set of states each
fsm-typed place may hold (narrowed by `match` and `==`, joined at merges,
iterated to a fixpoint in loops) and proves every `place -> State` legal:

```
error[E4101]: illegal transition `m -> Fly`: fsm `Mode` declares no transition Fly -> Fly
  --> demo3.ty:10:14
   |
10 |         _ => m -> Fly,
   |              ^^^^^^^^
  ::: demo3.ty:1:5
   |
 1 | fsm Mode initial(Idle) {
   |     ---- fsm declared here
   |
   = note: at this point `m` may be in states: Armed, Fly
   = note: legal transitions from Fly: Idle
   = help: narrow the current state first, e.g. `match m { .. }` or `if m == Mode::X { .. }`
```

A function can say which states it accepts and which it leaves behind. Each
call is checked against the first (`E4107`) and each way out of the function
against the second (`E4108`), so the proof carries across functions:

```tachyon
fn launch(mut v: Vehicle) where v.mode in Armed -> Takeoff {
    v.mode -> Takeoff;
}
```

States can't be forged (`E4105`): fsm values come from `Fsm::new()` and change
only through transitions; `match` must be exhaustive (`E4104`).

## Execution-time budgets

Every function with bounded control flow gets a worst-case cycle estimate
from a documented cost model (Cortex-M4F-like by default). `@wcet_max(N)`
turns it into a checked budget:

```
error[E4301]: execution time budget exceeded: worst case 3611 cycles > @wcet_max(3000)
 --> w.ty:8:4
  |
8 | fn fusion() {
  |    ^^^^^^
 ::: w.ty:7:1
  |
7 | @wcet_max(3000)
  | --------------- budget declared here
  |
  = note: worst-case breakdown (cost model `cortex-m`):
            own code                      163 cycles
            read_imu                     3200 cycles  (up to 8 calls x 400)
            filter                        248 cycles  (up to 8 calls x 31)
            total 3611 > budget 3000 (over by 611)
  = help: reduce loop trip counts, avoid f64 and division on FPU-less paths, or raise the budget
```

```bash
./target/release/tyc check examples/drone/main.ty --wcet-report --cpu-mhz 168
```

With a clock, `tyc` also proves that every task and interrupt handler is done
before it is due again, even if everything that can get in its way does so at
the worst moment: tasks and handlers of higher or equal priority, and
`critical` sections of lower priority. Interrupts say how often they come at
most, e.g. `@isr(priority = 3, rate = 8[kHz])`. Here the CPU load is below 3%,
and a deadline can still be missed:

```
error[E4302]: `adc` can miss its deadline: it is due again after 125.00 us, but may take 181.51 us or more at 168 MHz
 --> rt.ty:4:38
  |
4 | @isr(priority = 3, rate = 8[kHz]) fn adc() { SUM = SUM + adc_read(); }
  |                                      ^^^
  |
  = note: in the worst case, by then it has waited for:
            a `critical` section in `telemetry`                   178.64 us
            its own code                                            2.86 us
  = help: shorten what it waits for, lower a rate, or use a faster clock
```

## Interrupts and shared state

`static mut` globals can be shared between `main`, `@task`s and `@isr`
interrupt handlers. The compiler attributes every access to the contexts that
can reach it and rejects any unprotected access that a higher-priority
context could interleave with:

```
error[E4201]: data race on `SAMPLES`: read here without masking interrupts
  --> isr.ty:15:15
   |
15 |     let avg = SAMPLES.average();      // race: the ISR can push mid-read
   |               ^^^^^^^ in task `filter` (100 Hz)
  ::: isr.ty:10:5
   |
10 |     SAMPLES.push(adc_read());
   |     ------- interrupt handler `adc_isr` (priority 3) can preempt it and writes `SAMPLES` here
   |
   = help: wrap the access in `critical { .. }`, or touch the data only from one context
```

`critical { .. }` masks interrupts (no early exits allowed), and the
highest-priority accessor needs no masking at all. See SPEC §7.2 and
`examples/adc_isr.ty`.

## Modules

Programs can span several files. `import a::b;` loads `a/b.ty` relative to
the root file, items are private unless marked `pub`, and every proof (units,
exclusivity, FSM transitions, recursion, stack budgets) runs across the whole
program:

```tachyon
import control::pid;
import flight::vehicle as vehicle;

const DT: f32[s] = 10.0[ms].to[s]();

@task(rate = 100[Hz])
@stack_max(512)
fn control(mut v: vehicle::Vehicle) {
    match v.mode {
        vehicle::FlightMode::Hover => {
            let t = v.pid.compute_vertical_accel(10.0[m], v.alt, DT);
            v.integrate(t, DT);
        }
        _ => {}
    }
}
```

Types get methods with `impl` blocks: `mut self` methods are mutating calls
that obey the same exclusivity rules as `mut` arguments, and associated
functions are called as `pid::PidController::new(..)` (SPEC §2.3).

Diagnostics point into whichever file holds the problem, reports use
qualified names (`control::pid::PidController::compute_vertical_accel`), and
the C output names it `ty_control__pid__PidController__compute_vertical_accel`.

### Packages

A project can use code of others, from a git repository or a directory:

```bash
tyc new drone
```

```bash
cd drone && tyc add https://github.com/someone/filters
```

This finds the latest release (a tag such as `v1.2.0`), and writes it into
`tachyon.toml` and its commit into `tachyon.lock`, so that everybody builds the same:

```toml
[dependencies]
filters = { git = "https://github.com/someone/filters", version = "1.2.0" }
```

`import filters::lowpass;` then works like a module of your own, and all proofs go
through it. `tyc run` needs no file here, and no network once the packages are
there. A library is a directory with `tachyon.toml` (`tyc new filters --lib`); to
publish it, push it with a tag. See SPEC §2.6.

### Tests

```tachyon
@test
fn mean_keeps_the_unit() {
    let m = mean(1.0[m], 2.0[m]);
    assert(m == 1.5[m]);
    assert(m < 2.0[m], "m is {}", m);
}
```

`tyc test` runs all tests of a package, `tyc test file.ty` those of a file:

```text
ok     stats::mean_keeps_the_unit
FAILED stats::median_of_three
  stats.ty:31:5: assert(median(xs) == 2.0[m])
      left:  3 m
      right: 2 m
1 passed, 1 failed
```

A failed `assert` does not end the test, since nothing after it can crash. Tests are
left out of the program that you build. See SPEC §2.7.

### Boards

```bash
tyc new blink --board nucleo-f411re
```

makes a program for an STM32F4 board: tasks, a button, an LED, and `println` on the
serial port. There are functions for motors, analog inputs, sensors with
I2C and a radio receiver. In it,

* `tyc run` runs the firmware in an emulator (QEMU), so you can start without a board;
* `tyc flash` builds it and writes it to the board;
* `tyc check` proves the deadlines for the clock of that board, and `tyc build` gives
  the stack exactly the size that is proven;
* `tyc test` runs the tests on your computer.

Each rate of `@task`s has a hardware timer of its own: there is no operating system and
no scheduler. Boards: `nucleo-f401re`, `nucleo-f411re`, `nucleo-f446re`,
`blackpill-f411`, `discovery-f407` and `olimex-h405` (STM32F405, as on many flight
controllers). You need `arm-none-eabi-gcc`. See SPEC §10.1.

**This has run in the emulator, not yet on real boards.** Clocks and pins were checked
against the limits in the manuals. Try new hardware without propellers.

## Generics

One filter, `max` or PID controller serves every number type and unit. Types,
units and sizes are parameters:

```tachyon
struct Pid<T: Float[1], [E], [O]> {     // number type, unit of the error, unit of the output
    kp: T[O/E],
    ki: T[O/(E*s)],
    sum: T[E*s],
}

impl Pid<T, [E], [O]> {
    @realtime
    fn step(mut self, err: T[E], dt: T[s]) -> T[O] {
        self.sum += err * dt;
        return self.kp * err + self.ki * self.sum;
    }
}

fn mean<T: Float[1], const N>(xs: Array<T, N>) -> T { .. }

struct Vehicle { altitude: Pid<f32, [m], [N]>, heading: Pid<f64, [deg], [V]> }
```

A generic item is checked once for all arguments, so its units are right for
every unit it can be used with:

```
error[E2003]: unit mismatch: expected `T`, found `T[unit(T)]`
 --> demo.ty:1:35
  |
1 | fn sq<T: Num>(a: T) -> T { return a * a; }
  |                                   ^^^^^ return value has unit `unit(T)^2`
  |
  = note: `T` may have any unit, written `unit(T)` here
  = help: for numbers without a unit, declare `T: Num[1]` or `T: Float[1]`
```

Each use with new arguments then becomes an ordinary C function, and array
bounds, stack, execution time and state machines are proven for each of them.
See SPEC §2.4 and `examples/generic_control.ty`.

### Traits

A trait says what a function needs from a type. One flight loop then works with
every sensor that has it:

```tachyon
trait Sensor<[U]> {
    @realtime
    fn read(mut self) -> f32[U];
    fn mean(mut self) -> f32[U] { return (self.read() + self.read()) / 2.0; }   // default
}

impl Sensor<[m]> for Lidar { .. }
impl Sensor<[m]> for Baro { .. }

@realtime
fn hold<S: Sensor<[m]>>(mut sensor: S, target: f32[m]) -> f32[N] {
    return (target - sensor.read()) * 2.0[N/m];
}
```

There is no table of functions and no pointer at run time: each call is an
ordinary C call, so the stack, time and state proofs see through it. An `impl`
that does not keep what the trait promises is refused where it stands:

```
error[E2021]: `read` must be `@realtime`, as in trait `Sensor`
 --> demo.ty:8:8
  |
8 |     fn read(mut self) -> f32[m] { return self.height; }
  |        ^^^^
 ::: demo.ty:3:8
  |
3 |     fn read(mut self) -> f32[U];
  |        ---- declared here
  |
  = help: write `@realtime` before `fn`
```

See SPEC §2.5 and `examples/sensors.ty`.

## Quick start

For a first program, see the [tutorial](docs/TUTORIAL.md). To try the examples here:

```bash
cargo build --release
```

```bash
./target/release/tyc check examples/flight_controller.ty --stack-report
```

```bash
./target/release/tyc run examples/altitude_hold_sim.ty
```

```bash
./target/release/tyc run examples/imu_attitude.ty --link examples/imu_attitude.c
```

```bash
./target/release/tyc run examples/drone/main.ty
```

```bash
./target/release/tyc emit-c examples/flight_controller.ty -o fc.c --header fc.h
```

In the C file that implements the program's `extern "C"` functions, define
`TY_DECLARE_EXTERNS` before including the header. The C compiler then rejects a
definition whose types differ from the declaration in Tachyon (SPEC §8).

| Command | Purpose |
|---|---|
| `tyc check f.ty [--target cortex-m\|host] [--stack-report] [--wcet-report] [--cpu-mhz F] [--stack-size N]` | run every static proof; stack and execution-time reports; task schedulability |
| `tyc emit-c f.ty [-o f.c] [--header f.h]` | emit C11 (+ header for C integration) |
| `tyc build f.ty [-o exe] [--link hal.c] [--cflag F]` | verify and compile with strict flags |
| `tyc run f.ty [--link hal.c] [--trace]` | build and run on the host |
| `tyc stack-check f.ty [--cc CC]` | compare the frame model with `CC -fstack-usage` |
| `tyc explain E4101` | explain an error code ([index](docs/ERRORS.md)) |
| `tyc test [f.ty] [--only NAME]` | [tests](#tests) of a package or a file |
| `tyc new dir --board B`, `tyc flash` | [firmware for a board](#boards) |
| `tyc new dir`, `add`, `remove`, `update`, `fetch`, `tree` | [packages](#packages) |
| `tyc lsp` | a language server for editors |

## Editor

The [extension for VS Code](editors/vscode) shows errors while you type, the types
and units that are not written, and above each real-time function its proven stack
and time. It suggests names that fit the place, renames without changing the
meaning, and runs programs and tests.

![A unit error in the editor](editors/vscode/images/editor.png)

All of it comes from the compiler: `tyc lsp` speaks the Language Server Protocol,
so other editors can use it too.

## Examples

| File | Shows |
|---|---|
| `examples/flight_controller.ty` | the canonical PID + flight-mode FSM |
| `examples/altitude_hold_sim.ty` | closed-loop simulation: 100 Hz `@task`, verified FSM mission, stack budget |
| `examples/imu_attitude.ty` (+ `.c` HAL stub) | trusted FFI with declared stack cost, `RingBuf` smoothing, `deg`↔`rad`, `Result` faults |
| `examples/adc_isr.ty` (+ `.c` hardware stand-in) | an ADC interrupt filling a `static mut` ring buffer drained by a task, proven race-free |
| `examples/generic_control.ty` | one PID controller and one filter for two axes with different units and number types |
| `examples/sensors.ty` | one flight loop for any height sensor: a trait, and a filter that turns any sensor into another |
| `examples/drone/main.ty` (+ `control/`, `flight/`) | the altitude-hold simulation split into modules (`import`, `pub`) with methods (`impl`) |

## Architecture

```
source ─▶ lexer ─▶ parser ─▶ AST ─▶ checker ─▶ typed HIR ─┬─▶ real-time verifier (E40xx)
                                    (types, units,         ├─▶ FSM flow verifier  (E41xx)
                                     memory safety)        └─▶ C11 back end ─▶ cc
```

| Module | Role |
|---|---|
| `src/lexer.rs`, `src/parser.rs` | LL(1) recursive descent; units after literals/types; nesting-bounded |
| `src/units.rs` | exact dimension/scale algebra and unit display |
| `src/check/` | name resolution, bidirectional typing with flexible literals, units, `mut`/exclusivity, exhaustiveness, generics (`generics.rs`), traits (`traits.rs`) |
| `src/symbols.rs` | the open parameters of generic definitions |
| `src/exclusive.rs` | exclusivity of statics passed `mut`, across calls |
| `src/bounds.rs` | proof that every array index is in range |
| `src/realtime.rs` | call graph, Tarjan SCC, loop/FFI rules, stack frame model and worst-case chains |
| `src/recursion.rs` | refuses recursion that can never return, with the flow analysis of `bounds.rs` |
| `src/fsm.rs` | state-set dataflow analysis for transition legality |
| `src/codegen.rs` | C11 emission: monomorphised containers, defined-semantics integer helpers, ordered evaluation |
| `src/diag.rs`, `src/errors.rs` | rustc-style diagnostics and the stable error catalog |
| `src/index.rs`, `src/check/ide.rs` | what every name stands for, recorded while checking |
| `src/package/` | `tachyon.toml`, the choice of releases, and fetching with `git` |
| `src/board/` | firmware: boards, timers and vectors, startup code, and the files of a new project |
| `src/testing.rs` | `tyc test`: finds and runs tests, and explains failures |
| `src/lsp/` | the language server: JSON, which files form a program, answers to an editor |
| `editors/vscode/` | the VS Code extension: colours, commands, and a client of the server |

## Testing

```bash
cargo test
```

* **UI tests** (`tests/ui/*.ty`): every expected diagnostic is annotated
  inline with `//~ CODE`; the suite fails on any missing or extra error.
* **Run tests** (`tests/run/*.ty` + `.out`): verify → C11 → `cc -Werror` →
  execute → compare stdout; optional `.c` files provide FFI stubs.
* **Differential tests** (`tests/differential.rs`): random expressions full of
  side effects must give the same results in a reference interpreter and in
  the compiled C, under GCC and Clang.
* **Whole programs** (`tests/programs.rs`): random programs with nested loops,
  `match`, `?`, shadowing, aggregates, calls, methods and state machines, spread
  over modules that import each other, must print what a reference interpreter
  computes, under GCC, Clang and the sanitizers; untyped literals must take the
  type of their context. `PROGRAM_CASES=N` scales both.
* **Generics** (`tests/generics.rs`): random generic programs must print the same
  as copies of them written out without generics. With a type error planted, the
  generic definition must be refused, or be right for every use of it.
  `GENERICS_CASES=N`.
* **Traits** (`tests/traits.rs`): random programs with traits, default bodies and
  types that have functions of the same names must print the same as copies in
  which every call names the function that it means. A planted error, such as a
  type without the trait or with another unit, must be refused where it is, not
  in some use, and so must a signature that differs from the trait.
  `TRAITS_CASES=N`.
* **C interface** (`tests/ffi.rs`): random functions pass structs, enums, state
  machines and containers to and from clients in C and C++ that are written from
  the generated header alone, and definitions that do not match their Tachyon
  declaration must be refused. `FFI_CASES=N`.
* **Arithmetic** (`tests/numeric.rs`): random expressions over all ten numeric
  types, casts, built-ins and unit conversions must match IEEE and
  two's-complement arithmetic bit for bit, on the host and on an emulated
  Cortex-M4F, with and without fused multiply-add. `NUMERIC_CASES=N`.
* **FSM soundness** (`tests/fsm_soundness.rs`): random programs the verifier
  accepts are executed and must never make an undeclared transition, or call or
  leave a function in a state that its `where` clause rules out. `FSM_CASES=N`.
* **Bounds, constants, exclusivity, units** (`tests/soundness.rs`): accepted
  indices are executed for every loop value; constants must equal their
  run-time value; `mut` arguments must behave like copy-in/copy-out, also when
  functions pass statics on to each other; unit
  checking must agree with an independent model. `SOUND_CASES=N` scales them.
* **Tracing** (`tests/trace.rs`): the echo and the ring must match a reference
  interpreter for random programs, and on an emulated Cortex-M4F no record may be
  lost or mixed when nested interrupt handlers trace too. `TRACE_CASES=N`.
* **Data races, real-time rules** (`tests/soundness.rs`): the race proof must
  agree with fully expanded execution traces, and forbidden loops and calls
  must be reported at every nesting depth.
* **Interrupts** (`tests/interrupts.rs`): random programs that pass the race
  proof run on an emulated Cortex-M4F while a timer fires at random instructions
  and handlers nest. No update of shared data may be lost or seen half done, the
  stack must stay within the bound for the whole program, and the same programs
  must corrupt data once masking is off. `INTERRUPT_CASES=N`.
* **Array bounds** (`tests/bounds.rs`): random programs run in a reference
  interpreter; every index that is ever out of range must have been refused.
  With those clamped, the compiled C must give the same results under the
  address and undefined-behaviour sanitizers. `BOUNDS_CASES=N`.
* **Recursion** (`tests/recursion.rs`): in random programs, a function that is
  refused must never return in an interpreter, and once each of those has a way
  to return, GCC and Clang must find no infinite recursion. `RECURSION_CASES=N`.
* **Deadlines** (`tests/timing.rs`): random tasks and handlers run on the
  emulated Cortex-M4F, each started by a timer of its own. No measured response
  may exceed the proven one, and many programs that the proof refuses must
  really miss a deadline. `TIMING_CASES=N`.
* **Stack and time bounds on target** (`tests/target.rs`): random programs run
  on an emulated Cortex-M4F; the deepest stack write and the instructions
  executed must stay within the proven bounds. Stack depth is also measured on
  the host. Needs `gcc-arm-none-eabi`, `libnewlib-arm-none-eabi` and
  `qemu-system-arm`, and is skipped without them.
* **Stack model check**: every example and run test is compiled with
  `-fstack-usage` (GCC, and Clang when present); the model must dominate.
* **Tutorial** (`tests/tutorial.rs`): every program in it runs, and must print what is
  written there, errors too.
* **Boards** (`tests/board.rs`): a new project for every board is tested, proven and run
  on an emulated STM32F405. Handlers must nest by priority, and C code that breaks the
  stack must end in `board_fault`. The clock setup runs on simulated registers, and
  must stay within the limits of each chip. A device on simulated I2C lines checks
  every bit and its timing, and that a stuck device cannot hold up a program. A simulated DMA
  fills the ring of the serial input.
* **`tyc test`** (`tests/testing.rs`): what is said about failures, crashes, tests
  without an end, and which tests of a package run.
* **Packages** (`tests/packages.rs`): in random dependency graphs everybody must get a
  release that is enough, whatever the order. Git repositories made for the test are
  added, updated, locked, moved and taken away. `PACKAGES_CASES=N`.
* **Language server** (`tests/lsp.rs`): every name in every program must be known.
  Renamed programs must give the same C code but for names, a name that is taken
  out must be suggested in its place, and whatever is typed gets an answer that
  does not depend on what was there before. `LSP_CASES=N`. The colours of the
  extension are compared with the language in `editors/vscode/test`.
* **Robustness**: deterministic mutation fuzzing of the whole corpus (no
  panics, no stack overflows, no type error that shows only in some instance of
  a generic item); `cargo test --release -- --ignored` additionally
  requires every verification-passing mutant to produce warning-free C.

The generated C has also been run under GCC's UBSan + ASan with zero findings
(integer arithmetic goes through helpers with defined wrapping, total division
and saturating float→int casts).

## Scope and limitations

Tachyon v0.1 is a complete, working vertical slice, not a production
toolchain. Known limits, by design or not yet done:

* Enums and state machines cannot be generic (SPEC §2.4). Only structs, enums and
  state machines can implement a trait, not numbers or containers; a trait cannot
  require another one, and there is no dynamic dispatch, so no list of different
  sensors (SPEC §2.5). There are no closures. Packages come
  from git repositories or directories (SPEC §2.6). There is no separate compilation, and no
  central list of packages to search.
* Shared state is `static mut` with interrupt masking as the only lock, on a
  single core (SPEC §7.2). Hardware access is via `extern "C"`.
* Execution time is estimated with an abstract per-target cycle model (no
  caches or wait states): budgets and deadlines are design-time checks, not a
  certified WCET (SPEC §7.3).
* The stack frame model is an abstract, conservative model (cross-checked
  against `-fstack-usage` on the host); certify target binaries with the
  target compiler's own stack analysis as well.
* FSM analysis looks at one function at a time; parameters start in "any state"
  unless a `where` clause says otherwise (SPEC §6.1).
* Bounds proofs follow the range of each variable, not relations between two of
  them, and not fields or statics (SPEC §5.1); anything unproven needs
  `.get(i)` / `.set(i, v)`.

See [SPEC.md](SPEC.md) for the full language definition.

## License

[MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), as you like.

# Tachyon, step by step

You will write a program that flies a small drone: up to 5 meters, wait there, and
down again. The drone is simulated, so all you need is a computer. On the way you will
see what makes Tachyon different: **mistakes that would crash a drone are found before
the program ever runs.**

It helps if you have written a program before, in any language. Every program here is
complete: you can copy it and run it. If something does not work as shown, that is a
mistake in this tutorial. Please open an issue.

1. [Install it](#1-install-it)
2. [The first program](#2-the-first-program)
3. [Numbers with units](#3-numbers-with-units)
4. [Functions and loops](#4-functions-and-loops)
5. [Lists, and results that may be missing](#5-lists-and-results-that-may-be-missing)
6. [A simulated drone](#6-a-simulated-drone)
7. [An autopilot with states](#7-an-autopilot-with-states)
8. [Tests](#8-tests)
9. [In time, every time](#9-in-time-every-time)
10. [Where to go from here](#10-where-to-go-from-here)

## 1. Install it

You need two things:

* **Rust**, to build the compiler: see [rustup.rs](https://rustup.rs).
* **A C compiler**, because Tachyon turns your program into C. On Ubuntu this is
  `sudo apt install gcc`, on a Mac `xcode-select --install`. On Windows, use Ubuntu
  inside [WSL](https://learn.microsoft.com/windows/wsl/install).

Then install the compiler, which is called `tyc`:

```bash
cargo install --git https://github.com/KushalxYadav/tachyon
```

## 2. The first program

```bash
tyc new drone
cd drone
tyc run
```

`tyc new` has made a folder with two files: `tachyon.toml` with the name of the program,
and `main.ty` with the program. Replace what is in `main.ty` by this:

<!-- main.ty -->
```tachyon
fn main() {
    println("Hello, drone!");
}
```

and run it again with `tyc run`:

<!-- tyc run -->
```text
Hello, drone!
```

Every program begins with the function `main`. `println` writes a line.

Two commands are all you need for now. `tyc run` runs the program, and `tyc check` only
looks for mistakes, which is faster.

## 3. Numbers with units

How much does a drone of 1.2 kg weigh, in newtons? In Tachyon, a number can have a unit:

<!-- main.ty -->
```tachyon
fn main() {
    let mass: f32[kg] = 1.2[kg];
    let gravity: f32[m/s^2] = 9.81[m/s^2];
    let weight: f32[N] = mass * gravity;
    println("the drone weighs {}", weight);
}
```

<!-- tyc run -->
```text
the drone weighs 11.772 N
```

`let` gives a value a name. After the `:` is its type: `f32` is a number with a decimal
point, and `[kg]` is its unit. The compiler knows that kilograms times meters per second
squared are newtons. In `println`, each `{}` is replaced by a value.

Now make a mistake: divide instead of multiplying.

<!-- change: mass * gravity => mass / gravity -->
<!-- tyc check -->
```text
error[E2003]: unit mismatch: expected `f32[N]`, found `f32[kg*s^2/m]`
 --> main.ty:4:26
  |
4 |     let weight: f32[N] = mass / gravity;
  |                          ^^^^^^^^^^^^^^ binding has unit `kg*s^2/m`
  |
  = note: dimensions differ: `kg*s^2/m` is M·L^-1·T^2 but `N` is M·L·T^-2

error: could not compile `main.ty` due to 1 previous error
```

The program does not run at all. In most languages it would run, and the drone would get a
wrong number. Units cost nothing: they are checked and then removed, so the finished
program is as fast as without them.

Meters and centimeters do not mix by accident either. You have to say that you want to
convert, with `.to`:

<!-- main.ty -->
```tachyon
fn main() {
    let width: f32[cm] = 45.0[cm];
    let height: f32[m] = 0.3[m];
    println("half way around it: {}", width.to[m]() + height);
}
```

<!-- tyc run -->
```text
half way around it: 0.75 m
```

Leave out the `.to[m]()`, and see what the compiler says:

<!-- change: width.to[m]() + height => width + height -->
<!-- tyc check -->
```text
error[E2002]: unit mismatch in `+`: `f32[cm]` vs `f32[m]`
 --> main.ty:4:39
  |
4 |     println("half way around it: {}", width + height);
  |                                       ^^^^^^^^^^^^^^
  |                                       ----- this has unit `cm`
  |                                               ------ this has unit `m`
  |
  = help: convert explicitly with `.to[cm]()`

error: could not compile `main.ty` due to 1 previous error
```

## 4. Functions and loops

If the motors stop, how long does the drone fall?

<!-- main.ty -->
```tachyon
const GRAVITY: f32[m/s^2] = 9.81[m/s^2];
const DT: f32[s] = 0.01[s];

/// How long something falls from a height, without air.
fn fall_time(from: f32[m]) -> f32[s] {
    let mut height = from;
    let mut speed: f32[m/s] = 0.0[m/s];
    let mut time: f32[s] = 0.0[s];
    while height > 0.0[m] {
        speed += GRAVITY * DT;
        height -= speed * DT;
        time += DT;
    }
    return time;
}

fn main() {
    for floor in 1..4 {
        let height = floor as f32 * 3.0[m];
        println("from floor {}: {}", floor, fall_time(height));
    }
}
```

<!-- tyc run -->
```text
from floor 1: 0.78 s
from floor 2: 1.11 s
from floor 3: 1.35 s
```

There is a lot in this program:

* `const` is a value that never changes, for the whole program.
* `fn fall_time(from: f32[m]) -> f32[s]` is a function that takes a height and returns a
  time. If you pass it a speed by mistake, you get an error.
* `let` alone cannot be changed later. If a value has to change, write `let mut`.
* `while` repeats as long as something is true. `for floor in 1..4` counts 1, 2, 3: the
  end is not included.
* `floor` is a whole number, of the type `i32`. `as f32` turns it into a number with a
  decimal point. Tachyon never does that by itself.
* `//` begins a comment, and `///` one that explains what comes next.

This is also how a simulation works: in tiny steps of time, the speed changes the height, and
gravity changes the speed. We will need that again soon.

## 5. Lists, and results that may be missing

A sensor for the height is read five times. Sometimes it fails and shows something
negative. We want the mean of the good readings:

<!-- main.ty -->
```tachyon
/// The mean of the readings that make sense.
fn mean(readings: Array<f32[m], 5>) -> Option<f32[m]> {
    let mut sum: f32[m] = 0.0[m];
    let mut count = 0;
    for i in 0..5 {
        if readings[i] > 0.0[m] {
            sum += readings[i];
            count += 1;
        }
    }
    if count == 0 { return None; }
    return Some(sum / count as f32);
}

fn show(readings: Array<f32[m], 5>) {
    match mean(readings) {
        Some(height) => println("height {}", height),
        None => println("no height"),
    }
}

fn main() {
    show([2.0[m], 2.5[m], -1.0[m], 1.5[m], 2.0[m]]);
    show([-1.0[m]; 5]);
}
```

<!-- tyc run -->
```text
height 2 m
no height
```

`Array<f32[m], 5>` is a list of exactly five heights, numbered from 0 to 4. What if we
count wrong, and read a sixth one that does not exist?

<!-- change: 0..5 => 0..6 -->
<!-- tyc check -->
```text
error[E3005]: index may be out of bounds: its range [0, 5] exceeds 0..5
 --> main.ty:6:21
  |
6 |         if readings[i] > 0.0[m] {
  |                     ^
  |
  = help: check it first: `if i < 5 { .. }`
  = help: or use `.get(i)` (returns Option<T>) or `.set(i, v)` (returns bool)

error[E3005]: index may be out of bounds: its range [0, 5] exceeds 0..5
 --> main.ty:7:29
  |
7 |             sum += readings[i];
  |                             ^
  |
  = help: check it first: `if i < 5 { .. }`
  = help: or use `.get(i)` (returns Option<T>) or `.set(i, v)` (returns bool)

error: could not compile `main.ty` due to 2 previous errors
```

In C, this program would run and use whatever happens to be in memory. Here the compiler
has to be able to prove that every number is in range.

And what is the mean if every reading is bad? There is none. `Option<f32[m]>` says so: the
result is either `Some` height or `None`. Whoever calls `mean` must handle both with
`match`, and cannot forget it. There is no `null` in Tachyon, and no program that stops in
the middle of a flight because of one.

## 6. A simulated drone

Now we put things together. A `struct` joins values that belong to each other, and `impl`
adds functions to it:

<!-- main.ty -->
```tachyon
const MASS: f32[kg] = 1.2[kg];
const GRAVITY: f32[m/s^2] = 9.81[m/s^2];
const DT: f32[s] = 0.01[s];

/// A simulated drone that only moves up and down.
struct Drone { height: f32[m], speed: f32[m/s] }

impl Drone {
    fn new() -> Drone { return Drone { height: 0.0[m], speed: 0.0[m/s] }; }

    /// What happens in one hundredth of a second.
    fn step(mut self, thrust: f32[N]) {
        self.speed += (thrust / MASS - GRAVITY) * DT;
        self.height += self.speed * DT;
        if self.height < 0.0[m] {
            self.height = 0.0[m]; // the ground
            self.speed = 0.0[m/s];
        }
    }
}

fn main() {
    let mut drone = Drone::new();
    for i in 1..501 {
        drone.step(12.0[N]);
        if i % 100 == 0 { println("{} s: {}", i / 100, drone.height); }
    }
}
```

<!-- tyc run -->
```text
1 s: 0.0959498 m
2 s: 0.381899 m
3 s: 0.857848 m
4 s: 1.5238 m
5 s: 2.37975 m
```

`Drone::new()` makes a drone, and `drone.step(..)` moves it by a hundredth of a second.
`mut self` means that `step` changes the drone.

The drone weighs 11.772 N, as we know, and the motors push with 12 N. That little bit more is
enough: it climbs faster and faster, and never stops. **Try it:** what happens with 11 N? And
with 11.772 N?

A real drone needs somebody who looks at the height all the time and corrects the
thrust. That is the autopilot.

## 7. An autopilot with states

A drone is always in one of several states: it stands on the ground, climbs, holds its
height, or lands. And not every change makes sense: from the ground it cannot suddenly be
landing. In Tachyon you write that down as an `fsm`, a state machine, and the
compiler makes sure that the program keeps to it.

Here is the whole program. Read `Mode` first, then `step` in the autopilot:

<!-- main.ty -->
```tachyon
const MASS: f32[kg] = 1.2[kg];
const GRAVITY: f32[m/s^2] = 9.81[m/s^2];
const DT: f32[s] = 0.01[s];

/// A simulated drone that only moves up and down.
struct Drone { height: f32[m], speed: f32[m/s] }

impl Drone {
    fn new() -> Drone { return Drone { height: 0.0[m], speed: 0.0[m/s] }; }

    /// What happens in one hundredth of a second.
    fn step(mut self, thrust: f32[N]) {
        self.speed += (thrust / MASS - GRAVITY) * DT;
        self.height += self.speed * DT;
        if self.height < 0.0[m] {
            self.height = 0.0[m]; // the ground
            self.speed = 0.0[m/s];
        }
    }
}

fsm Mode initial(Ground) {
    state Ground -> Climbing;
    state Climbing -> Holding | Landing;
    state Holding -> Landing;
    state Landing -> Ground;
}

struct Autopilot { mode: Mode, target: f32[m], learned: f32[N] }

impl Autopilot {
    fn new() -> Autopilot { return Autopilot { mode: Mode::new(), target: 0.0[m], learned: 0.0[N] }; }

    fn start(mut self) {
        if self.mode == Mode::Ground { self.mode -> Climbing; }
    }

    fn land(mut self) {
        match self.mode {
            Climbing => self.mode -> Landing,
            Holding => self.mode -> Landing,
            _ => {}
        }
    }

    /// The thrust for the next step.
    fn step(mut self, height: f32[m], speed: f32[m/s]) -> f32[N] {
        match self.mode {
            Ground => {
                self.target = 0.0[m];
                self.learned = 0.0[N];
                return 0.0[N];
            }
            Climbing => {
                self.target += 1.0[m/s] * DT;
                if self.target >= 5.0[m] { self.mode -> Holding; }
            }
            Holding => {}
            Landing => {
                self.target -= 0.5[m/s] * DT;
                if height == 0.0[m] { self.mode -> Ground; }
            }
        }
        let error = self.target - height;
        self.learned = clamp(self.learned + 6.0[N/(m*s)] * error * DT, 0.0[N], 20.0[N]);
        return clamp(8.0[N/m] * error - 5.0[N*s/m] * speed + self.learned, 0.0[N], 20.0[N]);
    }
}

fn main() {
    let mut drone = Drone::new();
    let mut autopilot = Autopilot::new();
    autopilot.start();
    for i in 1..2501 {
        if i == 1200 { autopilot.land(); }
        let thrust = autopilot.step(drone.height, drone.speed);
        drone.step(thrust);
        if i % 200 == 0 { println("{} s: {}, thrust {}", i / 100, drone.height, thrust); }
    }
}
```

<!-- tyc run -->
```text
2 s: 0.724249 m, thrust 13.2489 N
4 s: 4.00972 m, thrust 11.2613 N
6 s: 5.53259 m, thrust 10.7744 N
8 s: 5.01356 m, thrust 12.0104 N
10 s: 4.99052 m, thrust 11.7593 N
12 s: 5.00135 m, thrust 11.7299 N
14 s: 4.10769 m, thrust 11.8553 N
16 s: 2.97762 m, thrust 11.8004 N
18 s: 1.99008 m, thrust 11.7665 N
20 s: 0.990135 m, thrust 11.7724 N
22 s: 0 m, thrust 0 N
24 s: 0 m, thrust 0 N
```

It flies! It climbs to 5 meters, a little too far at first, stays there until second 12, and
comes down gently.

**How it finds the thrust.** The last lines of `step` are a *PID controller*, which is
in nearly every drone. It adds three things:

* The further the drone is from its target, the more thrust: 8 newtons for each meter.
* The faster it already moves, the less: 5 newtons for each meter per second. This
  stops it from shooting past.
* What it has `learned`: while there is an error, this grows bit by bit. Nobody told the
  autopilot how much the drone weighs. Look at the thrust in second 12: it found out.

`clamp` keeps a value between two limits, because motors cannot push with more than 20 N, or
pull.

**How the states are checked.** `self.mode -> Holding` changes the state, and is only allowed
where the `fsm` has an arrow. Imagine you want to stop the motors at once at the end of the
climb, and write `Ground` there:

<!-- change: self.mode -> Holding; => self.mode -> Ground; -->
<!-- tyc check -->
```text
error[E4101]: illegal transition `self.mode -> Ground`: fsm `Mode` declares no transition Climbing -> Ground
  --> main.ty:56:44
   |
56 |                 if self.target >= 5.0[m] { self.mode -> Ground; }
   |                                            ^^^^^^^^^^^^^^^^^^^
  ::: main.ty:22:5
   |
22 | fsm Mode initial(Ground) {
   |     ---- fsm declared here
   |
   = note: at this point `self.mode` may be in state: Climbing
   = note: legal transitions from Climbing: Holding | Landing

error: could not compile `main.ty` due to 1 previous error
```

A drone whose motors stop at 5 meters falls. This mistake is found at your desk.

In the same way, a `match` has to handle every state. **Try it:** delete the line
`Holding => {}`.

## 8. Tests

We looked at the numbers and saw that it flies. It is better if the computer looks, each time
that you change something. Add this at the end of `main.ty`:

<!-- append -->
```tachyon
/// Flies for some seconds.
@test
fn fly(mut drone: Drone, mut autopilot: Autopilot, seconds: i32) {
    for i in 0..seconds * 100 {
        let thrust = autopilot.step(drone.height, drone.speed);
        drone.step(thrust);
        assert(drone.height < 6.0[m]);
    }
}

@test
fn holds_five_meters() {
    let mut drone = Drone::new();
    let mut autopilot = Autopilot::new();
    autopilot.start();
    fly(mut drone, mut autopilot, 12);
    assert(abs(drone.height - 5.0[m]) < 0.05[m]);
}

@test
fn lands() {
    let mut drone = Drone::new();
    let mut autopilot = Autopilot::new();
    autopilot.start();
    fly(mut drone, mut autopilot, 12);
    autopilot.land();
    fly(mut drone, mut autopilot, 12);
    assert(drone.height == 0.0[m] && autopilot.mode == Mode::Ground);
}
```

A function with `@test` and nothing in the parentheses is a test. One with parameters, such as
`fly`, helps the tests. `assert` says what has to be true. Where a function changes what you
give it, you write `mut` there too, so that nobody is surprised.

<!-- tyc test -->
```text
ok     main::holds_five_meters
ok     main::lands
2 passed, 0 failed
```

Is the part that learns really needed? Take it out, by changing its 6.0 to 0.0:

<!-- change: 6.0[N/(m*s)] => 0.0[N/(m*s)] -->
<!-- tyc test -->
```text
FAILED main::holds_five_meters
  main.ty:98:5: assert(abs(drone.height - 5.0[m]) < 0.05[m])
      left:  1.4714801 m
      right: 0.05 m
ok     main::lands
1 passed, 1 failed
```

Yes, it is. Without it, the drone hangs too low, and the test shows by how much. Put the 6.0
back.

## 9. In time, every time

A real autopilot runs a hundred times per second or more, on a small chip. If one step takes
too long, or needs more memory than there is, the drone falls. Usually people measure this and
hope that they have seen the worst case. Tachyon proves it.

Write these three lines above `fn step` in the autopilot:

<!-- change and keep:     /// The thrust for the next step. =>     /// The thrust for the next step.\n    @realtime\n    @stack_max(256)\n    @wcet_max(200) -->
<!-- part -->
```tachyon
    /// The thrust for the next step.
    @realtime
    @stack_max(256)
    @wcet_max(200)
    fn step(mut self, height: f32[m], speed: f32[m/s]) -> f32[N] {
```

* `@realtime`: nothing in this function may take an unknown time.
* `@stack_max(256)`: it needs at most 256 bytes of memory.
* `@wcet_max(200)`: it takes at most 200 steps of the processor's clock, in the worst case.

`tyc check` proves all three. How close are we?

<!-- tyc check --target cortex-m --wcet-report -->
```text
wcet report (cost model `cortex-m`, SPEC.md §7.3)
function                   worst case     budget       time      load
Autopilot::step               105 cyc    200 cyc          -         -
ok: `main.ty` verified (types, units, memory safety, real-time, fsm)
```

On a chip with 100 MHz, this is about a millionth of a second. The time is computed with a model
of a common processor, not measured, so on a real chip leave a margin.

Now forget for a moment that this is urgent, and print something in the middle of it:

<!-- change: let error = self.target - height; => let error = self.target - height;\n        println("error {}", error); -->
<!-- tyc check -->
```text
error[E4301]: cannot bound the execution time of `Autopilot::step`
  --> main.ty:50:8
   |
50 |     fn step(mut self, height: f32[m], speed: f32[m/s]) -> f32[N] {
   |        ^^^^
  ::: main.ty:49:5
   |
49 |     @wcet_max(200)
   |     -------------- budget declared here
  ::: main.ty:68:9
   |
68 |         println("error {}", error);
   |         -------------------------- `print`/`println` has no bounded execution time
   |
   = help: bound every loop, avoid `print`, and declare `@wcet_max(N)` on called externs

error[E4004]: `print`/`println` in real-time function `Autopilot::step`
  --> main.ty:68:9
   |
68 |         println("error {}", error);
   |         ^^^^^^^^^^^^^^^^^^^^^^^^^^
   |
   = note: formatted I/O may block and allocate inside libc
   = help: use `trace("tag", value)`, which writes to a lock-free fixed-size ring

error: could not compile `main.ty` due to 2 previous errors
```

Printing can take any time at all, so it has no place here. The last `help` tells what to use
instead.

## 10. Where to go from here

You have written an autopilot that keeps to its states, never mixes up units, never reads
outside of a list, and always finishes in time. All of that was proven before it ran.

* **An editor that helps.** The [extension for VS Code](../editors/vscode) shows mistakes
  while you type.
* **Firmware for a real chip.** `tyc new blink --board nucleo-f411re` makes a program for an
  STM32 board. `tyc run` starts it in an emulator, so you do not need the board yet.
  See [Boards](../README.md#boards).
* **Bigger programs.** [Modules and packages](../README.md#modules) divide a program into
  files, and share code between programs.
* **Everything else.** The [README](../README.md) shows the whole language in short, the
  [specification](../SPEC.md) all of its rules, and [ERRORS.md](ERRORS.md) explains each error,
  as `tyc explain E2002` does. In [examples](../examples) there are more programs.

**Ideas for your drone:** let it climb to 5 meters, wait, and climb on to 10. Give it a
battery that gets empty, and a state `Failsafe` for that. Let wind push it down for a second,
and write a test that says how far it may sink.

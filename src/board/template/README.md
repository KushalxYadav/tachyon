# @PACKAGE@

A [Tachyon](https://github.com/KushalxYadav/tachyon) program for @BOARD@ (@CHIP@, @MHZ@ MHz).

| | |
|---|---|
| `tyc test` | run the tests, on your computer |
| `tyc run` | run the program in an emulator, without a board; end it with Ctrl+C |
| `tyc check --stack-report --wcet-report` | see the proven stack, times and deadlines |
| `tyc build` | make `build/@PACKAGE@.elf` and `.bin` |
| `tyc flash` | build it and write it to the board |

You need `arm-none-eabi-gcc` with newlib. For `tyc run` also `qemu-system-arm`, and for
`tyc flash` one of `st-flash`, `openocd` or `dfu-util`. On Ubuntu:

```bash
sudo apt install gcc-arm-none-eabi libnewlib-arm-none-eabi qemu-system-arm stlink-tools
```

`println` writes to the serial port: 115200 baud on @TX@.

A radio receiver or a GPS goes to @RX@, at 3.3 V: call `board::start_receiver(baud)`, then
`board::receive` in one task.

Sensors with I2C go to PB8 (SCL) and PB9 (SDA), at 3.3 V: call `board::start_i2c()`, then
`board::i2c_read` and `board::i2c_write` in one task.

**First time with motors: take the propellers off.** The compiler proves timing, memory
and units. It cannot know whether your gains and wires are right.

* `main.ty`: the program.
* `board.ty`, `board/hal.c`: pins, pulses for motors, analog inputs. Extend them for
  your sensors.
* `tachyon.toml`: `[board]` can also have `crystal = 12`, if yours has another one (in
  MHz), and `interrupts = { EXTI0 = "name" }` for `@isr` functions.

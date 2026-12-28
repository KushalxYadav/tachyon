//! Firmware for boards: which ones there are, and what `tachyon.toml` says about
//! the one of a program.
//!
//! All are STM32F4, whose timers, serial ports and pins are at the same places.

use crate::package::toml::{Item, Table, Value};

pub mod firmware;

pub struct Board {
    pub name: &'static str,
    pub chip: &'static str,
    /// Where it comes from, to show.
    pub about: &'static str,
    /// Processor clock.
    pub mhz: u32,
    /// Crystal or clock input.
    pub crystal: u32,
    /// The clock comes from another chip instead of a crystal.
    pub bypass: bool,
    pub flash_kb: u32,
    pub ram_kb: u32,
    /// Port, pin and whether low means on: the LED and the button.
    pub led: (char, u32, bool),
    pub button: (char, u32, bool),
    /// USART 1 or 2, whose TX is PA9 or PA2.
    pub serial: u32,
}

pub const BOARDS: &[Board] = &[
    Board {
        name: "nucleo-f401re",
        chip: "STM32F401RE",
        about: "ST Nucleo-64",
        mhz: 84,
        crystal: 8,
        bypass: true,
        flash_kb: 512,
        ram_kb: 96,
        led: ('A', 5, false),
        button: ('C', 13, true),
        serial: 2,
    },
    Board {
        name: "nucleo-f411re",
        chip: "STM32F411RE",
        about: "ST Nucleo-64",
        mhz: 100,
        crystal: 8,
        bypass: true,
        flash_kb: 512,
        ram_kb: 128,
        led: ('A', 5, false),
        button: ('C', 13, true),
        serial: 2,
    },
    Board {
        name: "nucleo-f446re",
        chip: "STM32F446RE",
        about: "ST Nucleo-64",
        mhz: 168,
        crystal: 8,
        bypass: true,
        flash_kb: 512,
        ram_kb: 128,
        led: ('A', 5, false),
        button: ('C', 13, true),
        serial: 2,
    },
    Board {
        name: "blackpill-f411",
        chip: "STM32F411CE",
        about: "WeAct Black Pill",
        mhz: 100,
        crystal: 25,
        bypass: false,
        flash_kb: 512,
        ram_kb: 128,
        led: ('C', 13, true),
        button: ('A', 0, true),
        serial: 1,
    },
    Board {
        name: "discovery-f407",
        chip: "STM32F407VG",
        about: "ST Discovery",
        mhz: 168,
        crystal: 8,
        bypass: false,
        flash_kb: 1024,
        ram_kb: 128,
        led: ('D', 12, false),
        button: ('A', 0, false),
        serial: 2,
    },
    Board {
        name: "olimex-h405",
        chip: "STM32F405RG",
        about: "Olimex STM32-H405, and F405 flight controllers",
        mhz: 168,
        crystal: 8,
        bypass: false,
        flash_kb: 1024,
        ram_kb: 128,
        led: ('C', 12, true),
        button: ('A', 0, false),
        serial: 1,
    },
];

/// The interrupts that can be connected, with their numbers. `EXTI` ones are
/// acknowledged by the generated code: these are their lines.
pub const INTERRUPTS: &[(&str, u32, u32)] = &[
    ("RTC_WKUP", 3, 0),
    ("EXTI0", 6, 1 << 0),
    ("EXTI1", 7, 1 << 1),
    ("EXTI2", 8, 1 << 2),
    ("EXTI3", 9, 1 << 3),
    ("EXTI4", 10, 1 << 4),
    ("DMA1_Stream0", 11, 0),
    ("DMA1_Stream1", 12, 0),
    ("DMA1_Stream2", 13, 0),
    ("DMA1_Stream3", 14, 0),
    ("DMA1_Stream4", 15, 0),
    ("DMA1_Stream5", 16, 0),
    ("DMA1_Stream6", 17, 0),
    ("ADC", 18, 0),
    ("EXTI9_5", 23, 0x3e0),
    ("I2C1_EV", 31, 0),
    ("I2C1_ER", 32, 0),
    ("I2C2_EV", 33, 0),
    ("I2C2_ER", 34, 0),
    ("SPI1", 35, 0),
    ("SPI2", 36, 0),
    ("USART1", 37, 0),
    ("USART2", 38, 0),
    ("EXTI15_10", 40, 0xfc00),
    ("DMA1_Stream7", 47, 0),
    ("SPI3", 51, 0),
    ("DMA2_Stream0", 56, 0),
    ("DMA2_Stream1", 57, 0),
    ("DMA2_Stream2", 58, 0),
    ("DMA2_Stream3", 59, 0),
    ("DMA2_Stream4", 60, 0),
    ("DMA2_Stream5", 68, 0),
    ("DMA2_Stream6", 69, 0),
    ("DMA2_Stream7", 70, 0),
    ("USART6", 71, 0),
];

pub fn find(name: &str) -> Option<&'static Board> {
    BOARDS.iter().find(|b| b.name == name)
}

/// All names, for messages.
pub fn names() -> String {
    BOARDS.iter().map(|b| b.name).collect::<Vec<_>>().join(", ")
}

/// `[board]` in a manifest.
#[derive(Clone, Debug, PartialEq)]
pub struct Config {
    pub name: String,
    /// Another crystal than the usual one, in MHz.
    pub crystal: Option<u32>,
    /// Interrupt, handler, and the line in the manifest.
    pub interrupts: Vec<(String, String, usize)>,
}

impl Config {
    pub fn board(&self) -> &'static Board {
        find(&self.name).expect("checked when the manifest was read")
    }

    pub(crate) fn parse(t: &Table) -> Result<Config, (usize, String)> {
        let mut c = Config { name: String::new(), crystal: None, interrupts: Vec::new() };
        for (key, item) in t {
            let line = item.line;
            match (key.as_str(), &item.value) {
                ("name", Value::Str(s)) if find(s).is_some() => c.name = s.clone(),
                ("name", Value::Str(s)) => {
                    return Err((line, format!("there is no board `{}`; known are {}", s, names())))
                }
                // the clock tree divides it to 1 MHz
                ("crystal", Value::Int(n @ 4..=26)) => c.crystal = Some(*n as u32),
                ("crystal", _) => return Err((line, "`crystal` must be whole MHz from 4 to 26".into())),
                ("interrupts", Value::Table(t)) => {
                    for (irq, Item { value, line }) in t {
                        if !INTERRUPTS.iter().any(|i| i.0 == irq) {
                            let known = INTERRUPTS.iter().map(|i| i.0).collect::<Vec<_>>().join(", ");
                            return Err((*line, format!("unknown interrupt `{}`; known are {}", irq, known)));
                        }
                        let Value::Str(f) = value else {
                            return Err((*line, format!("`{}` must be the name of an `@isr` function in quotes", irq)));
                        };
                        c.interrupts.push((irq.clone(), f.clone(), *line));
                    }
                }
                _ => {
                    let known = "`name`, `crystal` and `interrupts`";
                    return Err((line, format!("`{}` is wrong in `[board]`; known are {}", key, known)));
                }
            }
        }
        match c.name.is_empty() {
            true => Err((0, format!("`[board]` has no `name`; known are {}", names()))),
            false => Ok(c),
        }
    }
}

const MAIN: &str = include_str!("template/main.ty");
const HAL: &str = include_str!("template/board.ty");
const HAL_C: &str = include_str!("template/hal.c");
const README: &str = include_str!("template/README.md");

/// The files of a new project, by name.
pub fn template(b: &Board, package: &str) -> Vec<(&'static str, String)> {
    let pin = |p: (char, u32, bool)| ((p.0 as u32 - 'A' as u32).to_string(), p.1.to_string(), p.2.to_string());
    let (led, button) = (pin(b.led), pin(b.button));
    let fill = |t: &str| {
        t.replace("@PACKAGE@", package)
            .replace("@BOARD@", b.name)
            .replace("@CHIP@", b.chip)
            .replace("@MHZ@", &b.mhz.to_string())
            .replace("@LED_PORT_NUMBER@", &led.0)
            .replace("@LED_PIN@", &led.1)
            .replace("@LED_LOW@", &led.2)
            .replace("@BUTTON_PORT_NUMBER@", &button.0)
            .replace("@BUTTON_PIN@", &button.1)
            .replace("@BUTTON_LOW@", &button.2)
            // 160 half bits up and down, and what a device may hold the clock
            .replace("@I2C_COST@", &(160 * (b.mhz * 26 / 10 + 90) + 40_000).to_string())
            .replace("@SERIAL@", &b.serial.to_string())
            .replace("@RX@", if b.serial == 1 { "PA3" } else { "PA10" })
            .replace("@TX@", if b.serial == 1 { "PA9" } else { "PA2" })
    };
    let manifest = format!(
        "[package]\nname = \"{}\"\nversion = \"0.1.0\"\nc = [\"board/hal.c\"]\n\n[board]\nname = \"{}\"\n\n[dependencies]\n",
        package, b.name
    );
    vec![
        ("tachyon.toml", manifest),
        ("main.ty", fill(MAIN)),
        ("board.ty", fill(HAL)),
        ("board/hal.c", fill(HAL_C)),
        ("README.md", fill(README)),
        (".gitignore", "build/\n".into()),
    ]
}

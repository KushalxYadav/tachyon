// The hardware behind board.ty, for STM32F4. This file is yours: add what your
// board needs, and declare it in board.ty.
#include <stdbool.h>
#include <stdint.h>

void board_init(void);
void board_fault(void);
void board_serial_put(char c);
void board_pin_mode(int32_t port, int32_t pin, int32_t mode);
void board_pin_write(int32_t port, int32_t pin, bool high);
bool board_pin_read(int32_t port, int32_t pin);
void board_pwm_start(float rate);
void board_pwm_write(int32_t channel, float high);
float board_adc_read(int32_t channel);
void board_i2c_open(void);
bool board_i2c_read(int32_t device, int32_t from, int32_t count);
int32_t board_i2c_byte(int32_t i);
bool board_i2c_write(int32_t device, int32_t to, int32_t value);
void board_receiver_open(float baud);
int32_t board_receiver_next(void);
void board_sleep(void);

#ifndef TY_HOST

#define REG(address) (*(volatile uint32_t *)(address))
#define GPIO(port) (0x40020000u + 0x400u * ((uint32_t)(port) & 7u))
#define RCC 0x40023800u
#define TIM3 0x40000400u
#define ADC1 0x40012000u
#define SERIAL (@SERIAL@ == 1 ? 0x40011000u : 0x40004400u)

// from the generated code
extern const uint32_t board_cpu_hz, board_bus1_hz, board_bus2_hz, board_timer_hz;
extern bool board_emulated;

static uint32_t pwm_period;
// The emulator has no pins: there, they read as 1 if they are pulled up.
static uint32_t emulated[8];

static void alternate(int32_t port, uint32_t pin, uint32_t function) {
    board_pin_mode(port, (int32_t)pin, 2);
    volatile uint32_t *af = &REG(GPIO(port) + 0x20u + pin / 8u * 4u);
    *af = (*af & ~(15u << pin % 8u * 4u)) | function << pin % 8u * 4u;
    REG(GPIO(port)) = (REG(GPIO(port)) & ~(3u << pin * 2u)) | 2u << pin * 2u;
}

// Runs before `main`: the serial port, 115200 baud on @TX@.
void board_init(void) {
    if (@SERIAL@ == 1) {
        REG(RCC + 0x44u) |= 1u << 4;
        alternate(0, 9u, 7u);
    } else {
        REG(RCC + 0x40u) |= 1u << 17;
        alternate(0, 2u, 7u);
    }
    REG(SERIAL + 0x08u) = ((@SERIAL@ == 1 ? board_bus2_hz : board_bus1_hz) + 57600u) / 115200u;
    REG(SERIAL + 0x0cu) = 0x2008u;
}

// Runs when C code or the hardware has failed, with interrupts off. Afterwards
// everything stops. Put here what makes your machine safe.
void board_fault(void) {
    for (uint32_t i = 0; i < 4u; i++) REG(TIM3 + 0x34u + 4u * i) = 0u; // no more pulses for motors
}

void board_serial_put(char c) {
    if (c == '\n') board_serial_put('\r');
    while (!(REG(SERIAL) & 0x80u)) {}
    REG(SERIAL + 0x04u) = (uint8_t)c;
}

// 0 = input, 1 = input with pull-up, 2 = output, 3 = analog
void board_pin_mode(int32_t port, int32_t pin, int32_t mode) {
    uint32_t p = GPIO(port), shift = ((uint32_t)pin & 15u) * 2u;
    REG(RCC + 0x30u) |= 1u << ((uint32_t)port & 7u);
    (void)REG(RCC + 0x30u);
    REG(p + 0x0cu) = (REG(p + 0x0cu) & ~(3u << shift)) | (mode == 1 ? 1u : 0u) << shift;
    if (mode == 1) emulated[(uint32_t)port & 7u] |= 1u << ((uint32_t)pin & 15u);
    REG(p) = (REG(p) & ~(3u << shift)) | (mode == 2 ? 1u : mode == 3 ? 3u : 0u) << shift;
}

void board_pin_write(int32_t port, int32_t pin, bool high) {
    REG(GPIO(port) + 0x18u) = 1u << (((uint32_t)pin & 15u) + (high ? 0u : 16u));
}

bool board_pin_read(int32_t port, int32_t pin) {
    uint32_t pins = board_emulated ? emulated[(uint32_t)port & 7u] : REG(GPIO(port) + 0x10u);
    return pins >> ((uint32_t)pin & 15u) & 1u;
}

// TIM3 counts microseconds; its four outputs are PA6, PA7, PB0 and PB1.
void board_pwm_start(float rate) {
    float period = 1e6f / rate;
    pwm_period = period >= 100.0f && period <= 65535.0f ? (uint32_t)period : 20000u;
    if (board_emulated) return; // there, TIM3 measures the time
    REG(RCC + 0x40u) |= 1u << 1;
    (void)REG(RCC + 0x40u);
    REG(TIM3 + 0x28u) = board_timer_hz / 1000000u - 1u;
    REG(TIM3 + 0x2cu) = pwm_period - 1u;
    for (uint32_t i = 0; i < 4u; i++) REG(TIM3 + 0x34u + 4u * i) = 0u;
    REG(TIM3 + 0x18u) = 0x6868u; // PWM mode 1; new widths count from the next pulse
    REG(TIM3 + 0x1cu) = 0x6868u;
    REG(TIM3 + 0x20u) = 0x1111u;
    REG(TIM3 + 0x14u) = 1u;
    REG(TIM3) = 0x81u;
    alternate(0, 6u, 2u);
    alternate(0, 7u, 2u);
    alternate(1, 0u, 2u);
    alternate(1, 1u, 2u);
}

void board_pwm_write(int32_t channel, float high) {
    uint32_t width = high > 0.0f ? (high < 65535.0f ? (uint32_t)high : 65535u) : 0u; // NaN is 0
    REG(TIM3 + 0x34u + 4u * ((uint32_t)channel & 3u)) = width < pwm_period ? width : pwm_period;
}

// One conversion takes about 5 microseconds. NaN if there is no answer.
float board_adc_read(int32_t channel) {
    if (board_emulated) return 1.65f;
    if (!(REG(RCC + 0x44u) >> 8 & 1u)) {
        REG(RCC + 0x44u) |= 1u << 8;
        (void)REG(RCC + 0x44u);
        REG(ADC1 + 0x304u) = 1u << 16;
        REG(ADC1 + 0x0cu) = 0x04924924u; // 84 cycles for each channel
        REG(ADC1 + 0x10u) = 0x24924924u;
        REG(ADC1 + 0x08u) = 1u;
    }
    REG(ADC1 + 0x34u) = (uint32_t)channel & 15u;
    REG(ADC1 + 0x08u) = 1u | 1u << 30;
    for (uint32_t i = 0; i < 300u; i++) {
        if (REG(ADC1) & 2u) return (float)(REG(ADC1 + 0x4cu) & 0xfffu) * (3.3f / 4095.0f);
    }
    return 0.0f / 0.0f;
}

// ---- I2C for sensors, up to 380 kHz: SCL is PB8 and SDA is PB9. The pins are
// moved by hand, which works the same on every chip. A line is only ever pulled
// low, or let go; a resistor pulls it up.
#define I2C_PORT 1
#define SCL 8
#define SDA 9
static uint8_t i2c_bytes[14];
static uint32_t i2c_half;    // clock cycles in half a bit
static uint32_t i2c_patience; // a device may hold the clock, but not for ever

static void i2c_wait(void) {
    uint32_t begin = REG(0xe0001004u);
    for (uint32_t i = 0; i < i2c_half && REG(0xe0001004u) - begin < i2c_half; i++) {}
}
static bool i2c_let_clock_go(void) {
    board_pin_write(I2C_PORT, SCL, true);
    while (!board_pin_read(I2C_PORT, SCL)) {
        if (i2c_patience == 0u) return false;
        i2c_patience--;
    }
    return true;
}
// One bit out, and what is on the line then: a device answers by pulling it low.
static bool i2c_bit(bool out, bool *in) {
    board_pin_write(I2C_PORT, SDA, out);
    i2c_wait();
    if (!i2c_let_clock_go()) return false;
    i2c_wait();
    *in = board_pin_read(I2C_PORT, SDA);
    board_pin_write(I2C_PORT, SCL, false);
    return true;
}
static bool i2c_start(void) {
    board_pin_write(I2C_PORT, SDA, true);
    i2c_wait();
    if (!i2c_let_clock_go()) return false;
    i2c_wait();
    if (!board_pin_read(I2C_PORT, SDA)) return false;
    board_pin_write(I2C_PORT, SDA, false);
    i2c_wait();
    board_pin_write(I2C_PORT, SCL, false);
    return true;
}
static void i2c_stop(void) {
    board_pin_write(I2C_PORT, SCL, false);
    board_pin_write(I2C_PORT, SDA, false);
    i2c_wait();
    (void)i2c_let_clock_go();
    i2c_wait();
    board_pin_write(I2C_PORT, SDA, true);
    i2c_wait();
}
static bool i2c_send(uint32_t byte) {
    bool in = true;
    for (int32_t i = 7; i >= 0; i--) {
        if (!i2c_bit(byte >> i & 1u, &in)) return false;
    }
    return i2c_bit(true, &in) && !in;
}
static bool i2c_begin(void) {
    i2c_patience = 3000u;
    // a device that was interrupted may still wait to send the rest of a byte
    for (uint32_t i = 0; i < 9u && !board_pin_read(I2C_PORT, SDA); i++) {
        bool in;
        if (!i2c_bit(true, &in)) return false;
        if (in) i2c_stop();
    }
    return i2c_start();
}

void board_i2c_open(void) {
    REG(0xe000edfcu) |= 1u << 24; // the counter of clock cycles
    REG(0xe0001000u) |= 1u;
    i2c_half = board_cpu_hz / 1000000u * 13u / 10u;
    board_pin_write(I2C_PORT, SCL, true);
    board_pin_write(I2C_PORT, SDA, true);
    REG(RCC + 0x30u) |= 1u << I2C_PORT;
    (void)REG(RCC + 0x30u);
    REG(GPIO(I2C_PORT) + 0x04u) |= 1u << SCL | 1u << SDA; // only pull low
    board_pin_mode(I2C_PORT, SCL, 1);                     // with pull-up
    board_pin_mode(I2C_PORT, SDA, 1);
    board_pin_write(I2C_PORT, SCL, true);
    board_pin_write(I2C_PORT, SDA, true);
    REG(GPIO(I2C_PORT)) |= 1u << SCL * 2 | 1u << SDA * 2;
}

// Up to 14 bytes of a device, from a register on.
bool board_i2c_read(int32_t device, int32_t from, int32_t count) {
    if (board_emulated || i2c_half == 0u || count < 1 || count > 14) return false;
    uint32_t address = ((uint32_t)device & 127u) << 1;
    bool ok = i2c_begin() && i2c_send(address) && i2c_send((uint32_t)from & 255u) && i2c_start() && i2c_send(address | 1u);
    for (int32_t n = 0; ok && n < count; n++) {
        uint32_t byte = 0u;
        bool in = false;
        for (int32_t i = 0; ok && i < 8; i++) {
            ok = i2c_bit(true, &in);
            byte = byte << 1 | in;
        }
        i2c_bytes[n] = (uint8_t)byte;
        ok = ok && i2c_bit(n + 1 == count, &in); // the last one is not acknowledged
    }
    i2c_stop();
    return ok;
}

int32_t board_i2c_byte(int32_t i) { return i >= 0 && i < 14 ? i2c_bytes[i] : 0; }

bool board_i2c_write(int32_t device, int32_t to, int32_t value) {
    if (board_emulated || i2c_half == 0u) return false;
    bool ok = i2c_begin() && i2c_send(((uint32_t)device & 127u) << 1) && i2c_send((uint32_t)to & 255u) &&
              i2c_send((uint32_t)value & 255u);
    i2c_stop();
    return ok;
}

// ---- a serial input for a radio receiver or a GPS, on @RX@. DMA writes what comes
// into a ring, so that no byte needs an interrupt.
#define RECEIVER (@SERIAL@ == 1 ? 0x40004400u : 0x40011000u) // the USART that `println` does not use
#define DMA (@SERIAL@ == 1 ? 0x40026088u : 0x40026440u)      // DMA1 stream 5, or DMA2 stream 2
static volatile uint8_t received[256];
static uint32_t received_at;

void board_receiver_open(float baud) {
    if (board_emulated || !(baud >= 1200.0f && baud <= 2000000.0f)) return;
    REG(RCC + 0x30u) |= @SERIAL@ == 1 ? 1u << 21 : 1u << 22;
    if (@SERIAL@ == 1) REG(RCC + 0x40u) |= 1u << 17;
    else REG(RCC + 0x44u) |= 1u << 4;
    (void)REG(RCC + 0x44u);
    alternate(0, @SERIAL@ == 1 ? 3u : 10u, 7u);
    REG(DMA) = 0u;
    for (uint32_t i = 0; i < 100000u && REG(DMA) & 1u; i++) {}
    REG(DMA + 0x08u) = RECEIVER + 0x04u;
    REG(DMA + 0x0cu) = (uint32_t)(uintptr_t)received;
    REG(DMA + 0x04u) = sizeof received;
    REG(DMA) = 4u << 25 | 1u << 10 | 1u << 8; // channel 4, one byte after the other, for ever
    REG(DMA) |= 1u;
    received_at = 0u;
    REG(RECEIVER + 0x08u) = (uint32_t)((float)(@SERIAL@ == 1 ? board_bus1_hz : board_bus2_hz) / baud + 0.5f);
    REG(RECEIVER + 0x14u) = 1u << 6;
    REG(RECEIVER + 0x0cu) = 0x2004u;
}

// The next byte, or -1. Take them before the ring is full, or old and new ones mix.
int32_t board_receiver_next(void) {
    if (board_emulated || !(REG(DMA) & 1u)) return -1;
    if (received_at == ((sizeof received - REG(DMA + 0x04u)) & (sizeof received - 1u))) return -1;
    uint8_t byte = received[received_at];
    received_at = (received_at + 1u) & (sizeof received - 1u);
    return byte;
}

void board_sleep(void) { __asm volatile("wfi"); }

#else // `tyc test` runs on your computer: pins remember what is written

static bool pins[8][16];

void board_pin_mode(int32_t port, int32_t pin, int32_t mode) { pins[port & 7][pin & 15] = mode == 1; }
void board_pin_write(int32_t port, int32_t pin, bool high) { pins[port & 7][pin & 15] = high; }
bool board_pin_read(int32_t port, int32_t pin) { return pins[port & 7][pin & 15]; }
void board_pwm_start(float rate) { (void)rate; }
void board_pwm_write(int32_t channel, float high) { (void)channel; (void)high; }
float board_adc_read(int32_t channel) { (void)channel; return 1.65f; }
void board_receiver_open(float baud) { (void)baud; }
int32_t board_receiver_next(void) { return -1; }
void board_i2c_open(void) {}
bool board_i2c_read(int32_t device, int32_t from, int32_t count) { (void)device; (void)from; (void)count; return false; }
int32_t board_i2c_byte(int32_t i) { (void)i; return 0; }
bool board_i2c_write(int32_t device, int32_t to, int32_t value) { (void)device; (void)to; (void)value; return false; }
void board_sleep(void) {}
void board_start_tasks(void);
void board_start_tasks(void) {}

#endif

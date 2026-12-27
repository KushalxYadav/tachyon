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
void board_sleep(void);

#ifndef TY_HOST

#define REG(address) (*(volatile uint32_t *)(address))
#define GPIO(port) (0x40020000u + 0x400u * ((uint32_t)(port) & 7u))
#define RCC 0x40023800u
#define TIM3 0x40000400u
#define ADC1 0x40012000u
#define SERIAL (@SERIAL@ == 1 ? 0x40011000u : 0x40004400u)

// from the generated code
extern const uint32_t board_bus1_hz, board_bus2_hz, board_timer_hz;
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

void board_sleep(void) { __asm volatile("wfi"); }

#else // `tyc test` runs on your computer: pins remember what is written

static bool pins[8][16];

void board_pin_mode(int32_t port, int32_t pin, int32_t mode) { pins[port & 7][pin & 15] = mode == 1; }
void board_pin_write(int32_t port, int32_t pin, bool high) { pins[port & 7][pin & 15] = high; }
bool board_pin_read(int32_t port, int32_t pin) { return pins[port & 7][pin & 15]; }
void board_pwm_start(float rate) { (void)rate; }
void board_pwm_write(int32_t channel, float high) { (void)channel; (void)high; }
float board_adc_read(int32_t channel) { (void)channel; return 1.65f; }
void board_sleep(void) {}
void board_start_tasks(void);
void board_start_tasks(void) {}

#endif


#define REG(address) (*(volatile uint32_t *)(address))
extern uint32_t board_stack_top[], board_data[], board_data_end[], board_bss[], board_bss_end[];
extern const uint32_t board_data_source[];
/* in board/hal.c */
void board_init(void);
void board_fault(void);
void board_serial_put(char c);

/* The emulator (`tyc run`) has no clock control: its registers read as 0. */
bool board_emulated;

uint32_t tyrt_irq_save(void) {
    uint32_t state;
    __asm volatile("mrs %0, primask\n\tcpsid i" : "=r"(state) : : "memory");
    return state;
}
void tyrt_irq_restore(uint32_t state) { __asm volatile("msr primask, %0" : : "r"(state) : "memory"); }

/* An error that no program written in Tachyon can cause: C code did, or the
 * hardware. Everything stops, after `board_fault` has made it safe. */
__attribute__((used, noreturn)) static void board_halt(void) {
    __asm volatile("cpsid i");
    board_fault();
    if (board_emulated) board_serial_put(0x17); /* tells `tyc run` */
    for (;;) __asm volatile("nop");
}
/* the stack may be what is broken */
__attribute__((naked)) static void board_crash(void) {
    __asm volatile("ldr r0, =board_stack_top\n\tmsr msp, r0\n\tb board_halt");
}
static void board_unexpected(void) { board_halt(); }

static bool board_wait(uint32_t address, uint32_t mask, uint32_t want) {
    for (uint32_t i = 0; i < 2000000u; i++) {
        if ((REG(address) & mask) == want) return true;
    }
    return false;
}

/* From 16 MHz to the full clock. Without its crystal, the chip uses the less
 * exact oscillator inside of it. */
static void board_clock(void) {
    board_emulated = REG(0x40023800u) == 0u;
    if (board_emulated) return;
    uint32_t source = 0x400000u, input = BOARD_CRYSTAL;
    REG(0x40023800u) |= BOARD_BYPASS << 18;
    REG(0x40023800u) |= 1u << 16;
    if (!board_wait(0x40023800u, 1u << 17, 1u << 17)) {
        source = 0u;
        input = 16u;
    }
#if BOARD_SCALE_1
    REG(0x40023840u) |= 1u << 28;
    (void)REG(0x40023840u);
    REG(0x40007000u) |= 3u << 14;
#endif
    REG(0x40023c00u) = 0x700u | BOARD_WAIT_STATES; /* caches on */
    REG(0x40023808u) = BOARD_BUS_1 << 10 | BOARD_BUS_2 << 13;
    REG(0x40023804u) = input | BOARD_PLL_N << 6 | BOARD_PLL_P << 16 | source | 8u << 24 | 2u << 28;
    REG(0x40023800u) |= 1u << 24;
    if (!board_wait(0x40023800u, 1u << 25, 1u << 25)) board_halt();
    REG(0x40023808u) |= 2u;
    if (!board_wait(0x40023808u, 0xcu, 0x8u)) board_halt();
}

static void board_main(void);

__attribute__((noreturn, used)) static void board_boot(void) {
    const uint32_t *from = board_data_source;
    for (uint32_t *to = board_data; to < board_data_end; to++) *to = *from++;
    for (uint32_t *to = board_bss; to < board_bss_end; to++) *to = 0u;
    board_clock();
    board_main();
    for (;;) {}
}
/* the floating-point unit first: compilers use its registers anywhere */
void board_reset(void);
__attribute__((naked)) void board_reset(void) {
    __asm volatile(
        "ldr r0, =0xe000ed88\n\tldr r1, [r0]\n\torr r1, r1, #0xf00000\n\tstr r1, [r0]\n\tdsb\n\tisb\n\tb board_boot");
}

__attribute__((unused)) static void board_enable(uint32_t irq, uint32_t level) {
    ((volatile uint8_t *)0xe000e400u)[irq] = (uint8_t)(level << 4);
    REG(0xe000e280u + irq / 32u * 4u) = 1u << irq % 32u;
    REG(0xe000e100u + irq / 32u * 4u) = 1u << irq % 32u;
}
__attribute__((unused)) static void board_timer(uint32_t base, uint32_t prescaler, uint32_t length) {
    REG(base + 0x28u) = prescaler;
    REG(base + 0x2cu) = length;
    REG(base + 0x14u) = 1u; /* take both now */
    REG(base + 0x10u) = 0u;
    REG(base + 0x0cu) = 1u;
}

/* What `printf` of the C library needs: `println` writes to the serial port,
 * and long numbers take memory after the shared state. */
int _write(int file, const char *text, int size);
int _write(int file, const char *text, int size) {
    (void)file;
    for (int i = 0; i < size; i++) board_serial_put(text[i]);
    return size;
}
void *_sbrk(ptrdiff_t more);
void *_sbrk(ptrdiff_t more) {
    extern char board_heap[], board_heap_end[];
    static char *next = board_heap;
    if (more > board_heap_end - next) return (void *)-1;
    char *old = next;
    next += more;
    return old;
}
int _close(int file);
int _close(int file) { (void)file; return -1; }
int _read(int file, char *to, int size);
int _read(int file, char *to, int size) { (void)file; (void)to; (void)size; return 0; }
int _lseek(int file, int to, int from);
int _lseek(int file, int to, int from) { (void)file; (void)to; (void)from; return 0; }
int _isatty(int file);
int _isatty(int file) { (void)file; return 1; }
struct stat;
int _fstat(int file, struct stat *to);
int _fstat(int file, struct stat *to) { (void)file; (void)to; return -1; }
int _getpid(void);
int _getpid(void) { return 1; }
int _kill(int process, int signal);
int _kill(int process, int signal) { (void)process; (void)signal; return -1; }
__attribute__((noreturn)) void _exit(int code);
void _exit(int code) { (void)code; board_halt(); }


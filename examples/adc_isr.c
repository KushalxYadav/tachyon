/* Host stand-in for the hardware: an ADC ramp and an interrupt line. */
#include <stdint.h>
void ty_adc_isr(void);
void ty_filter(void);
static float level = 0.0f;
float adc_read(void) { level += 0.5f; return level; }
void sim_irq(int32_t times) { for (int32_t i = 0; i < times; i++) { ty_adc_isr(); } }
void sim_task(void) { ty_filter(); }

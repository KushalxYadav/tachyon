#include <stdint.h>
static int32_t counter = 41;
int32_t host_counter(void) { return ++counter; }
float host_scale(float x) { return x * 3.0f; }

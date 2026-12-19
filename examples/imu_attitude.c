/* Simulated IMU HAL for examples/imu_attitude.ty: the airframe is held at a
 * constant 10 degree nose-up pitch; the gyro has a +0.5 deg/s bias and the
 * accelerometer saturates once every 100 samples. */
#include <math.h>
#include <stdint.h>

static uint32_t sample;

float hal_accel_x(void) {
    sample++;
    if (sample % 100u == 0u) { return 1000.0f; } /* saturation glitch */
    return 9.81f * sinf(10.0f * 3.14159265f / 180.0f);
}
float hal_accel_z(void) { return 9.81f * cosf(10.0f * 3.14159265f / 180.0f); }
float hal_gyro_y(void) { return 0.5f; }

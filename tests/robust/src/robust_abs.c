// Held-out unseen program: signed absolute value via ternary.
#include <stdint.h>

int32_t robust_abs(int32_t x) {
  return x < 0 ? -x : x;
}

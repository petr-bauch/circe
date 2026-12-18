// Held-out unseen program: clamp via nested ternary.
#include <stdint.h>

int32_t robust_clamp(int32_t x, int32_t lo, int32_t hi) {
  return x < lo ? lo : (x > hi ? hi : x);
}

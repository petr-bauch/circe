// clamp: signed clamp into [lo, hi] (Phase 2.4 corpus twin of
// robust_clamp). Total on all inputs.
#include <stdint.h>

int32_t clamp(int32_t x, int32_t lo, int32_t hi) {
  return x < lo ? lo : (x > hi ? hi : x);
}

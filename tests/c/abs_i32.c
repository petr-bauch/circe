// abs_i32: signed absolute value (Phase 2.4 corpus twin of
// robust_abs). INT_MIN is UB in C; the model overflow-checks it.
#include <stdint.h>

int32_t abs_i32(int32_t x) {
  return x < 0 ? -x : x;
}

// max: signed maximum of two i32 values (Phase 2.3 corpus twin of
// robust_max_ternary / robust_max_if, which share this body).
#include <stdint.h>

int32_t max(int32_t a, int32_t b) {
  return a < b ? b : a;
}

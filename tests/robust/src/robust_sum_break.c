// Held-out entry (Phase 2.3): bounded sum with early break on a
// zero sentinel (break at a value-dependent point, not the exact
// `skip_sum` index==k shape).
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_break(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == 0) {
      break;
    }
    s += a[i];
  }
  return s;
}

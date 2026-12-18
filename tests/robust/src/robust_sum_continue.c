// Held-out entry (Phase 2.8): bounded sum skipping zeros via
// `continue` (the `sum_break` twin with the opposite exit).
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_continue(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == 0) {
      continue;
    }
    s += a[i];
  }
  return s;
}

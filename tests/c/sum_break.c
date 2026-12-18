// sum_break: bounded prefix sum stopping at the first zero
// sentinel (Phase 2.3 corpus twin of robust_sum_break).
// Discipline: a is __restrict__ + const, n is the exact length,
// only access pattern is a[i] for 0 <= i < n.
// Spec: return = sum of the elements before the first 0 (or of
// the first n elements when no zero occurs among them).
#include <stddef.h>
#include <stdint.h>

uint32_t sum_break(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == 0) {
      break;
    }
    s += a[i];
  }
  return s;
}

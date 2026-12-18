// sum_continue: bounded prefix sum skipping zeros via
// `continue` (Phase 2.8 corpus twin of robust_sum_continue).
// Discipline: a is __restrict__ + const, n is the exact length,
// only access pattern is a[i] for 0 <= i < n.
// Spec: return = sum of the nonzero elements among the first n.
#include <stddef.h>
#include <stdint.h>

uint32_t sum_continue(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == 0) {
      continue;
    }
    s += a[i];
  }
  return s;
}

// find_first: index of the first nonzero element among the
// first n, or n when none (early `return` inside the loop;
// Phase 2.8 corpus twin of robust_find_first).
// Discipline: a is __restrict__ + const, n is the exact length,
// only access pattern is a[i] for 0 <= i < n.
// Spec: return = first index i < n with a[i] != 0, else n.
#include <stddef.h>
#include <stdint.h>

uint32_t find_first(const uint32_t *__restrict a, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != 0) {
      return (uint32_t)i;
    }
  }
  return (uint32_t)n;
}

// count_eq: bounded needle count over a length-paired array
// (Phase 2.2 held-out graduate: robust_count_eq's corpus twin).
// Discipline: a is __restrict__ + const, n is the exact length,
// needle compared by equality only; count wraps mod 2^32.
#include <stddef.h>
#include <stdint.h>

uint32_t count_eq(const uint32_t *__restrict a, size_t n, uint32_t needle) {
  uint32_t c = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == needle) {
      c += 1;
    }
  }
  return c;
}

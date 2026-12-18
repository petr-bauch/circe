// scale: bounded in-place scaling over a length-paired buffer
// (Phase 2.2 held-out graduate: robust_scale's corpus twin).
// Discipline: a is __restrict__, n is the exact length; writes
// stay within the first n words; factor wraps mod 2^32.
#include <stddef.h>
#include <stdint.h>

void scale(uint32_t *__restrict a, size_t n, uint32_t f) {
  for (size_t i = 0; i < n; i++) {
    a[i] = a[i] * f;
  }
}

// Held-out mutant of tests/c/sum_array.c: hoisted element temporary
// (`v = a[i]; s += v`). Semantics-preserving: same loads, same order.
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_spill(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i++) {
    uint32_t v = a[i];
    s += v;
  }
  return s;
}

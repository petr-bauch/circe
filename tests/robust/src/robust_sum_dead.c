// Held-out mutant of tests/c/sum_array.c: dead local written but
// never read. Semantics-preserving.
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_dead(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  uint32_t dead = 7;
  (void)dead;
  for (size_t i = 0; i < n; i++) {
    s += a[i];
  }
  dead = 9;
  (void)dead;
  return s;
}

// Held-out mutant of tests/c/sum_array.c: for -> while with the
// increment folded into the body (no cir.for step region).
// Semantics-preserving.
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_while_bodyinc(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  size_t i = 0;
  while (i < n) {
    s += a[i];
    i = i + 1;
  }
  return s;
}

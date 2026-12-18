// Held-out mutant of tests/c/sum_array.c: renamed params/locals
// (a->values, n->count, s->total, i->k). Semantics-preserving.
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_rename(const uint32_t *__restrict values, size_t count) {
  uint32_t total = 0;
  for (size_t k = 0; k < count; k++) {
    total += values[k];
  }
  return total;
}

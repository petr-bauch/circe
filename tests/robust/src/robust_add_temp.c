// Held-out mutant of tests/c/add.c: spilled temporary result.
// Semantics-preserving.
#include <stdint.h>

int32_t robust_add_temp(int32_t a, int32_t b) {
  int32_t t = a + b;
  return t;
}

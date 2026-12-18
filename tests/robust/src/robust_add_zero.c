// Held-out mutant of tests/c/add.c: constant respelling via
// identity addend (`(a + 0) + b`). Semantics-preserving on defined
// inputs (a + 0 cannot overflow when a is a valid int32_t value).
#include <stdint.h>

int32_t robust_add_zero(int32_t a, int32_t b) {
  return (a + 0) + b;
}

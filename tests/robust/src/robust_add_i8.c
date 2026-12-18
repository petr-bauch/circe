// Held-out entry (Phase 2.4): i8 promotion — operands promote to
// int for the add, result truncates back to i8.
#include <stdint.h>

int8_t robust_add_i8(int8_t a, int8_t b) {
  return (int8_t)(a + b);
}

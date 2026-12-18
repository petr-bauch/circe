// add_i8: signed-8 addition leaf (Phase 2.7 corpus twin of
// robust_add_i8): operands promote to `int32_t` for the add,
// the result truncates back to `int8_t`.
#include <stdint.h>

int8_t add_i8(int8_t a, int8_t b) {
  return (int8_t)(a + b);
}

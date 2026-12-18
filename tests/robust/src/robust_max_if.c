// Held-out unseen program: max via if/else statements (the
// ternary spelling robust_max_ternary rejects today).
#include <stdint.h>

int32_t robust_max_if(int32_t a, int32_t b) {
  int32_t m;
  if (a < b) {
    m = b;
  } else {
    m = a;
  }
  return m;
}

// Held-out entry (Phase 2.6): tail-recursive gcd via modulo.
#include <stdint.h>

int32_t robust_gcd(int32_t a, int32_t b) {
  return b == 0 ? a : robust_gcd(b, a % b);
}

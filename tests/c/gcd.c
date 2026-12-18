// gcd: tail-recursive signed gcd via `%` (Phase 2.6b corpus
// twin of robust_gcd). Spec: gcd(a, b) by truncating remainder;
// `INT_MIN % -1` on the first step reports Overflow
// (checkedRemI32 inside gcdFuel).
#include <stdint.h>

int32_t gcd(int32_t a, int32_t b) {
  return b == 0 ? a : gcd(b, a % b);
}

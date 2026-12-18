// Held-out unseen program: max via ternary (recaptured from real
// CIRGen — the earlier hand-written inline-operand `cir.ternary`
// form is never emitted by CIRGen; the two-region form is).
#include <stdint.h>

int32_t robust_max(int32_t a, int32_t b) {
  return a < b ? b : a;
}

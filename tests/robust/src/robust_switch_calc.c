// Held-out entry (Phase 2.5): general switch with computed case
// bodies (not the exact `cls` const-return shape).
#include <stdint.h>

int32_t robust_switch_calc(int32_t x) {
  switch (x) {
    case 0: return 10;
    case 1: return x + 1;
    default: return x * 3;
  }
}

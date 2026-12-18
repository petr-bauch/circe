// switch_calc: signed switch with computed case bodies
// (Phase 2.5 corpus twin of robust_switch_calc).
#include <stdint.h>

int32_t switch_calc(int32_t x) {
  switch (x) {
    case 0: return 10;
    case 1: return x + 1;
    default: return x * 3;
  }
}

// Held-out entry (Phase 2.8): statement-position switch with
// fallthrough and stacked labels (computed bodies store into a
// local; `switch_calc` is the return-position twin).
#include <stdint.h>

int32_t robust_switch_fall(int32_t x) {
  int32_t r = x;
  switch (x) {
    case 0:
    case 1:
      r = x + 1;
      break;
    case 2:
      r = x + 10;
      /* fallthrough */
    case 3:
      r = r + 100;
      break;
    default:
      r = x * 3;
      break;
  }
  return r;
}

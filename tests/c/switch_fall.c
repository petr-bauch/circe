// switch_fall: statement-position switch with fallthrough
// and stacked labels (Step 3.0c corpus twin of
// robust_switch_fall).
// Discipline: signed i32 scrutinee, equality cases on consts
// + default; computed bodies store into a local.
// Spec: 0/1 -> x+1, 2 -> x+110 (falls through), 3 -> x+100,
// default -> x*3.
#include <stdint.h>

int32_t switch_fall(int32_t x) {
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

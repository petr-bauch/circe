// Held-out entry (Step 3.10): const-index field read over
// Pt[4] under a fresh name (the `arr_pt0_x` twin).
#include <cstdint>
struct Pt {
  int32_t x;
  int32_t y;
};
int32_t robust_arr_pt0_x(const Pt (&p)[4]) { return p[0].x; }

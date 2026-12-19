// arr_pt0_x: const-index field read over Pt[4]
// (Step 3.7 corpus): erases to word 0 of the flattened
// eight-word array.
#include <cstdint>
struct Pt {
  int32_t x;
  int32_t y;
};
int32_t arr_pt0_x(const Pt (&p)[4]) { return p[0].x; }

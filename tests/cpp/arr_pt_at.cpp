// arr_pt_at_x / arr_pt_at_y: struct-element reads over a
// raw Pt* (Step 4.3 corpus): entries fuse to the flattened
// word reads at 2*n / 2*n+1 (the vec_pt_at canonicals).
#include <cstdint>
struct Pt {
  int32_t x;
  int32_t y;
};
int32_t arr_pt_at_x(const Pt *p, uint64_t n) { return p[n].x; }
int32_t arr_pt_at_y(const Pt *p, uint64_t n) { return p[n].y; }

// vec_pt_at_x / vec_pt_at_y: struct-element reads over
// vector<Pt> (Step 3.7 corpus): entries fuse to flattened
// word reads at 2*n / 2*n+1.
#include <cstdint>
#include <vector>
struct Pt {
  int32_t x;
  int32_t y;
};
int32_t vec_pt_at_x(const std::vector<Pt> &v, uint64_t n) { return v[n].x; }
int32_t vec_pt_at_y(const std::vector<Pt> &v, uint64_t n) { return v[n].y; }

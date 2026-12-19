// Held-out entry (Step 3.10): struct-element field reads
// over vector<Pt> under fresh names (the `vec_pt_at_x/y`
// twins).
#include <cstdint>
#include <vector>
struct Pt {
  int32_t x;
  int32_t y;
};
int32_t robust_vec_pt_at_x(const std::vector<Pt> &v, uint64_t n) {
  return v[n].x;
}
int32_t robust_vec_pt_at_y(const std::vector<Pt> &v, uint64_t n) {
  return v[n].y;
}

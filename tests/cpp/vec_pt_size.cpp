// vec_pt_size: size() over vector<Pt> (Step 3.4 corpus):
// the struct-element size leaf emits the existing
// width-agnostic .vecSize kind.
#include <cstdint>
#include <vector>
struct Pt {
  int32_t x;
  int32_t y;
};
uint64_t vec_pt_size(const std::vector<Pt> &v) { return v.size(); }

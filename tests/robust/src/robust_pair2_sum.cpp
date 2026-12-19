// Held-out entry (Step 3.10): renamed two-field class
// method entry (the `pair2_sum_ref` twin).
#include <cstdint>
struct Pair2 {
  int32_t x;
  int32_t y;
  int32_t sum() const { return x + y; }
};
int32_t robust_pair2_sum_ref(const Pair2 &p) { return p.sum(); }

// pair2_sum_ref / pair2_twice: renamed-class consumers
// (Step 3.8 corpus): a two-i32-field class under a
// non-Point name admits through the M2a shapes (sig
// erasure to the Point tag).
#include <cstdint>
struct Pair2 {
  int32_t x;
  int32_t y;
  int32_t sum() const { return x + y; }
};
int32_t pair2_sum_ref(const Pair2 &p) { return p.sum(); }
int32_t pair2_twice(const Pair2 &p) { return p.sum() + p.sum(); }

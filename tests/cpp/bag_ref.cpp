#include <cstdint>
struct Bag {
  int32_t xs[3];
};
int32_t bag_ref(const Bag &b, uint64_t n) { return b.xs[n]; }

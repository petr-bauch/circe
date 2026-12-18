// Held-out unseen program: range-for sum over std::vector<int32_t>
// (vec_read_sum's indexed loop is the admitted twin; this spelling
// walks iterators instead).
#include <cstdint>
#include <vector>

int32_t robust_vec_range_sum(const std::vector<int32_t> &v) {
  int32_t t = 0;
  for (int32_t x : v) {
    t += x;
  }
  return t;
}

// Held-out entry (Step 3.10): u64 vector read under a
// fresh name (the `v64_at` twin).
#include <cstdint>
#include <vector>
uint64_t robust_v64_at(const std::vector<uint64_t> &v, uint64_t n) {
  return v[n];
}

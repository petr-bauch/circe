// iter_deref / iter_next_deref: iterator dereference over
// a readonly vector<int32_t> (Step 4.3 corpus): entries
// fuse to the guarded element reads at 0 / 1.
// Discipline: `v` is `const&`; the only access is
// `*v.begin()` (resp. `*++v.begin()` advanced by one).
#include <cstdint>
#include <vector>
int32_t iter_deref(const std::vector<int32_t> &v) {
  auto it = v.begin();
  return *it;
}
int32_t iter_next_deref(const std::vector<int32_t> &v) {
  auto it = v.begin();
  ++it;
  return *it;
}

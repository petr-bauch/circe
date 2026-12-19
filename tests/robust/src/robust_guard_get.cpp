// Held-out entry (Step 3.10): RAII guard entry under a
// fresh name (the `guard_get` twin).
#include <cstdint>
struct Guard {
  int32_t v;
  Guard(int32_t x) : v(x) {}
  ~Guard() {}
  int32_t get() const { return v; }
};
int32_t robust_guard_get(int32_t x) {
  Guard g(x);
  return g.get();
}

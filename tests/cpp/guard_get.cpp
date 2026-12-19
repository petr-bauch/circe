// guard_get: RAII guard over a single-i32-field class
// (Step 3.9 corpus): arg-taking ctor field-init, identity
// getter, trivial dtor; entry threads ctor/get through
// the cleanup scope.
#include <cstdint>
struct Guard {
  int32_t v;
  Guard(int32_t x) : v(x) {}
  ~Guard() {}
  int32_t get() const { return v; }
};
int32_t guard_get(int32_t x) {
  Guard g(x);
  return g.get();
}

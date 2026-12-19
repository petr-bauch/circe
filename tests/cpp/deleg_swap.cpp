// deleg_swap: swapped-argument delegation (Step 5.4
// rejection corpus): `use_swap(b, a)` is not the
// (x, y) delegation shape and must reject loudly.
#include <cstdint>
int32_t cmp_add2(int32_t a, int32_t b) { return a + b; }
int32_t use_swap(int32_t a, int32_t b) { return cmp_add2(b, a); }

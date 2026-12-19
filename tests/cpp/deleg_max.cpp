// deleg_max: delegation into a non-add leaf (Step 5.4
// rejection corpus): the module gate must reject
// `use_mx2` even though the caller shape delegates.
#include <cstdint>
int32_t mx2(int32_t a, int32_t b) { return a > b ? a : b; }
int32_t use_mx2(int32_t a, int32_t b) { return mx2(a, b); }

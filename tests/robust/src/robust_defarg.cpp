// robust_defarg: held-out rename of the Step 5.4
// default-argument delegation base (`tests/cpp/defarg.cpp`):
// fresh callee and caller names, same materialized default.
#include <cstdint>
int32_t rd_bump(int32_t a, int32_t d = 1) { return a + d; }
int32_t rd_use_bump(int32_t a) { return rd_bump(a); }

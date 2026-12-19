// link_b: declaration + caller TU for the Step 5.1
// multi-file linking corpus.
#include <cstdint>
int32_t helper_add(int32_t a, int32_t b);
int32_t use_helper(int32_t a, int32_t b) { return helper_add(a, b); }

// link_static1: internal-linkage TU 1 (Step 5.1 merge
// corpus): `twice` collides by mangled name with the
// same helper in link_static2.cpp.
#include <cstdint>
static int32_t twice(int32_t a) { return a + 1; }
int32_t use_twice1(int32_t a) { return twice(a); }

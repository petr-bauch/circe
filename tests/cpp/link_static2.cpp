// link_static2: internal-linkage TU 2 (Step 5.1 merge
// corpus).
#include <cstdint>
static int32_t twice(int32_t a) { return a + 1; }
int32_t use_twice2(int32_t a) { return twice(a); }

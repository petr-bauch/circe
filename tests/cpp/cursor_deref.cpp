// cursor_deref: interior-pointer dereference exemplar
// (Step 4.1 corpus): `*(p + k)` over a bare pointer +
// signed offset admits as the checked array read.
#include <cstdint>
int32_t cursor_deref(const int32_t *p, int64_t k) { return *(p + k); }

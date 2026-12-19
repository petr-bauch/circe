// cursor_fill: mutating pointer-cursor loop exemplar
// (Step 4.4 corpus): `for (q = p; q < p + n; ++q) *q = v;`
// admits as the checked index-write fold over the
// reified array (the `scale` writer-loop precedent).
#include <cstdint>
#include <stddef.h>
void cursor_fill(int32_t *p, size_t n, int32_t v) {
  for (int32_t *q = p; q < p + n; ++q) *q = v;
}

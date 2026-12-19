// cursor_sum: pointer-cursor loop exemplar (Step 4.3
// corpus): `for (q = p; q < p + n; ++q) s += *q;` admits
// as the checked index fold over the taken prefix.
#include <cstdint>
#include <stddef.h>
int32_t cursor_sum(const int32_t *p, size_t n) {
  int32_t s = 0;
  for (const int32_t *q = p; q < p + n; ++q) {
    s += *q;
  }
  return s;
}

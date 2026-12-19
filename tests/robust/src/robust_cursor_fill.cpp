// Held-out variant of `cursor_fill` (Step 4.4): renamed
// entry, same mutating cursor loop over bare pointer +
// length + fill word.
#include <cstdint>
#include <stddef.h>
void fill_cursor(int32_t *p, size_t n, int32_t v) {
  for (int32_t *q = p; q < p + n; ++q) *q = v;
}

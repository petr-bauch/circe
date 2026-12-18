// Held-out unseen program: count occurrences of a needle in a
// bounded array (branch inside the loop, no early exit).
#include <stddef.h>
#include <stdint.h>

uint32_t robust_count_eq(const uint32_t *__restrict a, size_t n, uint32_t needle) {
  uint32_t c = 0;
  for (size_t i = 0; i < n; i++) {
    if (a[i] == needle) {
      c += 1;
    }
  }
  return c;
}

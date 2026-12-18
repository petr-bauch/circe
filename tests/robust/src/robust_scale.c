// Held-out unseen program: in-place scaling writer loop.
#include <stddef.h>
#include <stdint.h>

void robust_scale(uint32_t *__restrict a, size_t n, uint32_t f) {
  for (size_t i = 0; i < n; i++) {
    a[i] = a[i] * f;
  }
}

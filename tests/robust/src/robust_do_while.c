// Held-out entry (Phase 2.8): do-while bounded sum.
// Note: executes the body once even for n == 0 (reads a[0]).
#include <stddef.h>
#include <stdint.h>

uint32_t robust_do_while(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  size_t i = 0;
  do {
    s += a[i];
    i++;
  } while (i < n);
  return s;
}

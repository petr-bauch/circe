// Held-out entry (Phase 2.8): early return inside the loop
// (index of the first nonzero element, or n when none).
#include <stddef.h>
#include <stdint.h>

uint32_t robust_find_first(const uint32_t *__restrict a, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != 0) {
      return (uint32_t)i;
    }
  }
  return (uint32_t)n;
}

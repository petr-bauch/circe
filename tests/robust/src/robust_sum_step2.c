// Held-out negative: stride-2 sum. Lowering admits the shape family
// but the increment literal is 2, not 1 — canonicalisation must
// refuse (fail-closed) and emission must reject loudly rather than
// silently rewriting the stride.
#include <stddef.h>
#include <stdint.h>

uint32_t robust_sum_step2(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  for (size_t i = 0; i < n; i += 2) {
    s += a[i];
  }
  return s;
}

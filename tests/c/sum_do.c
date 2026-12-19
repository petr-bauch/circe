// sum_do: bounded prefix sum over a do-while loop (Step 3.0b
// corpus twin of robust_do_while).
// Discipline: a is __restrict__ + const, n is the exact length,
// only access pattern is a[i] for 0 <= i < n, and the buffer is
// nonempty (the unconditional first iteration reads a[0]).
// Spec: return = sum of the first max(n, 1) elements.
#include <stddef.h>
#include <stdint.h>

uint32_t sum_do(const uint32_t *__restrict a, size_t n) {
  uint32_t s = 0;
  size_t i = 0;
  do {
    s += a[i];
    i++;
  } while (i < n);
  return s;
}

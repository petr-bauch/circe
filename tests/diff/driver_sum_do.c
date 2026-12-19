// Differential-test driver for `sum_do`: args are `n v0 v1 ...`,
// prints the do-while prefix sum (first max(n,1) elements).
// Caps n at 64 (the Lean side tests small inputs; the bound is a driver
// limit, not a semantic one). At least one value is required: the
// unconditional first iteration reads it.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint32_t sum_do(const uint32_t *__restrict a, size_t n);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  unsigned long n = strtoul(argv[1], 0, 10);
  if (n > 64 || argc < (int)(n + 2))
    return 2;
  uint32_t a[64];
  for (unsigned long i = 0; i < n; i++)
    a[i] = (uint32_t)strtoul(argv[2 + i], 0, 10);
  if (n == 0)
    a[0] = (uint32_t)strtoul(argv[2], 0, 10);
  printf("%lu\n", (unsigned long)sum_do(a, n));
  return 0;
}

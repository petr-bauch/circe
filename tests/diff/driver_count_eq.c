// Differential-test driver for `count_eq`: args are
// `n needle w0 ... w(n-1)`, prints the count of needle hits.
// In-range legs compare against this binary; OOB legs are UB in C,
// so they assert Lean-Lean agreement only.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint32_t count_eq(const uint32_t *a, size_t n, uint32_t needle);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  unsigned long n = strtoul(argv[1], 0, 10);
  uint32_t needle = (uint32_t)strtoul(argv[2], 0, 10);
  if (n > 64 || argc < (int)(n + 3))
    return 2;
  uint32_t a[64];
  for (unsigned long i = 0; i < n; i++)
    a[i] = (uint32_t)strtoul(argv[3 + i], 0, 10);
  printf("%lu\n", (unsigned long)count_eq(a, n, needle));
  return 0;
}

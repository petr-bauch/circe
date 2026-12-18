// Differential-test driver for `scale`: args are
// `n f w0 ... w(n-1)`, prints the scaled prefix words
// space-separated by calling the real function. In-range legs
// compare against this binary; OOB legs are UB in C, so they
// assert Lean-Lean agreement only.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void scale(uint32_t *a, size_t n, uint32_t f);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  unsigned long n = strtoul(argv[1], 0, 10);
  uint32_t f = (uint32_t)strtoul(argv[2], 0, 10);
  if (n > 64 || argc < (int)(n + 3))
    return 2;
  uint32_t a[64];
  for (unsigned long i = 0; i < n; i++)
    a[i] = (uint32_t)strtoul(argv[3 + i], 0, 10);
  scale(a, n, f);
  for (unsigned long i = 0; i < n; i++)
    printf("%s%lu", i ? " " : "", (unsigned long)a[i]);
  printf("\n");
  return 0;
}

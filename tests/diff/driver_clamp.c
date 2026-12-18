// Differential-test driver for `clamp`: args are `x lo hi` as
// unsigned 32-bit spellings, prints the clamped value unsigned.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t clamp(int32_t x, int32_t lo, int32_t hi);

int main(int argc, char **argv) {
  if (argc < 4)
    return 2;
  int32_t x = (int32_t)strtoul(argv[1], 0, 10);
  int32_t lo = (int32_t)strtoul(argv[2], 0, 10);
  int32_t hi = (int32_t)strtoul(argv[3], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)clamp(x, lo, hi));
  return 0;
}

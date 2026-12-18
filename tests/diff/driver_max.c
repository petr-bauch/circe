// Differential-test driver for `max`: args are `a b` as unsigned
// 32-bit spellings, prints the signed max as unsigned.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t max(int32_t a, int32_t b);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  int32_t a = (int32_t)strtoul(argv[1], 0, 10);
  int32_t b = (int32_t)strtoul(argv[2], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)max(a, b));
  return 0;
}

// Differential-test driver for `switch_calc`: arg is `x` as
// unsigned 32-bit spelling, prints the result unsigned.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t switch_calc(int32_t x);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  int32_t x = (int32_t)strtoul(argv[1], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)switch_calc(x));
  return 0;
}

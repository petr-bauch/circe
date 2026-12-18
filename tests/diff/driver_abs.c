// Differential-test driver for `abs_i32`: arg is `x` as unsigned
// 32-bit spelling, prints |x| as unsigned. INT_MIN legs are UB
// in C — the Lean suite skips the native leg there.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t abs_i32(int32_t x);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  int32_t x = (int32_t)strtoul(argv[1], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)abs_i32(x));
  return 0;
}

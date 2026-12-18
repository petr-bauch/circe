// Differential-test driver for `add_i8`: args are `a b` (as
// signed 8-bit), prints the wrapped `int8_t` sum by calling the
// real function (so tampering the C under test is caught).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int8_t add_i8(int8_t a, int8_t b);

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  long va = strtol(argv[1], 0, 10);
  long vb = strtol(argv[2], 0, 10);
  if (va < -128 || va > 127 || vb < -128 || vb > 127)
    return 2;
  int8_t a = (int8_t)va;
  int8_t b = (int8_t)vb;
  printf("%d\n", (int)add_i8(a, b));
  return 0;
}

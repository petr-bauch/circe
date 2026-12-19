// Differential-test driver for scheme delegation
// (Step 5.4): `use_cmp(x, y)` and `use_bump(a)` print
// their results. Overflow is exercised Lean-Lean only.
#include <cstdint>
#include <cstdio>
#include <cstdlib>

int32_t use_cmp(int32_t a, int32_t b);
int32_t use_bump(int32_t a);

int main(int argc, char **argv) {
  if (argc == 3) {
    printf("%ld\n", (long)use_cmp((int32_t)strtol(argv[1], 0, 10),
                                   (int32_t)strtol(argv[2], 0, 10)));
    return 0;
  }
  if (argc == 2) {
    printf("%ld\n", (long)use_bump((int32_t)strtol(argv[1], 0, 10)));
    return 0;
  }
  return 2;
}

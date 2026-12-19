// Differential-test driver for `guard_get` (Step 3.9):
// arg is the stored word as a signed spelling; prints
// the entry result signed (identity on all trials).
#include <cstdint>
#include <cstdio>
#include <cstdlib>

int32_t guard_get(int32_t x);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  int32_t x = (int32_t)strtol(argv[1], 0, 10);
  printf("%d\n", guard_get(x));
  return 0;
}

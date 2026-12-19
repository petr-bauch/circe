// Differential-test driver for the Pair2 renamed-class
// slice (Step 3.8): args are `mode` (0 = leaf `sum()`
// direct, 1 = `pair2_sum_ref`, 2 = `pair2_twice`) then
// the two fields `x y` as signed spellings; prints the
// result signed. Trials keep the checked adds in range
// when comparing against native (overflow edges assert
// Lean-Lean agreement only).
#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct Pair2 {
  int32_t x;
  int32_t y;
  int32_t sum() const;
};

int32_t pair2_sum_ref(const Pair2 &p);
int32_t pair2_twice(const Pair2 &p);

int main(int argc, char **argv) {
  if (argc < 4)
    return 2;
  int mode = atoi(argv[1]);
  Pair2 p;
  p.x = (int32_t)strtol(argv[2], 0, 10);
  p.y = (int32_t)strtol(argv[3], 0, 10);
  int32_t r = (mode == 0) ? p.sum()
              : (mode == 1) ? pair2_sum_ref(p)
                            : pair2_twice(p);
  printf("%d\n", r);
  return 0;
}

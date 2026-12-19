// Differential-test driver for `arr_pt0_x`: args are the
// eight flattened words as signed spellings; prints
// field `x` of element 0 signed. Trials keep the array
// full (8 words); shorter spellings pad with zeros.
#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct Pt {
  int32_t x;
  int32_t y;
};

int32_t arr_pt0_x(const Pt (&p)[4]);

int main(int argc, char **argv) {
  Pt p[4] = {};
  for (int i = 1; i < argc && i <= 8; i++) {
    int32_t w = (int32_t)strtol(argv[i], 0, 10);
    if (i % 2 == 1)
      p[(i - 1) / 2].x = w;
    else
      p[i / 2 - 1].y = w;
  }
  printf("%d\n", arr_pt0_x(p));
  return 0;
}

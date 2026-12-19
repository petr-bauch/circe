// Differential-test driver for `twice_sum`: args are the
// two `Point` words as unsigned 32-bit spellings; prints
// the result unsigned. Trials keep |values| small (see
// DiffTwiceSum for the overflow discipline).
#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct Point {
  int32_t x;
  int32_t y;
  int32_t sum() const { return x + y; }
};

int32_t twice_sum(const Point &p);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  Point p;
  p.x = (int32_t)strtoul(argv[1], 0, 10);
  p.y = (int32_t)strtoul(argv[2], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)twice_sum(p));
  return 0;
}

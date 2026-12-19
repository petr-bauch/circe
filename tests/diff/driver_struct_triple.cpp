// Differential-test driver for `struct_triple`: args are
// `x`, `y`, `z` as unsigned 32-bit spellings; prints the
// result unsigned. Trials keep |values| small (see
// DiffStructTriple for the overflow discipline).
#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct Triple {
  int32_t x;
  int32_t y;
  int32_t z;
};

int32_t struct_triple(const Triple &t);

int main(int argc, char **argv) {
  if (argc < 4)
    return 2;
  Triple t;
  t.x = (int32_t)strtoul(argv[1], 0, 10);
  t.y = (int32_t)strtoul(argv[2], 0, 10);
  t.z = (int32_t)strtoul(argv[3], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)struct_triple(t));
  return 0;
}

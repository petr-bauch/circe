// Differential-test driver for `bag_ref`: args are the
// three array words followed by the index `n`, all as
// unsigned spellings; prints the word unsigned. Trials
// keep `n < 3` (off-end reads are UB natively and `OOB`
// in the model).
#include <cstdint>
#include <cstdio>
#include <cstdlib>

struct Bag {
  int32_t xs[3];
};

int32_t bag_ref(const Bag &b, uint64_t n);

int main(int argc, char **argv) {
  if (argc < 5)
    return 2;
  Bag b;
  b.xs[0] = (int32_t)strtoul(argv[1], 0, 10);
  b.xs[1] = (int32_t)strtoul(argv[2], 0, 10);
  b.xs[2] = (int32_t)strtoul(argv[3], 0, 10);
  uint64_t n = (uint64_t)strtoull(argv[4], 0, 10);
  printf("%lu\n", (unsigned long)(uint32_t)bag_ref(b, n));
  return 0;
}

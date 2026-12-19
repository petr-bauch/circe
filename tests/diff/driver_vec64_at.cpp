// Differential-test driver for `v64_at`: args are the
// vector words as unsigned 64-bit spellings followed by
// the index `n`; prints the word unsigned. Trials keep
// `n < size` (off-end reads are UB natively and `OOB`
// in the model).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

uint64_t v64_at(const std::vector<uint64_t> &v, uint64_t n);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  std::vector<uint64_t> v;
  for (int i = 1; i + 1 < argc; i++)
    v.push_back((uint64_t)strtoull(argv[i], 0, 10));
  uint64_t n = (uint64_t)strtoull(argv[argc - 1], 0, 10);
  printf("%llu\n", (unsigned long long)v64_at(v, n));
  return 0;
}

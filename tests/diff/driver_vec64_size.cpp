// Differential-test driver for `v64_size`: args are the
// vector words as unsigned 64-bit spellings; prints the
// word count.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

uint64_t v64_size(const std::vector<uint64_t> &v);

int main(int argc, char **argv) {
  std::vector<uint64_t> v;
  for (int i = 1; i < argc; i++)
    v.push_back((uint64_t)strtoull(argv[i], 0, 10));
  printf("%llu\n", (unsigned long long)v64_size(v));
  return 0;
}

// Differential-test driver for `cursor_sum` (Step 4.3):
// args are the length `n` (unsigned spelling) followed
// by the array words as signed spellings; prints the
// sum signed. Trials keep `n <= size` and adds in range
// when comparing against native (length-past-end reads
// are UB natively; overflow edges assert Lean-Lean only).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int32_t cursor_sum(const int32_t *p, size_t n);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  size_t n = (size_t)strtoull(argv[1], 0, 10);
  std::vector<int32_t> v;
  for (int i = 2; i < argc; i++)
    v.push_back((int32_t)strtol(argv[i], 0, 10));
  printf("%d\n", cursor_sum(v.data(), n));
  return 0;
}

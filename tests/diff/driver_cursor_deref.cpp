// Differential-test driver for `cursor_deref` (Step 4.1):
// args are the array words as signed spellings followed
// by the offset `k` (signed); prints the word signed.
// Trials keep `0 <= k < size` when comparing against
// native (off-end dereference is UB natively).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int32_t cursor_deref(const int32_t *p, int64_t k);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  std::vector<int32_t> v;
  for (int i = 1; i + 1 < argc; i++)
    v.push_back((int32_t)strtol(argv[i], 0, 10));
  int64_t k = (int64_t)strtoll(argv[argc - 1], 0, 10);
  printf("%d\n", cursor_deref(v.data(), k));
  return 0;
}

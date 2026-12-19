// Differential-test driver for `cursor_fill` (Step 4.4):
// args are the length `n`, the fill word `v` (signed
// spellings), then the array words (signed spellings);
// prints the resulting array words space-separated.
// Trials keep `n <= size` when comparing against native
// (past-the-end writes are UB natively; length edges
// assert Lean-Lean agreement only).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

void cursor_fill(int32_t *p, size_t n, int32_t v);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  size_t n = (size_t)strtoull(argv[1], 0, 10);
  int32_t v = (int32_t)strtol(argv[2], 0, 10);
  std::vector<int32_t> arr;
  for (int i = 3; i < argc; i++)
    arr.push_back((int32_t)strtol(argv[i], 0, 10));
  cursor_fill(arr.data(), n, v);
  bool first = true;
  for (int32_t x : arr) {
    if (!first)
      printf(" ");
    first = false;
    printf("%d", x);
  }
  printf("\n");
  return 0;
}

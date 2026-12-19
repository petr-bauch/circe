// Differential-test driver for `iter_deref` /
// `iter_next_deref` (Step 4.3): args are the mode
// (0 = deref, 1 = advanced deref) followed by the
// vector words as signed spellings; prints the word
// signed. Trials keep the vector long enough when
// comparing against native (short dereference is UB
// natively).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int32_t iter_deref(const std::vector<int32_t> &v);
int32_t iter_next_deref(const std::vector<int32_t> &v);

int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  int mode = atoi(argv[1]);
  std::vector<int32_t> v;
  for (int i = 2; i < argc; i++)
    v.push_back((int32_t)strtol(argv[i], 0, 10));
  printf("%d\n", mode == 0 ? iter_deref(v) : iter_next_deref(v));
  return 0;
}

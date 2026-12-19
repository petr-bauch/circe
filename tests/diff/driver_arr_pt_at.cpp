// Differential-test driver for `arr_pt_at_x` /
// `arr_pt_at_y` (Step 4.3): args are the mode (0 = x,
// 1 = y), the flattened words as signed spellings, then
// the element index `n` (unsigned); prints the field
// signed. Trials keep `n` in bounds when comparing
// against native (off-end reads are UB natively).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

struct Pt {
  int32_t x;
  int32_t y;
};

int32_t arr_pt_at_x(const Pt *p, uint64_t n);
int32_t arr_pt_at_y(const Pt *p, uint64_t n);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  int mode = atoi(argv[1]);
  std::vector<int32_t> w;
  for (int i = 2; i + 1 < argc; i++)
    w.push_back((int32_t)strtol(argv[i], 0, 10));
  uint64_t n = (uint64_t)strtoull(argv[argc - 1], 0, 10);
  std::vector<Pt> v(w.size() / 2);
  for (size_t i = 0; i < v.size(); i++) {
    v[i].x = w[2 * i];
    v[i].y = w[2 * i + 1];
  }
  printf("%d\n", mode == 0 ? arr_pt_at_x(v.data(), n)
                           : arr_pt_at_y(v.data(), n));
  return 0;
}

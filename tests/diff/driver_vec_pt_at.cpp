// Differential-test driver for `vec_pt_at_x` / `vec_pt_at_y`:
// args are `mode` (0 = x, 1 = y), the flattened words of
// `vector<Pt>` as signed spellings, then the index `n`;
// prints the field signed. Trials keep `n < size`
// (off-end reads are UB natively).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

struct Pt {
  int32_t x;
  int32_t y;
};

int32_t vec_pt_at_x(const std::vector<Pt> &v, uint64_t n);
int32_t vec_pt_at_y(const std::vector<Pt> &v, uint64_t n);

int main(int argc, char **argv) {
  if (argc < 3)
    return 2;
  int mode = atoi(argv[1]);
  uint64_t n = (uint64_t)strtoull(argv[argc - 1], 0, 10);
  std::vector<Pt> v;
  for (int i = 2; i + 1 < argc; i += 2) {
    Pt p;
    p.x = (int32_t)strtol(argv[i], 0, 10);
    p.y = (int32_t)strtol(argv[i + 1], 0, 10);
    v.push_back(p);
  }
  int32_t r = (mode == 0) ? vec_pt_at_x(v, n) : vec_pt_at_y(v, n);
  printf("%d\n", r);
  return 0;
}

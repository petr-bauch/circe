// struct_triple: three-field struct reads (Step 3.1 corpus
// twin of robust_struct_triple).
// Discipline: `const Triple&` param (single-reference
// triple), field reads project to `fget`, `nsw` adds are
// checked.
#include <cstdint>

struct Triple {
  int32_t x;
  int32_t y;
  int32_t z;
};

int32_t struct_triple(const Triple &t) { return t.x + t.y + t.z; }

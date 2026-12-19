// vec64_at: unchecked `operator[]` over
// `vector<uint64_t>` (Step 3.4 corpus): the `u64` word
// read (`OOB` off the end, like `_S_ref`).
#include <cstdint>
#include <vector>

uint64_t v64_at(const std::vector<uint64_t> &v, uint64_t n) { return v[n]; }

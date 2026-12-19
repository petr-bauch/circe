// vec64_size: `size()` over `vector<uint64_t>` (Step 3.4
// corpus): the length read admits via the shared leaf
// machinery at `u64` element width.
#include <cstdint>
#include <vector>

uint64_t v64_size(const std::vector<uint64_t> &v) { return v.size(); }

// Held-out variant of `alias_observe` (Step 4.5):
// renamed entry, same write-then-observe pair.
#include <cstdint>
int32_t observe_alias(int &p, int &q) {
  p += 1;
  return q;
}

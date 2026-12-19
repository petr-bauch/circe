// delegate: scheme-admission delegation exemplar
// (Step 5.4): a two-operand caller delegating to an
// add-shaped callee under a non-corpus name.
#include <cstdint>
int32_t cmp_add(int32_t a, int32_t b) { return a + b; }
int32_t use_cmp(int32_t a, int32_t b) { return cmp_add(a, b); }

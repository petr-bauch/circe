// defarg: default-argument delegation exemplar
// (Step 5.4): `bump(a)` against `bump(a, d = 1)` —
// CIRGen materializes the default as a call-site const.
#include <cstdint>
int32_t bump(int32_t a, int32_t d = 1) { return a + d; }
int32_t use_bump(int32_t a) { return bump(a); }

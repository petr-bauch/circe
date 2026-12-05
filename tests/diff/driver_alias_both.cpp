// Differential-test driver for `alias_both` (two unconditional writes
// through a may-alias pair): reads two int32 words (decimal) plus a
// `0`/`1` aliased flag, runs `alias_both(p, q)` on two cells — or twice
// on ONE shared cell when `aliased` is set — prints both words.
//
// Only exercised on in-range inputs by the `DiffAliasBoth` suite
// (`INT32_MAX` would overflow in C++, which is UB; overflow is
// asserted on the Lean side only, spec-vs-recomputation).
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void alias_both(int &p, int &q);

int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int32_t p = (int32_t)strtol(argv[1], 0, 10);
  int32_t q = (int32_t)strtol(argv[2], 0, 10);
  bool aliased = (bool)strtol(argv[3], 0, 10);
  if (aliased) {
    alias_both(p, p);
    printf("%ld %ld\n", (long)p, (long)p);
  } else {
    alias_both(p, q);
    printf("%ld %ld\n", (long)p, (long)q);
  }
  return 0;
}

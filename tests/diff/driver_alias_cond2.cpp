// Differential-test driver for `alias_cond2` (two conditional writes
// through a may-alias pair): reads two int32 words (decimal) plus two
// `0`/`1` conditions and a `0`/`1` aliased flag, runs
// `alias_cond2(p, q, c, d)` on two cells — or twice on ONE shared cell
// when `aliased` is set — prints both words.
//
// Only exercised on in-range inputs by the `DiffAliasCond2` suite
// (`INT32_MAX` would overflow in C++, which is UB; overflow is
// asserted on the Lean side only, spec-vs-recomputation). A `false`
// condition masks its add: native never computes it.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void alias_cond2(int &p, int &q, bool c, bool d);

int main(int argc, char **argv) {
  if (argc != 6)
    return 2;
  int32_t p = (int32_t)strtol(argv[1], 0, 10);
  int32_t q = (int32_t)strtol(argv[2], 0, 10);
  bool c = (bool)strtol(argv[3], 0, 10);
  bool d = (bool)strtol(argv[4], 0, 10);
  bool aliased = (bool)strtol(argv[5], 0, 10);
  if (aliased) {
    alias_cond2(p, p, c, d);
    printf("%ld %ld\n", (long)p, (long)p);
  } else {
    alias_cond2(p, q, c, d);
    printf("%ld %ld\n", (long)p, (long)q);
  }
  return 0;
}

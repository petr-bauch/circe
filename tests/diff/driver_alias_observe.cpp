// Differential-test driver for `alias_observe`
// (write-then-observe through a may-alias pair): reads
// two int32 words (decimal) plus a `0`/`1` aliased flag,
// runs `alias_observe(p, q)` on two cells — or twice on
// ONE shared cell when `aliased` is set — prints the
// stored `p` word and the returned word.
//
// Only exercised on in-range inputs by the
// `DiffAliasObserve` suite (`INT32_MAX` would overflow
// in C++, which is UB; overflow is asserted on the Lean
// side only, spec-vs-recomputation).
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t alias_observe(int &p, int &q);

int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int32_t p = (int32_t)strtol(argv[1], 0, 10);
  int32_t q = (int32_t)strtol(argv[2], 0, 10);
  bool aliased = (bool)strtol(argv[3], 0, 10);
  int32_t r;
  if (aliased) {
    r = alias_observe(p, p);
  } else {
    r = alias_observe(p, q);
  }
  printf("%ld %ld\n", (long)p, (long)r);
  return 0;
}

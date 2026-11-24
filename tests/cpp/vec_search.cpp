// vec_search: first-occurrence query of a needle in a haystack
// (std::search idiom). Discipline: `a` and `b` are read-only
// borrows; every access goes through the checked `at()` path.
// Three cursors: outer start `i`, inner offset `j`, window cursor
// `k = i + j` advanced in lockstep, so every index stays a single
// variable. A full `b.size()` match returns its start `i` at once;
// exhaustion returns `a.size()`. No writes, no records, no loud
// leg on valid inputs.
#include <vector>

unsigned long vec_search(const std::vector<int> &a,
                         const std::vector<int> &b) {
  unsigned long i = 0;
  while (i + b.size() <= a.size()) {
    unsigned long j = 0;
    unsigned long k = i;
    while (j < b.size()) {
      if (a.at(k) != b.at(j)) {
        break;
      }
      j = j + 1;
      k = k + 1;
    }
    if (j == b.size()) {
      return i;
    }
    i = i + 1;
  }
  return a.size();
}

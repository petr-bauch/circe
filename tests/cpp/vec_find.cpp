// vec_find: first-occurrence query of a value in a read-only vector
// (std::find idiom). Discipline: `a` is a read-only borrow; every
// access goes through the checked `at()` path; the guard
// `i < a.size()` keeps all indices in bounds. Returns the first
// index holding `x`, or `a.size()` when absent. A single cursor
// (no writes, no records, no loud leg on valid inputs).
#include <vector>

unsigned long vec_find(const std::vector<int> &a, int x) {
  unsigned long i = 0;
  while (i < a.size()) {
    if (a.at(i) == x) {
      return i;
    }
    i = i + 1;
  }
  return a.size();
}

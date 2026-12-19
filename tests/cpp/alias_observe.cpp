// alias_observe: write-then-observe through a may-alias
// pair (`p += 1; return q;`). The returned word observes
// the first store exactly when the two references alias,
// so no pure (p,q) -> (p', ret) pair is sound without the
// address case split: admission is an open-contract Func
// over pinnedCell params (the alias_both precedent),
// transfer case-splits on the addresses, covering
// `unknown` and `mayAlias` alike.
#include <cstdint>
int32_t alias_observe(int &p, int &q) {
  p += 1;
  return q;
}

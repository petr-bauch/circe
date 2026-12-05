// alias_both: unconditional writers through a may-alias pair.
// Discipline: `p` is always `+= 1`, `q` always `+= 2`; whether they
// collide is caller-dependent, with no branch to hide behind — the
// missing guard combination beside `alias_cond` (one conditional arm)
// and `alias_cond2` (two conditional arms). Admission is an
// open-contract `Func` over `pinnedCell` params with `mstore`/`mload`
// mirroring the source order; transfer case-splits on the addresses
// (`decide (a = b)`), covering `unknown` and `mayAlias` alike.
void alias_both(int &p, int &q) {
  p += 1;
  q += 2;
}

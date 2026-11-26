// alias_cond2: two conditional writers through a may-alias pair.
// Discipline: `p` is written only under `c`, `q` only under `d`;
// whether they collide is caller-dependent, and the branches make
// it invisible to purely textual reasoning. The second write's
// frame ("`q` untouched by the first store") holds exactly when the
// pair is disjoint or the `d` arm is skipped.
void alias_cond2(int &p, int &q, bool c, bool d) {
  if (c) {
    p += 1;
  }
  if (d) {
    q += 2;
  }
}

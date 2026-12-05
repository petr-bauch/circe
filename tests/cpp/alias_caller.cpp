// alias_caller: caller-side use of the may-alias open contract.
// Both callers invoke the admitted `alias_both` open contract; the
// first forwards two distinct references (disjoint leg), the second
// forwards one reference twice (aliased leg). Neither caller is
// itself an admitted shape — callers threading caller-aliased
// addresses stay outside the fragment and reject loudly — so the
// verdicts are discharged Mem-direct (shared vs disjoint caller
// `Mem` in the Diff harness, `aliasCaller_both_split` in
// `Circe.CondFrame`), never assumed.
void alias_both(int &p, int &q);
void alias_caller_dis(int &p, int &q) {
  alias_both(p, q);
}
void alias_caller_same(int &x) {
  alias_both(x, x);
}

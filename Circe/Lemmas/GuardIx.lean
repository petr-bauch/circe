/-
Circe.Lemmas.GuardIx — U3/G rule-of-three checked-index guard pack.

The one repeated shape across the graph-slice kernels (DFS, BFS, and
the Dijkstra R-slice): bridging a checked `at()` read or a fused
`ult` guard to a plain `Nat` bound. `getElem_some_lt` (a `some` read
is in bounds), `ultGuard_inBounds` (a true fused guard is in bounds),
and `ultGuard_of_lt` (a bound makes the fused guard true) were proved
inline in all three families — DFS kept the unprefixed names,
BFS carried `bfs`-prefixed copies, Dijkstra `dijkstra`-prefixed
copies — before being harvested here on the third use. Consumers
replace their inline copies with one application; the gate
(byte-identical goldens + CHECK-OK) confirms the refactor changed no
statement.

Design notes (read before extending):
- Bounds side-goals (`l.length < 2 ^ 64`, already in context wherever
  a fused `ofNat 64 l.length` guard is built) stay at the call site,
  following the `CheckedIx` precedent: the pack takes the bound as a
  hypothesis instead of rediscovering it.
- The 64-bit `ofNat` bridge (`toNat_ofNat` + `mod_eq_of_lt`) is
  inlined rather than imported from `Circe.Emit.Fragment`, keeping
  the pack dependency-free like its `CheckedIx` / `TwoCursor`
  siblings.
- Only the positive guard direction lives here. Proving a guard
  `false` from an out-of-range index stays inline: the negation shape
  (`decide_eq_false` + the miss fact) differs per call site and is
  already a one-liner there.
-/
theorem getElem_some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  have hne : l[i]? ≠ none := by simp [h]
  rw [ne_eq, List.getElem?_eq_none_iff] at hne
  omega

/-- A `true` fused guard (`x.ult (ofNat 64 l.length)`) is a strict
    in-bounds fact. -/
theorem ultGuard_inBounds {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64)
    (h : x.ult (BitVec.ofNat 64 l.length) = true) :
    x.toNat < l.length := by
  have h1 : decide (x.toNat < (BitVec.ofNat 64 l.length).toNat) = true := by
    rw [← BitVec.ult_eq_decide]; exact h
  have h2 := of_decide_eq_true h1
  have h3 : (BitVec.ofNat 64 l.length).toNat = l.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  rw [h3] at h2
  exact h2

/-- A strict bound makes the fused guard true. -/
theorem ultGuard_of_lt {x : BitVec 64} {l : List (BitVec 32)}
    (hlen : l.length < 2 ^ 64) (h : x.toNat < l.length) :
    x.ult (BitVec.ofNat 64 l.length) = true := by
  have h2 : x.toNat < (BitVec.ofNat 64 l.length).toNat := by
    have h3 : (BitVec.ofNat 64 l.length).toNat = l.length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlen
    rw [h3]
    exact h
  rw [BitVec.ult_eq_decide]
  exact decide_eq_true h2

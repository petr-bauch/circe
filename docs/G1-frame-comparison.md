# G1 — Frame cost-comparison spike (report-only, 2026-12-05)

Question: for one already-delivered native framing leg, what is
the proof-size delta of re-proving it through the Iris frame
rule instead of the native `memFind_memStore_other`?

## Native leg under test

`memUniqueCopySeed_keep` in
`Circe/Transfer/VecUniqueCopy/Seed.lean` (~line 157): after the
`out`-block survivor store (`memStore_cellsAt_pin` packaging the
existential store + re-pinned snapshot), the `a`-block read-back
is reframed with one native application:

```lean
have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
  have h := memFind_memStore_other m m₁ ao aa to
    ((BitVec.ofNat 64 0).toNat + 1) a0 hmstore haa
  rw [h]; exact hmem_a
```

Cost: 4 lines (1 `have` with 3 explicit address/index/value
arguments + the `haa : ao ≠ aa` side condition, 1 `rw`, the
payload hypothesis). Premises are all first-order and already in
context (`hmstore`, `hmem_a`).

## Iris counterpart

`frame_memStore_cells` in `Circe/Iris/PointsTo.lean` (~line 143):

```lean
theorem frame_memStore_cells (m m' : Mem) (a : Addr) (t : Nat)
    (l : List (BitVec 32)) (i : Nat) (x : BitVec 32) (R : HeapProp Block)
    (hmem : cellsAt m a t l) (hlt : i < l.length)
    (hstore : memStore m a t i x = .ok m')
    (h : (iprop(cellsAtI a t l ∗ R)) (stateOf m)) :
    (iprop(cellsAtI a t (l.set i x) ∗ R)) (stateOf m')
```

plus the write-leg packaging `store_frame_cellsAtI` for the
`ok`-outcome form. To discharge the same keep leg through it,
the proof must (a) lift the `cellsAt` pin to `cellsAtI`
(`star_cellAt` + `star_emp_cellAt` bridge), (b) assemble the
two-block star (`star_intro`), (c) apply the frame rule with an
explicit frame `R` (the `a`-block points-to), and (d) project
back to `memFind` for the downstream `hmem_a`-shaped consumers.
The CondDemo block-level instance (`block_two_store_frame`,
`Circe/Iris/CondDemo.lean`) shows the shape: ~10–14 lines per
keep leg including the star assembly, versus 4 natively.

## Verdict

Native wins on this leg by roughly 3× in lines and needs no
BI vocabulary: the keep-leg frame is a single disjoint-address
rewrite, exactly the case `memFind_memStore_other` was built
for. The Iris rule pays off only where the framed context is a
conjunction the native path must re-thread by hand — the
`condPost_disjoint_star` two-cell post, where the native proof
carried both cells explicitly and the frame version
(`condPost_disjoint_free`, P4) discharged one side silently.

Default for G2+: stay native for single-cell keep-leg framing
(`memStore_cellsAt_pin` + `memFind_memStore_other`); reach for
`store_frame_cellsAtI` only when a second conditional shape (the
pillar-4 escalation trigger) forces a multi-cell frame the
bespoke treatment resists. Nothing migrates; this spike adds no
imports and changes no statements.

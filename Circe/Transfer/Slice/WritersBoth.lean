/-
Circe.Transfer.Slice — N4d-i/ii/iii/iv-a slice transfers plus the M3d `methodSum` leaf.
Over `Circe.Transfer.Flow`.
-/
/- Part: unconditional-writer open-contract transfers (split from
`Circe.Transfer.Slice.Writers`, line budget; `Circe.Transfer.Slice`
re-exports this part). -/
import Circe.Transfer.Flow
import Circe.Emit.AliasBoth
import Circe.CondFrame
import Circe.Transfer.Slice.Array
import Circe.Transfer.Slice.Span
import Circe.Transfer.Slice.At

/-! ## U1 open-contract transfer (`alias_both`).

No pure equality is owed (same S1 `mstore` `AssertFail` pure-side
discipline): each leg evaluates the emitted body symbolically, then
closes the cell posts with the U1 arm lemmas in `Circe.CondFrame`
(`condExecBoth` inversions: the `loadCell_frame` +
`condExec_disjoint_true` composition for disjoint, read-back for
aliased). Store equations stay hypotheses (S0 contract style); the
U1 Diff harness covers success factually. -/

/-- Pinned entry, both writers unconditional, disjoint addresses:
    both stores land, the re-read frames across the first store
    (gate-side `hne` is `pinnedCell_pair_fresh`). -/
theorem memEvalStmt_aliasBoth_disjoint (F : Nat) (p q r₁ r₂ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' m₂ : Mem)
    (hsto1 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 r₁ = .ok m')
    (hsto2 : memStore m' 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasBothFunc.body
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m₂ 1 1 r₁ ∧ cellAt m₂ 0 0 r₂ := by
  have hbody : aliasBothFunc.body =
      .seq (.mstore "p" (.lit (.u64 0))
        (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hp : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 p := by
    unfold cellAt
    simp [memFind]
  have hq : cellAt ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 0 0 q := by
    unfold cellAt
    simp [memFind]
  have hfindp : memFind ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 = some ⟨1, true, [p]⟩ :=
    (pinnedCell_pair_find p q _ rfl).1
  have hmemp : memLoad ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 = .ok p := by
    simp [memLoad, hfindp]
  have hloadp : memEvalExpr
      (.mload "p" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 p) :=
    memEvalExpr_mload_hit "p" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] 0 p 1 1
      (pinnedCell_pair_lookup).1 (by simp [memEvalExpr, litVal]) hmemp
  have hlit1 : memEvalExpr (.lit (.i32 1))
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 1) := by
    simp [memEvalExpr, litVal]
  have haddp : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₁) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r₁ 1 1 m'
    (by simp [memEvalExpr, litVal]) haddp (pinnedCell_pair_lookup).1 hsto1
  have hfind1 : memFind m' 0 = some ⟨0, true, [q]⟩ := by
    rw [memFind_memStore_other _ _ 1 0 1 0 _ hsto1
      pinnedCell_pair_fresh]
    exact (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad m' 0 0 0 = .ok q := by
    simp [memLoad, hfind1]
  have hq1 : loadCell m' 0 0 = .ok q := by
    simp [loadCell, hfind1]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 (by simp [memEvalExpr, litVal]) hmemq
  have hlit2 : memEvalExpr (.lit (.i32 2))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 2) := by
    simp [memEvalExpr, litVal]
  have haddq : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r₂) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ q 2 hloadq hlit2, hq2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 q)]
    m' [("p", 1, 1), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddq (pinnedCell_pair_lookup).2 hsto2
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 q)]
      m₂ [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hposts := condExec_disjoint_true _ m' m₂ 1 0 1 0 p q r₁ r₂
    hp hq pinnedCell_pair_fresh hsto1 hq1 hsto2
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q)], m₂,
        [("p", 1, 1), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq]
    exact hret
  refine ⟨?_, hposts.1, hposts.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hrest]

/-- Shared-cell caller `Mem`, both writers unconditional: the re-read
    observes the first write, the second store wins. -/
theorem memEvalStmt_aliasBoth_aliased (F : Nat) (p r₁ r₂ : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m' m₂ : Mem)
    (hsto1 : memStore ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 r₁ = .ok m')
    (hsto2 : memStore m' 0 0 0 r₂ = .ok m₂) :
    memEvalStmtFuel F aliasBothFunc.body
      [("p", .i32 p), ("q", .i32 p)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) ∧
    cellAt m' 0 0 r₁ ∧ cellAt m₂ 0 0 r₂ := by
  have hbody : aliasBothFunc.body =
      .seq (.mstore "p" (.lit (.u64 0))
        (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0)))) := rfl
  have hlookp : layoutLookup [("p", 0, 0), ("q", 0, 0)] "p" = some (0, 0) :=
    rfl
  have hlookq : layoutLookup [("p", 0, 0), ("q", 0, 0)] "q" = some (0, 0) :=
    rfl
  have hp0 : cellAt ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 p := by
    unfold cellAt
    simp [memFind]
  have hfind0 : memFind ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 =
      some ⟨0, true, [p]⟩ := by
    simp [memFind]
  have hmem0 : memLoad ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 = .ok p := by
    simp [memLoad, hfind0]
  have hpa : memEvalExpr
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
      [("p", .i32 p), ("q", .i32 p)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₁) := by
    have hloadp : memEvalExpr (.mload "p" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 p) :=
      memEvalExpr_mload_hit "p" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] 0 p 0 0 hlookp
        (by simp [memEvalExpr, litVal]) hmem0
    have hlit1 : memEvalExpr (.lit (.i32 1))
        [("p", .i32 p), ("q", .i32 p)]
        ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
        [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 1) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r₁
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 p)]
    ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
    [("p", 0, 0), ("q", 0, 0)] 0 r₁ 0 0 m'
    (by simp [memEvalExpr, litVal]) hpa hlookp hsto1
  have hcell' : cellAt m' 0 0 r₁ :=
    memFind_cell_store _ _ _ _ _ hp0 _ hsto1
  have hfind' : memFind m' 0 = some ⟨0, true, [r₁]⟩ := hcell'
  have hmemr : memLoad m' 0 0 0 = .ok r₁ := by
    simp [memLoad, hfind']
  have haddr : memEvalExpr
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
      [("p", .i32 p), ("q", .i32 p)]
      m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₂) := by
    have hloadr : memEvalExpr (.mload "q" (.lit (.u64 0)))
        [("p", .i32 p), ("q", .i32 p)]
        m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r₁) :=
      memEvalExpr_mload_hit "q" (.lit (.u64 0))
        [("p", .i32 p), ("q", .i32 p)]
        m' [("p", 0, 0), ("q", 0, 0)] 0 r₁ 0 0 hlookq
        (by simp [memEvalExpr, litVal]) hmemr
    have hlit2 : memEvalExpr (.lit (.i32 2))
        [("p", .i32 p), ("q", .i32 p)]
        m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 2) := by
      simp [memEvalExpr, litVal]
    rw [memEvalExpr_add_ok _ _ _ _ _ r₁ 2 hloadr hlit2, hpa2]
    exact i32_map_ok r₂
  have hmq := memEvalStmtFuel_mstore_ok F "q"
    (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2)))
    [("p", .i32 p), ("q", .i32 p)]
    m' [("p", 0, 0), ("q", 0, 0)] 0 r₂ 0 0 m₂
    (by simp [memEvalExpr, litVal]) haddr hlookq hsto2
  have hret : memEvalStmtFuel F (.return_ (.lit (.u32 0)))
      [("p", .i32 p), ("q", .i32 p)]
      m₂ [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        memEvalExpr, litVal]
  have hpost := condPost_aliasCond2_aliased _ _ _ 0 0 p r₁ r₂
    hp0 hsto1 hsto2
  have hrest : memEvalStmtFuel F
      (.seq (.mstore "q" (.lit (.u64 0))
        (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
      (.return_ (.lit (.u32 0))))
      [("p", .i32 p), ("q", .i32 p)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p)], m₂,
        [("p", 0, 0), ("q", 0, 0)]), .returned (.u32 0)) := by
    rw [memEvalStmtFuel_seq_fallthrough _ _ _ _ _ _ _ _ _ hmq]
    exact hret
  refine ⟨?_, hpost.1, hpost.2⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hrest]

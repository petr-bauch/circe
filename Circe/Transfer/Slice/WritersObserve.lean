/-
Circe.Transfer.Slice — Step 4.5 open-contract transfers
(`alias_observe`, split from `Circe.Transfer.Slice.Writers`,
line budget; `Circe.Transfer.Slice` re-exports this part).

Write-then-observe through a may-alias pair: the `p`
store lands first, then the `q` read-back is returned.
Disjoint, the read frames across the store
(`memFind_memStore_other`) and returns the untouched
`q`; aliased, the read observes the store and returns
`p + 1`. The native address case split composes at this
second shape (no Iris escalation), mirroring
`memEvalStmt_aliasBoth_disjoint` / `_aliased` in
`WritersBoth` with the second store replaced by the
observed return.
-/
import Circe.Transfer.Flow
import Circe.Emit.AliasObserve
import Circe.CondFrame
import Circe.Transfer.Slice.Array
import Circe.Transfer.Slice.Span
import Circe.Transfer.Slice.At

/-- Pinned entry, one unconditional writer then observe,
    disjoint addresses: the store lands in `p`'s cell and
    the returned read frames across it. -/
theorem memEvalStmt_aliasObserve_disjoint (F : Nat) (p q r : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r)
    (m' : Mem)
    (hsto1 : memStore ⟨2, [(1, ⟨1, true, [p]⟩),
      (0, ⟨0, true, [q]⟩)], []⟩ 1 1 0 r = .ok m') :
    memEvalStmtFuel F aliasObserveFunc.body
      [("p", .i32 p), ("q", .i32 q)]
      ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
      [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.i32 q)) ∧
    cellAt m' 1 1 r ∧ cellAt m' 0 0 q := by
  have hbody : aliasObserveFunc.body =
      .seq (.mstore "p" (.lit (.u64 0))
        (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
      (.return_ (.mload "q" (.lit (.u64 0)))) := rfl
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
      [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 r) := by
    rw [memEvalExpr_add_ok _ _ _ _ _ p 1 hloadp hlit1, hp1]
    exact i32_map_ok r
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 q)]
    ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩
    [("p", 1, 1), ("q", 0, 0)] 0 r 1 1 m'
    (by simp [memEvalExpr, litVal]) haddp (pinnedCell_pair_lookup).1 hsto1
  have hfind1 : memFind m' 0 = some ⟨0, true, [q]⟩ := by
    rw [memFind_memStore_other _ _ 1 0 1 0 _ hsto1
      pinnedCell_pair_fresh]
    exact (pinnedCell_pair_find p q _ rfl).2
  have hmemq : memLoad m' 0 0 0 = .ok q := by
    simp [memLoad, hfind1]
  have hloadq : memEvalExpr
      (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] = .ok (.i32 q) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] 0 q 0 0
      (pinnedCell_pair_lookup).2 (by simp [memEvalExpr, litVal]) hmemq
  have hret : memEvalStmtFuel F (.return_ (.mload "q" (.lit (.u64 0))))
      [("p", .i32 p), ("q", .i32 q)]
      m' [("p", 1, 1), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 q)], m',
        [("p", 1, 1), ("q", 0, 0)]), .returned (.i32 q)) := by
    cases F <;>
      simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hloadq]
  have hpostP : cellAt m' 1 1 r :=
    memFind_cell_store _ _ _ _ _ hp _ hsto1
  have hpostQ : cellAt m' 0 0 q := by
    unfold cellAt
    rw [memFind_memStore_other _ _ 1 0 1 0 _ hsto1
      pinnedCell_pair_fresh]
    exact hq
  refine ⟨?_, hpostP, hpostQ⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hret]

/-- Shared-cell caller `Mem`: the observed return reads
    back the just-stored word. -/
theorem memEvalStmt_aliasObserve_aliased (F : Nat) (p r : BitVec 32)
    (hp1 : checkedAddI32 p 1 = .ok r)
    (m' : Mem)
    (hsto1 : memStore ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩ 0 0 0 r = .ok m') :
    memEvalStmtFuel F aliasObserveFunc.body
      [("p", .i32 p), ("q", .i32 p)]
      ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
      [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p)], m',
        [("p", 0, 0), ("q", 0, 0)]), .returned (.i32 r)) ∧
    cellAt m' 0 0 r := by
  have hbody : aliasObserveFunc.body =
      .seq (.mstore "p" (.lit (.u64 0))
        (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
      (.return_ (.mload "q" (.lit (.u64 0)))) := rfl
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
      [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r) := by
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
    exact i32_map_ok r
  have hmp := memEvalStmtFuel_mstore_ok F "p"
    (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1)))
    [("p", .i32 p), ("q", .i32 p)]
    ⟨1, [(0, ⟨0, true, [p]⟩)], []⟩
    [("p", 0, 0), ("q", 0, 0)] 0 r 0 0 m'
    (by simp [memEvalExpr, litVal]) hpa hlookp hsto1
  have hpost : cellAt m' 0 0 r :=
    memFind_cell_store _ _ _ _ _ hp0 _ hsto1
  have hfind' : memFind m' 0 = some ⟨0, true, [r]⟩ := hpost
  have hmemr : memLoad m' 0 0 0 = .ok r := by
    simp [memLoad, hfind']
  have hloadr : memEvalExpr (.mload "q" (.lit (.u64 0)))
      [("p", .i32 p), ("q", .i32 p)]
      m' [("p", 0, 0), ("q", 0, 0)] = .ok (.i32 r) :=
    memEvalExpr_mload_hit "q" (.lit (.u64 0))
      [("p", .i32 p), ("q", .i32 p)]
      m' [("p", 0, 0), ("q", 0, 0)] 0 r 0 0 hlookq
      (by simp [memEvalExpr, litVal]) hmemr
  have hret : memEvalStmtFuel F (.return_ (.mload "q" (.lit (.u64 0))))
      [("p", .i32 p), ("q", .i32 p)]
      m' [("p", 0, 0), ("q", 0, 0)] =
      .ok (([("p", .i32 p), ("q", .i32 p)], m',
        [("p", 0, 0), ("q", 0, 0)]), .returned (.i32 r)) := by
    cases F <;>
      simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hloadr]
  refine ⟨?_, hpost⟩
  rw [hbody, memEvalStmtFuel_seq _ _ _ _ _ _ _ _ _ _ _ _ _ hmp hret]

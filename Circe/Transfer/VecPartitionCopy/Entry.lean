/-
Circe.Transfer.VecPartitionCopy — mem transfer for the
dual-record partition (`vec_partition_copy`, the
`std::partition_copy` idiom).

Mirrors the value side (`valPartitionCopyBody_yes/_no`,
`valPartitionCopyBody_shortYes/_shortNo`,
`valPartitionCopyLoop_ok/_err` in
`Circe.Emit.VecPartitionCopy`) step for step on the memory
layer. Each store threads through `memStore` in lockstep
while the other two blocks pin their snapshots: the source
`a` block and the idle record block are each framed across
every store via `memFind_memStore_other` (two framings per
store — the first dual-record write). The signed keeper
test agrees through `memEvalExpr_slt_agree`; both capacity
guards agree through `memEvalExpr_ult_agree` with length-cell
`memLoad`s (short record fails loud via guard-false +
fail). The loop re-inducts over `(ρ, m, π)` with the forward
equation threading (two fuels) plus both keep-counts,
both record bounds, and both record lengths. Entries close
against the forward contract; the closing specs tie the
keeper count to both filtered prefixes over the pure
`List.filter` oracle (`partitionCopyFwd_*` in `Circe.Specs`).
-/
/- Part: entries + transfer + contract (split from `Circe.Transfer.VecPartitionCopy`, line budget;
`Circe.Transfer.VecPartitionCopy` re-exports this part). -/
import Circe.Transfer.VecCopyIf
import Circe.Emit.VecPartitionCopy
import Circe.Specs
import Circe.Transfer.VecPartitionCopy.Bind
import Circe.Transfer.VecPartitionCopy.Loop

/-! ## Memory entries -/

/-- Memory entry, nil leg: the prelude binds the three cursors
    at 0, the loop exits immediately on the empty input, and the
    keeper count reads back 0. -/
theorem memEvalProgFunc_vecPartitionCopy_nil (F : Nat)
    (yes no : List (BitVec 32)) (pivot : BitVec 32)
    (hyes64 : yes.length < 2 ^ 64) (hno64 : no.length < 2 ^ 64) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal ([] : List (BitVec 32)),
        .stdVecVal yes, .stdVecVal no, .i32 pivot] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
  have hbind := bindMemArgs_vecPartitionCopy
    ([] : List (BitVec 32)) yes no pivot
  have hbody : vecPartitionCopyFunc.body =
      (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "wYes" (.u 64)
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (.seq (.let_ "wNo" (.u 64)
            (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq vecPartitionCopyLoop
              (.return_ (.var "wYes")))))) := rfl
  have hlitR : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal ([] : List (BitVec 32))),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)] :=
    memEvalExpr_lit _ _ _ _
  have hlitRV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletR := memRevLet vecPartitionCopyProg F "r" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal ([] : List (BitVec 32))),
      ("yes", .stdVecVal yes), ("no", .stdVecVal no),
      ("pivot", .i32 pivot)]
    (⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 yes.length) :: yes⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
    [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitR hlitRV
  have hlitW : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal ([] : List (BitVec 32))),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0))) :=
    memEvalExpr_lit _ _ _ _
  have hlitWV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletW := memRevLet vecPartitionCopyProg F "wYes" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend [("a", .stdVecVal ([] : List (BitVec 32))),
      ("yes", .stdVecVal yes), ("no", .stdVecVal no),
      ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
    (⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 yes.length) :: yes⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
    [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitW hlitWV
  have hlitN : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend
        [("a", .stdVecVal ([] : List (BitVec 32))),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("a", .stdVecVal ([] : List (BitVec 32))),
            ("yes", .stdVecVal yes), ("no", .stdVecVal no),
            ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0))) :=
    memEvalExpr_lit _ _ _ _
  have hlitNV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend
        [("a", .stdVecVal ([] : List (BitVec 32))),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletN := memRevLet vecPartitionCopyProg F "wNo" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
    (⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 yes.length) :: yes⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
    [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitN hlitNV
  have hw0N : (BitVec.ofNat 64 0).toNat = 0 := by decide
  have haN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "a" =
      some (.stdVecVal ([] : List (BitVec 32))) := by
    rw [envExtend_miss _ _ _ _
      (show ("a" : String) ≠ "wNo" by decide),
      envExtend_miss _ _ _ _
      (show ("a" : String) ≠ "wYes" by decide),
      envExtend_miss _ _ _ _
      (show ("a" : String) ≠ "r" by decide)]
    simp [envLookup]
  have hyesN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "yes" =
      some (.stdVecVal yes) := by
    rw [envExtend_miss _ _ _ _
      (show ("yes" : String) ≠ "wNo" by decide),
      envExtend_miss _ _ _ _
      (show ("yes" : String) ≠ "wYes" by decide),
      envExtend_miss _ _ _ _
      (show ("yes" : String) ≠ "r" by decide)]
    simp [envLookup, show ("yes" : String) ≠ "a" by decide]
  have hnoN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "no" =
      some (.stdVecVal no) := by
    rw [envExtend_miss _ _ _ _
      (show ("no" : String) ≠ "wNo" by decide),
      envExtend_miss _ _ _ _
      (show ("no" : String) ≠ "wYes" by decide),
      envExtend_miss _ _ _ _
      (show ("no" : String) ≠ "r" by decide)]
    simp [envLookup, show ("no" : String) ≠ "a" by decide]
  have hpivN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "pivot" =
      some (.i32 pivot) := by
    rw [envExtend_miss _ _ _ _
      (show ("pivot" : String) ≠ "wNo" by decide),
      envExtend_miss _ _ _ _
      (show ("pivot" : String) ≠ "wYes" by decide),
      envExtend_miss _ _ _ _
      (show ("pivot" : String) ≠ "r" by decide)]
    simp [envLookup, show ("pivot" : String) ≠ "a" by decide]
  have hrN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "r" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [envExtend_miss _ _ _ _
      (show ("r" : String) ≠ "wNo" by decide),
      envExtend_miss _ _ _ _
      (show ("r" : String) ≠ "wYes" by decide)]
    exact envExtend_hit _ _ _
  have hwYesN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "wYes" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [envExtend_miss _ _ _ _
      (show ("wYes" : String) ≠ "wNo" by decide)]
    exact envExtend_hit _ _ _
  have hwNoN : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
      "r" (.u64 (BitVec.ofNat 64 0)))
      "wYes" (.u64 (BitVec.ofNat 64 0)))
      "wNo" (.u64 (BitVec.ofNat 64 0))) "wNo" =
      some (.u64 (BitVec.ofNat 64 0)) :=
    envExtend_hit _ _ _
  obtain ⟨ρ', m', hloop, -, -, -, -,
      ⟨rB', -, -⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
      ⟨wNoB', -, -⟩, -, -, -⟩ :=
    memPartitionCopyLoop_ok vecPartitionCopyProg F 0
      (envExtend (envExtend (envExtend
        [("a", .stdVecVal ([] : List (BitVec 32))),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      ([] : List (BitVec 32)) yes no pivot 0 0 0
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 0)
      yes no 0 0 0
      2 1 0 2 1 0
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length)
      (BitVec.ofNat 32 yes.length)
      (BitVec.ofNat 32 no.length)
      (by simp [layoutLookup]) (by simp [layoutLookup])
      (by simp [layoutLookup])
      (memFind_cons_hit _ _ _ _ _)
      (by
        have hne : (1 : Nat) ≠ 2 := by decide
        rw [memFind_cons_miss _ _ _ _ _ _ hne]
        exact memFind_cons_hit _ _ _ _ _)
      (by
        have hne2 : (0 : Nat) ≠ 2 := by decide
        have hne1 : (0 : Nat) ≠ 1 := by decide
        rw [memFind_cons_miss _ _ _ _ _ _ hne2,
          memFind_cons_miss _ _ _ _ _ _ hne1]
        exact memFind_cons_hit _ _ _ _ _)
      rfl rfl rfl
      (by decide) (by decide) (by decide)
      hw0N hw0N hw0N (by simp) hyes64 hno64
      haN hyesN hnoN hpivN hrN hwYesN hwNoN
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (fun p hp => absurd hp (Nat.not_lt_zero p))
      (by simp) (by simp) (by simp) (by simp) rfl
  have hwEq : wYesB' = BitVec.ofNat 64 0 :=
    BitVec.eq_of_toNat_eq (by rw [hwYesN']; simp)
  have hevW' : memEvalExpr (.var "wYes") ρ' m'
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    rw [← hwEq]
    exact (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hwYesB')
  have hretM := memEvalProgStmt_return vecPartitionCopyProg F
    (.var "wYes") ρ' m' [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
    (.u64 (BitVec.ofNat 64 0)) hevW'
  simp only [memEvalProgFunc, hbind, hbody]
  rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletR,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletN,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloop,
    hretM]

/-- Memory entry, ok leg: a nonempty input with fitting
    records binds the prelude, runs the loop on memory, and
    returns the keeper count. -/
theorem memEvalProgFunc_vecPartitionCopy_ok (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (wYes' wNo' : Nat) (yes' no' : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hle : 1 ≤ la.length)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length)
    (hfwd : partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .ok (la.length, wYes', wNo', yes', no'))
    (hwlen : wYes' = (la.filter (fun y => y.slt pivot)).length) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot] =
      .ok (.u64 (BitVec.ofNat 64 wYes')) := by
  have hbind := bindMemArgs_vecPartitionCopy la yes no pivot
  have hbody : vecPartitionCopyFunc.body =
      (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "wYes" (.u 64)
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (.seq (.let_ "wNo" (.u 64)
            (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq vecPartitionCopyLoop
              (.return_ (.var "wYes")))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at hle
  | cons b0 ys =>
    subst hla
    have hlitR : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)] :=
      memEvalExpr_lit _ _ _ _
    have hlitRV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)] =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletR := memRevLet vecPartitionCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
        ("no", .stdVecVal no), ("pivot", .i32 pivot)]
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitR hlitRV
    have hlitW : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal (b0 :: ys)),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          (envExtend [("a", .stdVecVal (b0 :: ys)),
            ("yes", .stdVecVal yes), ("no", .stdVecVal no),
            ("pivot", .i32 pivot)]
            "r" (.u64 (BitVec.ofNat 64 0))) :=
      memEvalExpr_lit _ _ _ _
    have hlitWV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal (b0 :: ys)),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0))) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletW := memRevLet vecPartitionCopyProg F "wYes" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal (b0 :: ys)),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitW hlitWV
    have hlitN : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          (envExtend (envExtend
            [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
              ("no", .stdVecVal no), ("pivot", .i32 pivot)]
            "r" (.u64 (BitVec.ofNat 64 0)))
            "wYes" (.u64 (BitVec.ofNat 64 0))) :=
      memEvalExpr_lit _ _ _ _
    have hlitNV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0))) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletN := memRevLet vecPartitionCopyProg F "wNo" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitN hlitNV
    have hw0N : (BitVec.ofNat 64 0).toNat = 0 := by decide
    have haA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "a" =
        some (.stdVecVal (b0 :: ys)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide)]
      simp [envLookup]
    have hyesA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "yes" =
        some (.stdVecVal yes) := by
      rw [envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "r" by decide)]
      simp [envLookup, show ("yes" : String) ≠ "a" by decide]
    have hnoA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "no" =
        some (.stdVecVal no) := by
      rw [envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "r" by decide)]
      simp [envLookup, show ("no" : String) ≠ "a" by decide]
    have hpivA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "pivot" =
        some (.i32 pivot) := by
      rw [envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "r" by decide)]
      simp [envLookup, show ("pivot" : String) ≠ "a" by decide]
    have hrA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "r" =
        some (.u64 (BitVec.ofNat 64 0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("r" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("r" : String) ≠ "wYes" by decide)]
      exact envExtend_hit _ _ _
    have hwYesA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "wYes" =
        some (.u64 (BitVec.ofNat 64 0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("wYes" : String) ≠ "wNo" by decide)]
      exact envExtend_hit _ _ _
    have hwNoA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "wNo" =
        some (.u64 (BitVec.ofNat 64 0)) :=
      envExtend_hit _ _ _
    obtain ⟨ρ', m', hloop, -, -, -, -,
        ⟨rB', -, -⟩, ⟨wYesB', hwYesB', hwYesN'⟩,
        ⟨wNoB', -, -⟩, -, -, -⟩ :=
      memPartitionCopyLoop_ok vecPartitionCopyProg F
        ((b0 :: ys).length)
        (envExtend (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0)))
          "wNo" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
        (b0 :: ys) yes no pivot 0 0 0
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0)
        yes' no' ((b0 :: ys).length) wYes' wNo'
        2 1 0 2 1 0
        (BitVec.ofNat 32 (b0 :: ys).length)
        (BitVec.ofNat 32 yes.length)
        (BitVec.ofNat 32 no.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        (by simp [layoutLookup])
        (memFind_cons_hit _ _ _ _ _)
        (by
          have hne : (1 : Nat) ≠ 2 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne]
          exact memFind_cons_hit _ _ _ _ _)
        (by
          have hne2 : (0 : Nat) ≠ 2 := by decide
          have hne1 : (0 : Nat) ≠ 1 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne2,
            memFind_cons_miss _ _ _ _ _ _ hne1]
          exact memFind_cons_hit _ _ _ _ _)
        rfl rfl rfl
        (by decide) (by decide) (by decide)
        hw0N hw0N hw0N hla64 hyes64 hno64
        haA hyesA hnoA hpivA hrA hwYesA hwNoA
        (by omega) hF (Nat.le_refl _)
        hread (by simp) (by simp) hcapYes hcapNo hfwd
    have hwEq : wYesB' = BitVec.ofNat 64 wYes' := by
      apply BitVec.eq_of_toNat_eq
      rw [hwYesN', BitVec.toNat_ofNat]
      have hlen : wYes' < 2 ^ 64 := by omega
      exact (Nat.mod_eq_of_lt hlen).symm
    have hevW' : memEvalExpr (.var "wYes") ρ' m'
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        .ok (.u64 (BitVec.ofNat 64 wYes')) := by
      rw [← hwEq]
      exact (memEvalExpr_var _ _ _ _).trans
        (evalExpr_var_hit _ _ _ hwYesB')
    have hretM := memEvalProgStmt_return vecPartitionCopyProg F
      (.var "wYes") ρ' m' [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 wYes')) hevW'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletR,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletN,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloop,
      hretM]

/-- Memory entry, err leg: a nonempty input with a short
    record on either side binds the prelude, then the loop
    fails loud (the `return` is unreachable). -/
theorem memEvalProgFunc_vecPartitionCopy_err (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hmore : yes.length < (la.filter (fun y => y.slt pivot)).length ∨
      no.length < (la.filter (fun y => !(y.slt pivot))).length)
    (hfwd : partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .error .AssertFail) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot] =
      .error .AssertFail := by
  have hbind := bindMemArgs_vecPartitionCopy la yes no pivot
  have hbody : vecPartitionCopyFunc.body =
      (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "wYes" (.u 64)
          (.lit (.u64 (BitVec.ofNat 64 0))))
          (.seq (.let_ "wNo" (.u 64)
            (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq vecPartitionCopyLoop
              (.return_ (.var "wYes")))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at hmore
  | cons b0 ys =>
    subst hla
    have hlitR : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)] :=
      memEvalExpr_lit _ _ _ _
    have hlitRV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)] =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletR := memRevLet vecPartitionCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
        ("no", .stdVecVal no), ("pivot", .i32 pivot)]
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitR hlitRV
    have hlitW : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal (b0 :: ys)),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          (envExtend [("a", .stdVecVal (b0 :: ys)),
            ("yes", .stdVecVal yes), ("no", .stdVecVal no),
            ("pivot", .i32 pivot)]
            "r" (.u64 (BitVec.ofNat 64 0))) :=
      memEvalExpr_lit _ _ _ _
    have hlitWV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal (b0 :: ys)),
          ("yes", .stdVecVal yes), ("no", .stdVecVal no),
          ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0))) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletW := memRevLet vecPartitionCopyProg F "wYes" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal (b0 :: ys)),
        ("yes", .stdVecVal yes), ("no", .stdVecVal no),
        ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitW hlitWV
    have hlitN : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
          (envExtend (envExtend
            [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
              ("no", .stdVecVal no), ("pivot", .i32 pivot)]
            "r" (.u64 (BitVec.ofNat 64 0)))
            "wYes" (.u64 (BitVec.ofNat 64 0))) :=
      memEvalExpr_lit _ _ _ _
    have hlitNV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0))) =
        .ok (.u64 (BitVec.ofNat 64 0)) := by
      simp [evalExpr, litVal]
    have hletN := memRevLet vecPartitionCopyProg F "wNo" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
      (⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 yes.length) :: yes⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
      [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
      (.u64 (BitVec.ofNat 64 0))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitN hlitNV
    have hw0N : (BitVec.ofNat 64 0).toNat = 0 := by decide
    have heA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "a" =
        some (.stdVecVal (b0 :: ys)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide)]
      simp [envLookup]
    have heYesA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "yes" =
        some (.stdVecVal yes) := by
      rw [envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("yes" : String) ≠ "r" by decide)]
      simp [envLookup, show ("yes" : String) ≠ "a" by decide]
    have heNoA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "no" =
        some (.stdVecVal no) := by
      rw [envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("no" : String) ≠ "r" by decide)]
      simp [envLookup, show ("no" : String) ≠ "a" by decide]
    have hepivA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "pivot" =
        some (.i32 pivot) := by
      rw [envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "wYes" by decide),
        envExtend_miss _ _ _ _
        (show ("pivot" : String) ≠ "r" by decide)]
      simp [envLookup, show ("pivot" : String) ≠ "a" by decide]
    have herA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "r" =
        some (.u64 (BitVec.ofNat 64 0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("r" : String) ≠ "wNo" by decide),
        envExtend_miss _ _ _ _
        (show ("r" : String) ≠ "wYes" by decide)]
      exact envExtend_hit _ _ _
    have hewYesA : envLookup (envExtend (envExtend (envExtend
        [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
          ("no", .stdVecVal no), ("pivot", .i32 pivot)]
        "r" (.u64 (BitVec.ofNat 64 0)))
        "wYes" (.u64 (BitVec.ofNat 64 0)))
        "wNo" (.u64 (BitVec.ofNat 64 0))) "wYes" =
        some (.u64 (BitVec.ofNat 64 0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("wYes" : String) ≠ "wNo" by decide)]
      exact envExtend_hit _ _ _
    have hloop : memEvalProgStmt vecPartitionCopyProg F
        vecPartitionCopyLoop
        (envExtend (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0)))
          "wNo" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)] =
        .error .AssertFail :=
      memPartitionCopyLoop_err vecPartitionCopyProg F
        ((b0 :: ys).length)
        (envExtend (envExtend (envExtend
          [("a", .stdVecVal (b0 :: ys)), ("yes", .stdVecVal yes),
            ("no", .stdVecVal no), ("pivot", .i32 pivot)]
          "r" (.u64 (BitVec.ofNat 64 0)))
          "wYes" (.u64 (BitVec.ofNat 64 0)))
          "wNo" (.u64 (BitVec.ofNat 64 0)))
        (⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 (b0 :: ys).length) :: (b0 :: ys)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 yes.length) :: yes⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 no.length) :: no⟩)], []⟩ : Mem)
        [("a", 2, 2), ("yes", 1, 1), ("no", 0, 0)]
        (b0 :: ys) yes no pivot 0 0 0
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0)
        2 1 0 2 1 0
        (BitVec.ofNat 32 (b0 :: ys).length)
        (BitVec.ofNat 32 yes.length)
        (BitVec.ofNat 32 no.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        (by simp [layoutLookup])
        (memFind_cons_hit _ _ _ _ _)
        (by
          have hne : (1 : Nat) ≠ 2 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne]
          exact memFind_cons_hit _ _ _ _ _)
        (by
          have hne2 : (0 : Nat) ≠ 2 := by decide
          have hne1 : (0 : Nat) ≠ 1 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne2,
            memFind_cons_miss _ _ _ _ _ _ hne1]
          exact memFind_cons_hit _ _ _ _ _)
        rfl rfl rfl
        (by decide) (by decide) (by decide)
        hw0N hw0N hw0N hla64 hyes64 hno64
        heA heYesA heNoA hepivA herA hewYesA
        (envExtend_hit _ _ _)
        (by omega) hF (Nat.le_refl _)
        hread (by simp) (by simp) hfwd
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletR,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletN,
      memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hloop]

/-! ## Transfer + closing contract -/

/-- Transfer for `vec_partition_copy`, ok leg: both layers agree
    on the keeper count. -/
theorem memTransferProg_vecPartitionCopy_ok (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (wYes' wNo' : Nat) (yes' no' : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hle : 1 ≤ la.length)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length)
    (hfwd : partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .ok (la.length, wYes', wNo', yes', no'))
    (hwlen : wYes' = (la.filter (fun y => y.slt pivot)).length)
    (_h : oracleNoalias vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot]) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot] =
      evalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
        [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
          .i32 pivot] := by
  rw [memEvalProgFunc_vecPartitionCopy_ok F la yes no pivot
    wYes' wNo' yes' no' hla64 hyes64 hno64 hF hle hread hcapYes
    hcapNo hfwd hwlen,
    evalProgFunc_vecPartitionCopy_ok F la yes no pivot
    wYes' wNo' yes' no' hla64 hyes64 hno64 hF hle hread hcapYes
    hcapNo hfwd hwlen]

/-- Transfer for `vec_partition_copy`, err leg: both sides fail
    loud on a short record. -/
theorem memTransferProg_vecPartitionCopy_err (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hmore : yes.length < (la.filter (fun y => y.slt pivot)).length ∨
      no.length < (la.filter (fun y => !(y.slt pivot))).length)
    (hfwd : partitionCopyFwd pivot la yes no la.length 0 0 0 =
      .error .AssertFail)
    (_h : oracleNoalias vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot]) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot] =
      evalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
        [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
          .i32 pivot] := by
  rw [memEvalProgFunc_vecPartitionCopy_err F la yes no pivot
    hla64 hyes64 hno64 hF hread hmore hfwd,
    evalProgFunc_vecPartitionCopy_err F la yes no pivot
    hla64 hyes64 hno64 hF hread hmore hfwd]

/-- Closing dual-record partition contract, ok leg: when both
    records fit, the forward returns the keeper count over the
    keeper prefix and the dropper prefix, both record lengths
    unchanged. -/
theorem evalProgFunc_vecPartitionCopy_spec_ok (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hcapYes : (la.filter (fun y => y.slt pivot)).length
      ≤ yes.length)
    (hcapNo : (la.filter (fun y => !(y.slt pivot))).length
      ≤ no.length) :
    ∃ (wYes' : Nat) (wNo' : Nat) (yes' no' : List (BitVec 32)),
      memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
        [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
          .i32 pivot] =
        .ok (.u64 (BitVec.ofNat 64 wYes')) ∧
      yes'.take wYes' = la.filter (fun y => y.slt pivot) ∧
      no'.take wNo' = la.filter (fun y => !(y.slt pivot)) ∧
      wYes' = (la.filter (fun y => y.slt pivot)).length ∧
      wNo' = (la.filter (fun y => !(y.slt pivot))).length ∧
      yes'.length = yes.length ∧ no'.length = no.length := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  cases hla : la with
  | nil =>
    subst hla
    refine ⟨0, 0, yes, no,
      memEvalProgFunc_vecPartitionCopy_nil F yes no pivot
        hyes64 hno64, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp
    · simp
  | cons b0 ys =>
    subst hla
    obtain ⟨wYes', wNo', yes', no', hfwd, hcntYes, hcntNo⟩ :=
      partitionCopyFwd_ok pivot (b0 :: ys) yes no
        ((b0 :: ys).length) 0 0 0 (Nat.zero_le _) (Nat.le_refl _)
        hread (by simp) (by simp) hcapYes hcapNo
    obtain ⟨hprefYes, hprefNo, -, -, hlenYes, hlenNo⟩ :=
      partitionCopyFwd_prefix pivot (b0 :: ys) yes no
        ((b0 :: ys).length) 0 0 0 wYes' wNo' yes no yes' no'
        (Nat.zero_le _) (Nat.le_refl _) rfl rfl hread (by simp)
        (by simp) hcapYes hcapNo (by simp) (by simp)
        (fun j _ => rfl) (fun j _ => rfl) hfwd
    have hwEq : wYes' =
        ((b0 :: ys).filter (fun y => y.slt pivot)).length := by
      rw [List.take_length] at hcntYes
      exact hcntYes.symm
    have hwEqNo : wNo' =
        ((b0 :: ys).filter
          (fun y => !(y.slt pivot))).length := by
      rw [List.take_length] at hcntNo
      exact hcntNo.symm
    have heval := evalProgFunc_vecPartitionCopy_ok F (b0 :: ys)
      yes no pivot wYes' wNo' yes' no' hla64 hyes64 hno64 hF
      (by simp) hread hcapYes hcapNo hfwd hwEq
    have htrans := memTransferProg_vecPartitionCopy_ok F (b0 :: ys)
      yes no pivot wYes' wNo' yes' no' hla64 hyes64 hno64 hF
      (by simp) hread hcapYes hcapNo hfwd hwEq
      (oracleNoalias_vecPartitionCopy _ _ _ _)
    rw [htrans]
    exact ⟨wYes', wNo', yes', no', heval, hprefYes, hprefNo, hwEq,
      hwEqNo, hlenYes, hlenNo⟩

/-- Closing dual-record partition contract, err leg: a short
    record on either side fails loud on both layers. -/
theorem evalProgFunc_vecPartitionCopy_spec_err (F : Nat)
    (la yes no : List (BitVec 32)) (pivot : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hyes64 : yes.length < 2 ^ 64)
    (hno64 : no.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hmore : yes.length < (la.filter (fun y => y.slt pivot)).length ∨
      no.length < (la.filter (fun y => !(y.slt pivot))).length) :
    memEvalProgFunc vecPartitionCopyProg F vecPartitionCopyFunc
      [.stdVecVal la, .stdVecVal yes, .stdVecVal no,
        .i32 pivot] =
      .error .AssertFail := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  cases hla : la with
  | nil =>
    subst hla
    simp at hmore
  | cons b0 ys =>
    subst hla
    have hfwd := hmore.elim
      (partitionCopyFwd_err_of_yes_short pivot (b0 :: ys) yes no
        hread)
      (partitionCopyFwd_err_of_no_short pivot (b0 :: ys) yes no
        hread)
    have herrM := memEvalProgFunc_vecPartitionCopy_err F (b0 :: ys)
      yes no pivot hla64 hyes64 hno64 hF hread hmore hfwd
    exact herrM

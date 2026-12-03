/-
Circe.Transfer.VecUniqueCopy — mem transfer for the caller-record
squeeze (`vec_unique_copy`, the `std::unique_copy` idiom; P2-M16).

Mirrors the value side (`valUniqueCopySeed_hit/_short`,
`valUniqueCopyBody_keep/_short/_drop`, `valUniqueCopyLoop_ok/_err`
in `Circe.Emit.VecUniqueCopy`) step for step on the memory
layer: the read-only `a` block pins its snapshot while the
record block threads through `memStore` in lockstep (the `a`
block framed across each `out` store via
`memFind_memStore_other`); the keep test reads the previous
survivor from the record through `memLoad`, the keep store is
guarded by the inner `ult` (the short-`out` leg fires the loud
`AssertFail` through guard-false + fail), and the loop
re-inducts over `(ρ, m, π)` with the forward equation
threading (two fuels) plus the squeezed-prefix invariant and
the record bound. Entries close against the forward contract;
the closing specs tie the `u64` survivor count to the `dedupAdj`
prefix over the independent squeeze oracle
(`uniqueCopyFwd_*` in `Circe.Specs`).
-/
/- Part: memory entries (split from `Circe.Transfer.VecUniqueCopy`, line budget;
`Circe.Transfer.VecUniqueCopy` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUniqueCopy
import Circe.Specs
import Circe.Transfer.VecUniqueCopy.Seed
import Circe.Transfer.VecUniqueCopy.Loop

/-! ## Memory entries -/

/-- Memory nil: the empty input exits early with `0` on the
    memory layer (the entry guard agrees with the value
    guard through `memEvalExpr_ueq_agree`). -/
theorem memEvalProgFunc_vecUniqueCopy_nil (F : Nat)
    (lo : List (BitVec 32)) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal ([] : List (BitVec 32)),
        .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
  have hbind := bindMemArgs_vecUniqueCopy [] lo
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  have hmem_a : memFind
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) ::
          lo⟩)], []⟩ 1 =
      some ⟨1, true, (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩ :=
    memFind_cons_hit _ _ _ _ _
  have hlay_a : layoutLookup [("a", 1, 1), ("out", 0, 0)] "a" =
      some (1, 1) := by simp [layoutLookup]
  have hlenV : evalExpr (.stdVecLen "a")
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 ([] : List (BitVec 32)).length)) :=
    evalExpr_stdVecLen_some _ _ _
      (by simp [envLookup])
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hguardV : evalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)] =
      .ok (.b true) := by
    have hlenN :
        (BitVec.ofNat 64 ([] : List (BitVec 32)).length).toNat =
        ([] : List (BitVec 32)).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp)
    have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)]
      (BitVec.ofNat 64 ([] : List (BitVec 32)).length)
      (BitVec.ofNat 64 0) hlenV hlitV
    simpa [hlenN] using h
  have hguardM : memEvalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) ::
          lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] = .ok (.b true) := by
    have hmemLen : memLoad
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
            ([] : List (BitVec 32))⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) ::
            lo⟩)], []⟩ 1 1 0 =
        .ok (BitVec.ofNat 32 ([] : List (BitVec 32)).length) :=
      memLoad_cellsAt _ 1 1 0 _ _ hmem_a (by simp)
    have hag := memEvalExpr_ueq_agree (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) ::
          lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)]
      (memEvalExpr_stdVecLen_hit "a" _ _ _ _ _ _ hlay_a
        (by simp [envLookup]) hmemLen)
      (memEvalExpr_lit _ _ _ _)
    rw [hag]; exact hguardV
  have hifT := memEvalProgStmt_if_true vecUniqueCopyProg F
    (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
    (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
    [("a", .stdVecVal ([] : List (BitVec 32))),
      ("out", .stdVecVal lo)]
    ⟨2, [(1, ⟨1, true,
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) ::
        lo⟩)], []⟩
    [("a", 1, 1), ("out", 0, 0)] hguardM
  have hlitM : memEvalExpr
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal ([] : List (BitVec 32))),
        ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
          ([] : List (BitVec 32))⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) ::
          lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal ([] : List (BitVec 32))),
          ("out", .stdVecVal lo)] :=
    memEvalExpr_lit _ _ _ _
  have hretM := memEvalProgStmt_return vecUniqueCopyProg F
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal ([] : List (BitVec 32))),
      ("out", .stdVecVal lo)]
    ⟨2, [(1, ⟨1, true,
      (BitVec.ofNat 32 ([] : List (BitVec 32)).length) ::
        ([] : List (BitVec 32))⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) ::
        lo⟩)], []⟩
    [("a", 1, 1), ("out", 0, 0)]
    (.u64 (BitVec.ofNat 64 0)) (hlitM.trans hlitV)
  simp only [memEvalProgFunc, hbind, hbody]
  rw [memEvalProgStmt_seq_returned _ _ _ _ _ _ _ _ _ _ _
    (hifT.trans hretM)]

/-- Memory entry, seed-short leg: a nonempty input with an
    empty record fails loud at the seed store. -/
theorem memEvalProgFunc_vecUniqueCopy_seedShort (F : Nat)
    (la lo : List (BitVec 32)) (a0 : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (ha0 : la[0]? = some a0) (hmiss : lo[0]? = none) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail := by
  have hbind := bindMemArgs_vecUniqueCopy la lo
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  have hmem_a₀ : memFind
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 =
      some ⟨1, true, (BitVec.ofNat 32 la.length) :: la⟩ :=
    memFind_cons_hit _ _ _ _ _
  have hmem_o₀ : memFind
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 0 =
      some ⟨0, true, (BitVec.ofNat 32 lo.length) :: lo⟩ := by
    rw [memFind_cons_miss _ _ _ _ _ _ (by decide : (0 : Nat) ≠ 1)]
    exact memFind_cons_hit _ _ _ _ _
  have hlay_a₀ : layoutLookup [("a", 1, 1), ("out", 0, 0)]
      "a" = some (1, 1) := by simp [layoutLookup]
  have hlay_o₀ : layoutLookup [("a", 1, 1), ("out", 0, 0)]
      "out" = some (0, 0) := by simp [layoutLookup]
  have haa₀ : (1 : Nat) ≠ 0 := by decide
  have ha₂ : envLookup [("a", .stdVecVal la),
      ("out", .stdVecVal lo)] "a" =
      some (.stdVecVal la) := by simp [envLookup]
  have hout₂ : envLookup [("a", .stdVecVal la),
      ("out", .stdVecVal lo)] "out" =
      some (.stdVecVal lo) := by
    simp [envLookup, show ("out" : String) ≠ "a" by decide]
  have hlenV : evalExpr (.stdVecLen "a")
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha₂
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hlenN : (BitVec.ofNat 64 la.length).toNat = la.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hla64
  have hpos : 0 < la.length := by
    have hne : la ≠ [] := by
      intro hnil; rw [hnil] at ha0; simp at ha0
    exact List.length_pos_iff.mpr hne
  have hnn : BitVec.ofNat 64 la.length ≠ BitVec.ofNat 64 0 := by
    intro hcon
    have h0 := congrArg BitVec.toNat hcon
    rw [hlenN] at h0
    have hnil : la = [] := List.length_eq_zero_iff.mp h0
    rw [hnil] at ha0
    simp at ha0
  have hbeq : (BitVec.ofNat 64 la.length ==
      BitVec.ofNat 64 0) = false :=
    beq_eq_false_iff_ne.mpr hnn
  have hguardV : evalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)] =
      .ok (.b false) := by
    have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)]
      (BitVec.ofNat 64 la.length)
      (BitVec.ofNat 64 0) hlenV hlitV
    rwa [hbeq] at h
  have hguardM : memEvalExpr (.ueq (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0))))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] = .ok (.b false) := by
    have hmemLen : memLoad
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 1 0 =
        .ok (BitVec.ofNat 32 la.length) := by
      exact memLoad_cellsAt _ 1 1 0 _ _ hmem_a₀ (by simp)
    have hag := memEvalExpr_ueq_agree (.stdVecLen "a")
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)]
      (memEvalExpr_stdVecLen_hit "a" _ _ _ _ _ _ hlay_a₀
        (by simp [envLookup]) hmemLen)
      (memEvalExpr_lit _ _ _ _)
    rw [hag]; exact hguardV
  have hifF := memEvalProgStmt_if_false vecUniqueCopyProg F
    (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
    (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
    [("a", .stdVecVal la), ("out", .stdVecVal lo)]
    ⟨2, [(1, ⟨1, true,
      (BitVec.ofNat 32 la.length) :: la⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
    [("a", 1, 1), ("out", 0, 0)] hguardM
  have hskipM : memEvalProgStmt vecUniqueCopyProg F .skip
      [("a", .stdVecVal la), ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] =
      .ok (([("a", .stdVecVal la), ("out", .stdVecVal lo)],
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩,
        [("a", 1, 1), ("out", 0, 0)]), .fellThrough) := by
    cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
      memEvalStmtZero, memEvalStmtWith]
  have hfallM := hifF.trans hskipM
  have hseedM := memUniqueCopySeed_short vecUniqueCopyProg F
    [("a", .stdVecVal la), ("out", .stdVecVal lo)]
    ⟨2, [(1, ⟨1, true,
      (BitVec.ofNat 32 la.length) :: la⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
    [("a", 1, 1), ("out", 0, 0)]
    la lo a0 1 0 1 0
    (BitVec.ofNat 32 la.length) (BitVec.ofNat 32 lo.length)
    hlay_a₀ hlay_o₀ hmem_a₀ hmem_o₀ rfl
    hlo64 ha₂ hout₂ ha0 hmiss
  simp only [memEvalProgFunc, hbind, hbody]
  rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hfallM,
    memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hseedM]

/-- Memory entry, ok leg: the prelude binds, the seed plants
    the first survivor, the loop runs, and the survivor count
    returns. -/
theorem memEvalProgFunc_vecUniqueCopy_ok (F : Nat)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (w' : Nat) (lo' : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcap : (dedupAdj la).length ≤ lo.length)
    (ha0 : la[0]? = some a0)
    (ho0 : lo[0]? = some o0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0) la.length 1 1 =
      .ok (la.length, w', lo')) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) := by
  have hbind := bindMemArgs_vecUniqueCopy la lo
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at ha0
  | cons b0 ys =>
    subst hla
    have hab : a0 = b0 := by
      have hb0 : (b0 :: ys)[0]? = some b0 := by simp
      exact Option.some.inj (ha0.symm.trans hb0)
    subst b0
    have hlen1 : 1 ≤ (a0 :: ys).length := by simp
    have h0lt : 0 < lo.length := transformRead_lt lo 0 o0 ho0
    have ha₂ : envLookup [("a", .stdVecVal (a0 :: ys)),
        ("out", .stdVecVal lo)] "a" =
        some (.stdVecVal (a0 :: ys)) := by simp [envLookup]
    have hout₂ : envLookup [("a", .stdVecVal (a0 :: ys)),
        ("out", .stdVecVal lo)] "out" =
        some (.stdVecVal lo) := by
      simp [envLookup, show ("out" : String) ≠ "a" by decide]
    have hlenV : evalExpr (.stdVecLen "a")
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 (a0 :: ys).length)) :=
      evalExpr_stdVecLen_some _ _ _ ha₂
    have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
    have hlenN : (BitVec.ofNat 64 (a0 :: ys).length).toNat =
        (a0 :: ys).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hla64
    have hnn : BitVec.ofNat 64 (a0 :: ys).length ≠
        BitVec.ofNat 64 0 := by
      intro hcon
      have h0 := congrArg BitVec.toNat hcon
      rw [hlenN] at h0
      simp at h0
    have hbeq : (BitVec.ofNat 64 (a0 :: ys).length ==
        BitVec.ofNat 64 0) = false :=
      beq_eq_false_iff_ne.mpr hnn
    have hguardV : evalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.b false) := by
      have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        (BitVec.ofNat 64 (a0 :: ys).length)
        (BitVec.ofNat 64 0) hlenV hlitV
      rwa [hbeq] at h
    have hguardM : memEvalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)] = .ok (.b false) := by
      have hmemLen : memLoad
          ⟨2, [(1, ⟨1, true,
            (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
            (0, ⟨0, true,
            (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 1 0 =
          .ok (BitVec.ofNat 32 (a0 :: ys).length) := by
        have hmem_a : memFind
            ⟨2, [(1, ⟨1, true,
              (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
              (0, ⟨0, true,
              (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 =
            some ⟨1, true,
              (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩ :=
          memFind_cons_hit _ _ _ _ _
        exact memLoad_cellsAt _ 1 1 0 _ _ hmem_a (by simp)
      have hag := memEvalExpr_ueq_agree (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)]
        (memEvalExpr_stdVecLen_hit "a" _ _ _ _ _ _ (by simp [layoutLookup])
          (by simp [envLookup]) hmemLen)
        (memEvalExpr_lit _ _ _ _)
      rw [hag]; exact hguardV
    have hifF := memEvalProgStmt_if_false vecUniqueCopyProg F
      (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
      [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] hguardM
    have hskipM : memEvalProgStmt vecUniqueCopyProg F .skip
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)] =
        .ok (([("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)],
          ⟨2, [(1, ⟨1, true,
            (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
            (0, ⟨0, true,
            (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩,
          [("a", 1, 1), ("out", 0, 0)]), .fellThrough) := by
      cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
        memEvalStmtZero, memEvalStmtWith]
    have hfallM := hifF.trans hskipM
    have hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y := by
      intro p hp
      exact ⟨lo[p], List.getElem?_eq_getElem hp⟩
    obtain ⟨ρs, ms, hseed, has, houts, hmems, hmem_as⟩ :=
      memUniqueCopySeed_hit vecUniqueCopyProg F
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)]
        (a0 :: ys) lo a0 o0 1 0 1 0
        (BitVec.ofNat 32 (a0 :: ys).length)
        (BitVec.ofNat 32 lo.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        (memFind_cons_hit _ _ _ _ _)
        (by
          have hne01 : (0 : Nat) ≠ 1 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne01]
          exact memFind_cons_hit _ _ _ _ _)
        rfl rfl (by decide) hlo64 ha₂ hout₂
        (by simpa using ha0) ho0
    have hlitM : memEvalExpr
        (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs ms [("a", 1, 1), ("out", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρs :=
      memEvalExpr_lit _ _ _ _
    have hlitW : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs = .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletW := memRevLet vecUniqueCopyProg F "w" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1))) ρs ms
      [("a", 1, 1), ("out", 0, 0)] (.u64 (BitVec.ofNat 64 1))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitM hlitW
    have hlitRM : memEvalExpr
        (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) ms
        [("a", 1, 1), ("out", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
          (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) :=
      memEvalExpr_lit _ _ _ _
    have hlitR : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletR := memRevLet vecUniqueCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1)))
      (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) ms
      [("a", 1, 1), ("out", 0, 0)] (.u64 (BitVec.ofNat 64 1))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitRM hlitR
    have h1N : (BitVec.ofNat 64 1).toNat = 1 := by decide
    have ha₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "a" =
        some (.stdVecVal (a0 :: ys)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "w" by decide)]
      have h := has
      simpa [envExtend, envLookup] using h
    have hout₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "out" =
        some (.stdVecVal (lo.set 0 a0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "w" by decide)]
      have h := houts
      simpa [envExtend, envLookup] using h
    have hr₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "r" =
        some (.u64 (BitVec.ofNat 64 1)) :=
      envExtend_hit _ _ _
    have hw₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "w" =
        some (.u64 (BitVec.ofNat 64 1)) := by
      rw [envExtend_miss _ _ _ _
        (show ("w" : String) ≠ "r" by decide)]
      exact envExtend_hit _ _ _
    have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
        ∃ y, ((lo.set 0 a0)[p]? = some y) := by
      intro p hp
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hplen : p < lo.length := by omega
      obtain ⟨z, hz⟩ := hreadLo₀ p hplen
      by_cases hpw : p = 0
      · rw [hpw]
        exact ⟨a0, List.getElem?_set_self h0lt⟩
      · exact ⟨z, by
          rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
          exact hz⟩
    have hpre₁ : (lo.set 0 a0).take 1
        = dedupAdj ((a0 :: ys).take 1) := by
      rw [show (1 : Nat) = 0 + 1 from rfl,
        take_set_succ_self lo 0 a0 h0lt]
      simp [dedupAdj]
    have hwlo₁ : 1 ≤ (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      omega
    have hcapS : (dedupAdj (a0 :: ys)).length ≤
        (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      rw [hlenS]; exact hcap
    obtain ⟨ρ', m', hloop, ha', hout', ⟨rB', hrB', hrN'⟩,
        ⟨wB', hwB', hwN'⟩, hmem', hmem_a'⟩ :=
      memUniqueCopyLoop_ok vecUniqueCopyProg F ((a0 :: ys).length)
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1)))
        ms [("a", 1, 1), ("out", 0, 0)]
        (a0 :: ys) (lo.set 0 a0) 1 1
        (BitVec.ofNat 64 1) (BitVec.ofNat 64 1)
        lo' (a0 :: ys).length w'
        1 0 1 0
        (BitVec.ofNat 32 (a0 :: ys).length)
        (BitVec.ofNat 32 lo.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        hmem_as hmems rfl (by rw [List.length_set]) (by decide)
        h1N h1N hla64
        (by simp [List.length_set]; exact hlo64)
        ha₁ hout₁ hr₁ hw₁
        hlen1 (Nat.le_refl _) (Nat.le_refl _)
        hwlo₁ hpre₁
        (by omega) (by omega)
        hread hreadLo₁ hfwd
    have hwEq : wB' = BitVec.ofNat 64 w' := by
      have hb := uniqueCopyFwd_le (a0 :: ys) (lo.set 0 a0)
        ((a0 :: ys).length) 1 1 w' lo' hlen1 (Nat.le_refl _)
        (Nat.le_refl _) (Nat.sub_le _ _) hread hreadLo₁ hpre₁
        (by simp [List.length_set]; omega) hcapS hfwd
      apply BitVec.eq_of_toNat_eq
      rw [hwN', BitVec.toNat_ofNat]
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hw'lt : w' < 2 ^ 64 := by
        have hlo64' : (lo.set 0 a0).length < 2 ^ 64 := by
          rw [hlenS]; exact hlo64
        omega
      exact (Nat.mod_eq_of_lt hw'lt).symm
    have hevW' : memEvalExpr (.var "w") ρ' m'
        [("a", 1, 1), ("out", 0, 0)] =
        .ok (.u64 (BitVec.ofNat 64 w')) := by
      rw [← hwEq]
      exact (memEvalExpr_var _ _ _ _).trans
        (evalExpr_var_hit _ _ _ hwB')
    have hretM := memEvalProgStmt_return vecUniqueCopyProg F
      (.var "w") ρ' m' [("a", 1, 1), ("out", 0, 0)]
      (.u64 (BitVec.ofNat 64 w')) hevW'
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hfallM,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hseed,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletR,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloop,
      hretM]

/-- Memory entry, err leg: the prelude binds, the loop hits
    the short `out` and fails loud. -/
theorem memEvalProgFunc_vecUniqueCopy_err (F : Nat)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y)
    (ha0 : la[0]? = some a0) (ho0 : lo[0]? = some o0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0) la.length 1 1 =
      .error .AssertFail) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail := by
  have hbind := bindMemArgs_vecUniqueCopy la lo
  have hbody : vecUniqueCopyFunc.body =
      (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
        (.seq vecUniqueCopySeed
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
            (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
              (.seq vecUniqueCopyLoop
                (.return_ (.var "w"))))))) := rfl
  cases hla : la with
  | nil =>
    subst hla
    simp at ha0
  | cons b0 ys =>
    subst hla
    have hab : a0 = b0 := by
      have hb0 : (b0 :: ys)[0]? = some b0 := by simp
      exact Option.some.inj (ha0.symm.trans hb0)
    subst b0
    have hlen1 : 1 ≤ (a0 :: ys).length := by simp
    have h0lt : 0 < lo.length := transformRead_lt lo 0 o0 ho0
    have ha₂ : envLookup [("a", .stdVecVal (a0 :: ys)),
        ("out", .stdVecVal lo)] "a" =
        some (.stdVecVal (a0 :: ys)) := by simp [envLookup]
    have hout₂ : envLookup [("a", .stdVecVal (a0 :: ys)),
        ("out", .stdVecVal lo)] "out" =
        some (.stdVecVal lo) := by
      simp [envLookup, show ("out" : String) ≠ "a" by decide]
    have hlenV : evalExpr (.stdVecLen "a")
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 (a0 :: ys).length)) :=
      evalExpr_stdVecLen_some _ _ _ ha₂
    have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
    have hlenN : (BitVec.ofNat 64 (a0 :: ys).length).toNat =
        (a0 :: ys).length := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hla64
    have hnn : BitVec.ofNat 64 (a0 :: ys).length ≠
        BitVec.ofNat 64 0 := by
      intro hcon
      have h0 := congrArg BitVec.toNat hcon
      rw [hlenN] at h0
      simp at h0
    have hbeq : (BitVec.ofNat 64 (a0 :: ys).length ==
        BitVec.ofNat 64 0) = false :=
      beq_eq_false_iff_ne.mpr hnn
    have hguardV : evalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)] =
        .ok (.b false) := by
      have h := evalExpr_ueq_u64_vars (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        (BitVec.ofNat 64 (a0 :: ys).length)
        (BitVec.ofNat 64 0) hlenV hlitV
      rwa [hbeq] at h
    have hguardM : memEvalExpr (.ueq (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0))))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)] = .ok (.b false) := by
      have hmemLen : memLoad
          ⟨2, [(1, ⟨1, true,
            (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
            (0, ⟨0, true,
            (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 1 0 =
          .ok (BitVec.ofNat 32 (a0 :: ys).length) := by
        have hmem_a : memFind
            ⟨2, [(1, ⟨1, true,
              (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
              (0, ⟨0, true,
              (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 =
            some ⟨1, true,
              (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩ :=
          memFind_cons_hit _ _ _ _ _
        exact memLoad_cellsAt _ 1 1 0 _ _ hmem_a (by simp)
      have hag := memEvalExpr_ueq_agree (.stdVecLen "a")
        (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)]
        (memEvalExpr_stdVecLen_hit "a" _ _ _ _ _ _ (by simp [layoutLookup])
          (by simp [envLookup]) hmemLen)
        (memEvalExpr_lit _ _ _ _)
      rw [hag]; exact hguardV
    have hifF := memEvalProgStmt_if_false vecUniqueCopyProg F
      (.ueq (.stdVecLen "a") (.lit (.u64 (BitVec.ofNat 64 0))))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0)))) .skip
      [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
      ⟨2, [(1, ⟨1, true,
        (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 1, 1), ("out", 0, 0)] hguardM
    have hskipM : memEvalProgStmt vecUniqueCopyProg F .skip
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)] =
        .ok (([("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)],
          ⟨2, [(1, ⟨1, true,
            (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
            (0, ⟨0, true,
            (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩,
          [("a", 1, 1), ("out", 0, 0)]), .fellThrough) := by
      cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
        memEvalStmtZero, memEvalStmtWith]
    have hfallM := hifF.trans hskipM
    have hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y := by
      intro p hp
      exact ⟨lo[p], List.getElem?_eq_getElem hp⟩
    obtain ⟨ρs, ms, hseed, has, houts, hmems, hmem_as⟩ :=
      memUniqueCopySeed_hit vecUniqueCopyProg F
        [("a", .stdVecVal (a0 :: ys)), ("out", .stdVecVal lo)]
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 (a0 :: ys).length) :: (a0 :: ys)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
        [("a", 1, 1), ("out", 0, 0)]
        (a0 :: ys) lo a0 o0 1 0 1 0
        (BitVec.ofNat 32 (a0 :: ys).length)
        (BitVec.ofNat 32 lo.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        (memFind_cons_hit _ _ _ _ _)
        (by
          have hne01 : (0 : Nat) ≠ 1 := by decide
          rw [memFind_cons_miss _ _ _ _ _ _ hne01]
          exact memFind_cons_hit _ _ _ _ _)
        rfl rfl (by decide) hlo64 ha₂ hout₂
        (by simpa using ha0) ho0
    have hlitM : memEvalExpr
        (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs ms [("a", 1, 1), ("out", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρs :=
      memEvalExpr_lit _ _ _ _
    have hlitW : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        ρs = .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletW := memRevLet vecUniqueCopyProg F "w" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1))) ρs ms
      [("a", 1, 1), ("out", 0, 0)] (.u64 (BitVec.ofNat 64 1))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitM hlitW
    have hlitRM : memEvalExpr
        (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) ms
        [("a", 1, 1), ("out", 0, 0)] =
        evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
          (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) :=
      memEvalExpr_lit _ _ _ _
    have hlitR : evalExpr (.lit (.u64 (BitVec.ofNat 64 1)))
        (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) =
        .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
    have hletR := memRevLet vecUniqueCopyProg F "r" (.u 64)
      (.lit (.u64 (BitVec.ofNat 64 1)))
      (envExtend ρs "w" (.u64 (BitVec.ofNat 64 1))) ms
      [("a", 1, 1), ("out", 0, 0)] (.u64 (BitVec.ofNat 64 1))
      (by intro se h; cases h) (by intro se h; cases h)
      (by intro ce h; cases h) (by intro h; cases h) hlitRM hlitR
    have h1N : (BitVec.ofNat 64 1).toNat = 1 := by decide
    have ha₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "a" =
        some (.stdVecVal (a0 :: ys)) := by
      rw [envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("a" : String) ≠ "w" by decide)]
      have h := has
      simpa [envExtend, envLookup] using h
    have hout₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "out" =
        some (.stdVecVal (lo.set 0 a0)) := by
      rw [envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "r" by decide),
        envExtend_miss _ _ _ _
        (show ("out" : String) ≠ "w" by decide)]
      have h := houts
      simpa [envExtend, envLookup] using h
    have hr₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "r" =
        some (.u64 (BitVec.ofNat 64 1)) :=
      envExtend_hit _ _ _
    have hw₁ : envLookup (envExtend (envExtend ρs
        "w" (.u64 (BitVec.ofNat 64 1)))
        "r" (.u64 (BitVec.ofNat 64 1))) "w" =
        some (.u64 (BitVec.ofNat 64 1)) := by
      rw [envExtend_miss _ _ _ _
        (show ("w" : String) ≠ "r" by decide)]
      exact envExtend_hit _ _ _
    have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
        ∃ y, ((lo.set 0 a0)[p]? = some y) := by
      intro p hp
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hplen : p < lo.length := by omega
      obtain ⟨z, hz⟩ := hreadLo₀ p hplen
      by_cases hpw : p = 0
      · rw [hpw]
        exact ⟨a0, List.getElem?_set_self h0lt⟩
      · exact ⟨z, by
          rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
          exact hz⟩
    have hloop : memEvalProgStmt vecUniqueCopyProg F vecUniqueCopyLoop
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1))) ms
        [("a", 1, 1), ("out", 0, 0)] =
        .error .AssertFail :=
      memUniqueCopyLoop_err vecUniqueCopyProg F ((a0 :: ys).length)
        (envExtend (envExtend ρs
          "w" (.u64 (BitVec.ofNat 64 1)))
          "r" (.u64 (BitVec.ofNat 64 1)))
        ms [("a", 1, 1), ("out", 0, 0)]
        (a0 :: ys) (lo.set 0 a0) 1 1
        (BitVec.ofNat 64 1) (BitVec.ofNat 64 1)
        1 0 1 0
        (BitVec.ofNat 32 (a0 :: ys).length)
        (BitVec.ofNat 32 lo.length)
        (by simp [layoutLookup]) (by simp [layoutLookup])
        hmem_as hmems
        rfl (by rw [List.length_set]) (by decide)
        h1N h1N hla64
        (by simp [List.length_set]; exact hlo64)
        ha₁ hout₁ hr₁ hw₁
        (by simp) (Nat.le_refl _)
        (by simp [List.length_set]; omega)
        (by omega) (by omega)
        hread hreadLo₁ hfwd
    simp only [memEvalProgFunc, hbind, hbody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hfallM,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hseed,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletR,
      memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hloop]

/-- Transfer for `vec_unique_copy`, ok leg: memory evaluation
    agrees with value evaluation (the record fits). -/
theorem memTransferProg_vecUniqueCopy_ok (F : Nat)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (w' : Nat) (lo' : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hcap : (dedupAdj la).length ≤ lo.length)
    (ha0 : la[0]? = some a0)
    (ho0 : lo[0]? = some o0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0) la.length 1 1 =
      .ok (la.length, w', lo'))
    (_h : oracleNoalias vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo]) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
        [.stdVecVal la, .stdVecVal lo] := by
  rw [memEvalProgFunc_vecUniqueCopy_ok F la lo a0 o0 w' lo'
    hla64 hlo64 hF hread hcap ha0 ho0 hfwd,
    evalProgFunc_vecUniqueCopy_ok F la lo a0 w' lo'
    hla64 hlo64 hF hread hcap ha0 hfwd]

/-- Transfer for `vec_unique_copy`, err leg: both sides fail
    loud on a short record. -/
theorem memTransferProg_vecUniqueCopy_err (F : Nat)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hread : ∀ p, p < la.length → ∃ y, la[p]? = some y)
    (hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y)
    (ha0 : la[0]? = some a0) (ho0 : lo[0]? = some o0)
    (hfwd : uniqueCopyFwd la (lo.set 0 a0) la.length 1 1 =
      .error .AssertFail)
    (_h : oracleNoalias vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo]) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      evalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
        [.stdVecVal la, .stdVecVal lo] := by
  rw [memEvalProgFunc_vecUniqueCopy_err F la lo a0 o0
    hla64 hlo64 hF hread hreadLo₀ ha0 ho0 hfwd,
    evalProgFunc_vecUniqueCopy_err F la lo a0 o0
    hla64 hlo64 hF hread hreadLo₀ ha0 ho0 hfwd]

/-- Closing caller-record squeeze contract, ok leg: when the
    squeeze fits, the forward returns the squeeze count over
    the squeeze prefix, record length unchanged. -/
theorem evalProgFunc_vecUniqueCopy_spec_ok (F : Nat)
    (la lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hcap : (dedupAdj la).length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
        [.stdVecVal la, .stdVecVal lo] =
        .ok (.u64 (BitVec.ofNat 64 w')) ∧
      lo'.take w' = dedupAdj la ∧
      w' = (dedupAdj la).length ∧
      lo'.length = lo.length := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  cases hla : la with
  | nil =>
    subst hla
    refine ⟨0, lo, memEvalProgFunc_vecUniqueCopy_nil F lo, ?_, rfl, rfl⟩
    simp [dedupAdj]
  | cons a0 xs =>
    subst hla
    have hlen1 : 1 ≤ (a0 :: xs).length := by simp
    have hcap1 : 0 < lo.length := by
      have hnn := dedupAdj_nonempty (show (a0 :: xs) ≠ [] by simp)
      have hpos : 0 < (dedupAdj (a0 :: xs)).length :=
        List.length_pos_iff.mpr hnn
      omega
    have h0lt : 0 < lo.length := hcap1
    have ha0 : (a0 :: xs)[0]? = some a0 := by simp
    have ho0 : lo[0]? = some lo[0] :=
      List.getElem?_eq_getElem h0lt
    have hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y := by
      intro p hp
      exact ⟨lo[p], List.getElem?_eq_getElem hp⟩
    have hpre₁ : (lo.set 0 a0).take 1
        = dedupAdj ((a0 :: xs).take 1) := by
      rw [show (1 : Nat) = 0 + 1 from rfl,
        take_set_succ_self lo 0 a0 h0lt]
      simp [dedupAdj]
    have hwlo₁ : 1 ≤ (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      omega
    have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
        ∃ y, ((lo.set 0 a0)[p]? = some y) := by
      intro p hp
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      have hplen : p < lo.length := by omega
      obtain ⟨z, hz⟩ := hreadLo₀ p hplen
      by_cases hpw : p = 0
      · rw [hpw]
        exact ⟨a0, List.getElem?_set_self h0lt⟩
      · exact ⟨z, by
          rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
          exact hz⟩
    have hcapS : (dedupAdj (a0 :: xs)).length ≤
        (lo.set 0 a0).length := by
      have hlenS : (lo.set 0 a0).length = lo.length := by
        simp [List.length_set]
      rw [hlenS]; exact hcap
    obtain ⟨w', lo', hfwd⟩ := uniqueCopyFwd_ok (a0 :: xs)
      (lo.set 0 a0) ((a0 :: xs).length) 1 1 hlen1
      (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _)
      hread hreadLo₁ hpre₁
      (by simp [List.length_set]; omega) hcapS
    obtain ⟨hpref, hleW, hlen'⟩ := uniqueCopyFwd_prefix
      (a0 :: xs) lo ((a0 :: xs).length) 1 1 w' (lo.set 0 a0) lo'
      hlen1 (Nat.le_refl _) (Nat.le_refl _)
      (Nat.sub_le _ _) (by simp [List.length_set])
      hread hreadLo₁ hpre₁
      (by simp [List.length_set]; omega) hcap
      (fun j hj =>
        List.getElem?_set_ne (show (0 : Nat) ≠ j by omega))
      hfwd
    have hb := uniqueCopyFwd_le (a0 :: xs) (lo.set 0 a0)
      ((a0 :: xs).length) 1 1 w' lo' hlen1
      (Nat.le_refl _) (Nat.le_refl _) (Nat.sub_le _ _)
      hread hreadLo₁ hpre₁
      (by simp [List.length_set]; omega) hcapS hfwd
    have hlenS : (lo.set 0 a0).length = lo.length := by
      simp [List.length_set]
    have hwlen : w' = (dedupAdj (a0 :: xs)).length :=
      squeeze_length_eq lo' _ w' hpref (by omega)
    have heval := evalProgFunc_vecUniqueCopy_ok F (a0 :: xs) lo
      a0 w' lo' hla64 hlo64 hF hread hcap ha0 hfwd
    have htrans := memTransferProg_vecUniqueCopy_ok F (a0 :: xs) lo
      a0 lo[0] w' lo' hla64 hlo64 hF hread hcap ha0 ho0 hfwd
      (oracleNoalias_vecUniqueCopy _ _)
    rw [htrans]
    exact ⟨w', lo', heval, hpref, hwlen, hlen'⟩

/-- Closing caller-record squeeze contract, err leg: a short
    record fails loud on both layers. -/
theorem evalProgFunc_vecUniqueCopy_spec_err (F : Nat)
    (la lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hmore : lo.length < (dedupAdj la).length) :
    memEvalProgFunc vecUniqueCopyProg F vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  cases hla : la with
  | nil =>
    subst hla
    simp [dedupAdj] at hmore
  | cons a0 xs =>
    subst hla
    have hlen1 : 1 ≤ (a0 :: xs).length := by simp
    have ha0 : (a0 :: xs)[0]? = some a0 := by simp
    by_cases hlo0 : lo = []
    · subst hlo0
      have hseedV := evalProgFunc_vecUniqueCopy_seedShort F
        (a0 :: xs) [] a0 hla64 (by simp) hread ha0 rfl
      have hseedM := memEvalProgFunc_vecUniqueCopy_seedShort F
        (a0 :: xs) [] a0 hla64 (by simp) hread ha0 rfl
      exact hseedM
    · have hne : lo ≠ [] := hlo0
      have h0lt : 0 < lo.length := List.length_pos_iff.mpr hne
      obtain ⟨o0, ho0⟩ : ∃ z, lo[0]? = some z :=
        ⟨lo[0], List.getElem?_eq_getElem h0lt⟩
      have hreadLo₀ : ∀ p, p < lo.length → ∃ y, lo[p]? = some y := by
        intro p hp
        exact ⟨lo[p], List.getElem?_eq_getElem hp⟩
      have hpre₁ : (lo.set 0 a0).take 1
          = dedupAdj ((a0 :: xs).take 1) := by
        rw [show (1 : Nat) = 0 + 1 from rfl,
          take_set_succ_self lo 0 a0 h0lt]
        simp [dedupAdj]
      have hwlo₁ : 1 ≤ (lo.set 0 a0).length := by
        have hlenS : (lo.set 0 a0).length = lo.length := by
          simp [List.length_set]
        omega
      have hreadLo₁ : ∀ p, p < (lo.set 0 a0).length →
          ∃ y, ((lo.set 0 a0)[p]? = some y) := by
        intro p hp
        have hlenS : (lo.set 0 a0).length = lo.length := by
          simp [List.length_set]
        have hplen : p < lo.length := by omega
        obtain ⟨z, hz⟩ := hreadLo₀ p hplen
        by_cases hpw : p = 0
        · rw [hpw]
          exact ⟨a0, List.getElem?_set_self h0lt⟩
        · exact ⟨z, by
            rw [List.getElem?_set_ne (by omega : (0 : Nat) ≠ p)]
            exact hz⟩
      have hmore' : (lo.set 0 a0).length < (dedupAdj (a0 :: xs)).length := by
        have hlenS : (lo.set 0 a0).length = lo.length := by
          simp [List.length_set]
        rw [hlenS]; exact hmore
      have hfwd := uniqueCopyFwd_err_of_overflow (a0 :: xs)
        (lo.set 0 a0) hlen1 hread hreadLo₁ hpre₁ hwlo₁ hmore'
      have herrV := evalProgFunc_vecUniqueCopy_err F (a0 :: xs) lo
        a0 o0 hla64 hlo64 hF hread hreadLo₀ ha0 ho0 hfwd
      have herrM := memEvalProgFunc_vecUniqueCopy_err F (a0 :: xs) lo
        a0 o0 hla64 hlo64 hF hread hreadLo₀ ha0 ho0 hfwd
      exact herrM

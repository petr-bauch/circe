/-
Circe.Transfer.VecUnion — mem transfer for sorted-range union
(`vec_union`, the `std::set_union` idiom; P2-M14).

Mem-level mirrors of the eval-level body equations in
`Circe.Emit.VecUnion`: inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit` (length-word-skipping loads), the `tif`
guard through `memEvalExpr_tif_true/false` over two `ult` agreements,
the write store through `memRevVecSet`, and cursor bumps through
`memRevAssign`. The three blocks (two `sharedBorrow` inputs + one
`mutBorrow` record) pin reified snapshots; the loop re-inducts over
`(ρ, m, π)` with the forward equation threading (two fuels: program
fuel and forward fuel) plus the capacity invariant. Entries close
against the forward contract; the closing spec ties the `u64`
survivor count to the independent sorted-merge oracle
(`unionOracle` in `Circe.Specs`: min-count multiplicity).
-/
/- Part: entries + transfer + closing spec (split from `Circe.Transfer.VecUnion`, line budget;
`Circe.Transfer.VecUnion` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUnion
import Circe.Specs
import Circe.Transfer.VecUnion.Bind
import Circe.Transfer.VecUnion.Loop

/-! ## Value entry -/

/-- Value entry: three cursor binders, the main scan, the two
    survivor drains, and the `w` count return. -/
theorem evalProgFunc_vecUnion_ok (F : Nat)
    (la lb lo : List (BitVec 32))
    (i j w : Nat) (lo₁ : List (BitVec 32))
    (i₂ w₂ : Nat) (lo₂ : List (BitVec 32))
    (j₃ w₃ : Nat) (lo₃ : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x)
    (hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hcap0 : la.length + lb.length ≤ lo.length)
    (hfwdM : unionMainFwd la lb lo (la.length + lb.length + 1) 0 0 0 =
      .ok (i, j, w, lo₁))
    (hfwdA : unionDrainAFwd la lo₁ (la.length - i) i w =
      .ok (i₂, w₂, lo₂))
    (hfwdB : unionDrainBFwd lb lo₂ (lb.length - j) j w₂ =
      .ok (j₃, w₃, lo₃)) :
    evalProgFunc vecUnionProg F vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w₃)) := by
  have hbind : bindArgs vecUnionFunc.args
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      some [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] := rfl
  have hbody : vecUnionFunc.body =
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq vecUnionMain
              (.seq vecUnionDrainA
                (.seq vecUnionDrainB
                  (.return_ (.var "w")))))))) := rfl
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletI := revLet vecUnionProg F "i" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)]
    (.u64 (BitVec.ofNat 64 0)) hlitV
  have hlitVJ : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletJ := revLet vecUnionProg F "j" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
    (.u64 (BitVec.ofNat 64 0)) hlitVJ
  have hlitVW : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletW := revLet vecUnionProg F "w" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
      "j" (.u64 (BitVec.ofNat 64 0)))
    (.u64 (BitVec.ofNat 64 0)) hlitVW
  have henv : envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0)) =
      mkUnionEnv la lb lo (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) := rfl
  have hv0N : (BitVec.ofNat 64 0).toNat = 0 := by
    rw [BitVec.toNat_ofNat]
  have ha₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "a" =
      some (.stdVecVal la) := by
    rw [henv]; exact mkUnionEnv_a _ _ _ _ _ _
  have hb₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "b" =
      some (.stdVecVal lb) := by
    rw [henv]; exact mkUnionEnv_b _ _ _ _ _ _
  have hout₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "out" =
      some (.stdVecVal lo) := by
    rw [henv]; exact mkUnionEnv_out _ _ _ _ _ _
  have hi₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "i" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_i _ _ _ _ _ _
  have hj₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "j" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_j _ _ _ _ _ _
  have hw₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "w" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_w _ _ _ _ _ _
  have hcap : 0 + (la.length - 0) + (lb.length - 0) ≤ lo.length := by
    simpa using hcap0
  obtain ⟨ρ', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
      ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI⟩ :=
    valUnionMainLoop_ok vecUnionProg F (la.length + lb.length + 1)
      (envExtend (envExtend (envExtend
        [("a", .stdVecVal la), ("b", .stdVecVal lb),
          ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
          "j" (.u64 (BitVec.ofNat 64 0)))
          "w" (.u64 (BitVec.ofNat 64 0)))
      la lb lo 0 0 0
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
      i j w lo₁ hv0N hv0N hv0N hla64 hlb64 hlo64
      ha₃ hb₃ hout₃ hi₃ hj₃ hw₃ (Nat.zero_le _) (Nat.zero_le _)
      (by omega) (by omega) hcap hreadA hreadB hreadO hfwdM
  have hlen₁ : lo₁.length = lo.length :=
    unionMainFwd_length _ _ _ _ _ _ _ _ _ _ _ hfwdM
  have hlo64' : lo₁.length < 2 ^ 64 := by rw [hlen₁]; exact hlo64
  obtain ⟨hi_le, hj_le, hw_le, hlenM⟩ :=
    unionMainFwd_le la lb (la.length + lb.length + 1) 0 0 0 lo i j w
      lo₁ (by omega) (by omega) hcap hfwdM
  have hcapA0 : w + (la.length - i) ≤ lo₁.length := by omega
  obtain ⟨ρ₁, hloopA, haA, hbA, houtA, ⟨iB₁, hiB₁, hiN₁⟩,
      ⟨wB₁, hwB₁, hwN₁⟩, hcapA, hmonoA, hcntA, hjA⟩ :=
    valUnionDrainALoop_ok vecUnionProg F (la.length - i)
      ρ' la lb lo₁ i w iB' wB' jB' i₂ w₂ lo₂
      hiN' hwN' hla64 hlo64' ha' hb' hout' hiB' hwB' hjB'
      (by omega) (by omega) (by omega) hcapA0 hreadA
      (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩) hfwdA
  have hlen₂ : lo₂.length = lo₁.length :=
    unionDrainAFwd_length _ _ _ _ _ _ _ _ hfwdA
  have hlo64'' : lo₂.length < 2 ^ 64 := by rw [hlen₂]; exact hlo64'
  have hexhA := unionDrainAFwd_exhausted la lo₁ (la.length - i) i w
    i₂ w₂ lo₂ hi_le (by omega) hfwdA
  have hcntA' : w + (la.length - i) = w₂ := by
    have h := hcntA
    rw [hexhA] at h
    exact h
  have hcapB0 : w₂ + (lb.length - j) ≤ lo₂.length := by omega
  obtain ⟨ρ₂, hloopB, haB, hbB, houtB, ⟨jB₂, hjB₂, hjN₂⟩,
      ⟨wB₂, hwB₂, hwN₂⟩, hcapB, hmonoB, hcntB⟩ :=
    valUnionDrainBLoop_ok vecUnionProg F (lb.length - j)
      ρ₁ la lb lo₂ j w₂ jB' wB₁ j₃ w₃ lo₃
      hjN' hwN₁ hlb64 hlo64'' haA hbA houtA hjA hwB₁
      (by omega) (by omega) (by omega) hcapB0 hreadB
      (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩) hfwdB
  have hlen₃ : lo₃.length = lo₂.length :=
    unionDrainBFwd_length _ _ _ _ _ _ _ _ hfwdB
  have hw₃lt : w₃ < 2 ^ 64 := by omega
  have hwB₂eq : wB₂ = BitVec.ofNat 64 w₃ := by
    apply BitVec.eq_of_toNat_eq
    rw [hwN₂, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hw₃lt).symm
  have hevW₃ : evalExpr (.var "w") ρ₂ =
      .ok (.u64 (BitVec.ofNat 64 w₃)) := by
    rw [← hwB₂eq]; exact evalExpr_var_hit _ _ _ hwB₂
  have hret := evalProgStmt_return vecUnionProg F (.var "w") ρ₂
    (.u64 (BitVec.ofNat 64 w₃)) hevW₃
  simp only [evalProgFunc, hbind, hbody]
  rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletI,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletJ,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletW,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hloop,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hloopA,
    evalProgStmt_seq_fallthrough _ _ _ _ _ _ hloopB,
    hret]



/-! ## Memory entry -/

/-- Memory entry: same prelude on the three pinned blocks, the
    memory loop, and the `w` return. -/
theorem memEvalProgFunc_vecUnion_ok (F : Nat)
    (la lb lo : List (BitVec 32))
    (i j w : Nat) (lo₁ : List (BitVec 32))
    (i₂ w₂ : Nat) (lo₂ : List (BitVec 32))
    (j₃ w₃ : Nat) (lo₃ : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x)
    (hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hcap0 : la.length + lb.length ≤ lo.length)
    (hfwdM : unionMainFwd la lb lo (la.length + lb.length + 1) 0 0 0 =
      .ok (i, j, w, lo₁))
    (hfwdA : unionDrainAFwd la lo₁ (la.length - i) i w =
      .ok (i₂, w₂, lo₂))
    (hfwdB : unionDrainBFwd lb lo₂ (lb.length - j) j w₂ =
      .ok (j₃, w₃, lo₃)) :
    memEvalProgFunc vecUnionProg F vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w₃)) := by
  have hbind := bindMemArgs_vecUnion la lb lo
  have hbody : vecUnionFunc.body =
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
          (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq vecUnionMain
              (.seq vecUnionDrainA
                (.seq vecUnionDrainB
                  (.return_ (.var "w")))))))) := rfl
  have hmem_a₀ : memFind
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 2 =
      some ⟨2, true, (BitVec.ofNat 32 la.length) :: la⟩ :=
    memFind_cons_hit _ _ _ _ _
  have hmem_b₀ : memFind
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 1 =
      some ⟨1, true, (BitVec.ofNat 32 lb.length) :: lb⟩ := by
    rw [memFind_cons_miss _ _ _ _ _ _ (by decide : (1 : Nat) ≠ 2)]
    exact memFind_cons_hit _ _ _ _ _
  have hmem_o₀ : memFind
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ 0 =
      some ⟨0, true, (BitVec.ofNat 32 lo.length) :: lo⟩ := by
    rw [memFind_cons_miss _ _ _ _ _ _ (by decide : (0 : Nat) ≠ 2),
      memFind_cons_miss _ _ _ _ _ _ (by decide : (0 : Nat) ≠ 1)]
    exact memFind_cons_hit _ _ _ _ _
  have hlay_a₀ : layoutLookup [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      "a" = some (2, 2) := by simp [layoutLookup]
  have hlay_b₀ : layoutLookup [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      "b" = some (1, 1) := by simp [layoutLookup]
  have hlay_o₀ : layoutLookup [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      "out" = some (0, 0) := by simp [layoutLookup]
  have haa₀ : (2 : Nat) ≠ 0 := by decide
  have hab₀ : (1 : Nat) ≠ 0 := by decide
  have hlitM : memEvalExpr
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)]
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal la), ("b", .stdVecVal lb),
          ("out", .stdVecVal lo)] :=
    memEvalExpr_lit _ _ _ _
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletI := memRevLet vecUnionProg F "i" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)]
    ⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 la.length) :: la⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 lb.length) :: lb⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
    [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitM hlitV
  have hlitMJ : memEvalExpr
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
          ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0))) :=
    memEvalExpr_lit _ _ _ _
  have hlitVJ : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletJ := memRevLet vecUnionProg F "j" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
    ⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 la.length) :: la⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 lb.length) :: lb⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
    [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitMJ hlitVJ
  have hlitMW : memEvalExpr
      (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
          ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
          "j" (.u64 (BitVec.ofNat 64 0))) :=
    memEvalExpr_lit _ _ _ _
  have hlitVW : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0))) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletW := memRevLet vecUnionProg F "w" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (envExtend (envExtend [("a", .stdVecVal la), ("b", .stdVecVal lb),
      ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
      "j" (.u64 (BitVec.ofNat 64 0)))
    ⟨3, [(2, ⟨2, true,
      (BitVec.ofNat 32 la.length) :: la⟩),
      (1, ⟨1, true,
      (BitVec.ofNat 32 lb.length) :: lb⟩),
      (0, ⟨0, true,
      (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
    [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitMW hlitVW
  have henv : envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0)) =
      mkUnionEnv la lb lo (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) := rfl
  have hv0N : (BitVec.ofNat 64 0).toNat = 0 := by
    rw [BitVec.toNat_ofNat]
  have ha₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "a" =
      some (.stdVecVal la) := by
    rw [henv]; exact mkUnionEnv_a _ _ _ _ _ _
  have hb₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "b" =
      some (.stdVecVal lb) := by
    rw [henv]; exact mkUnionEnv_b _ _ _ _ _ _
  have hout₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "out" =
      some (.stdVecVal lo) := by
    rw [henv]; exact mkUnionEnv_out _ _ _ _ _ _
  have hi₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "i" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_i _ _ _ _ _ _
  have hj₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "j" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_j _ _ _ _ _ _
  have hw₃ : envLookup (envExtend (envExtend (envExtend
      [("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
        "j" (.u64 (BitVec.ofNat 64 0)))
        "w" (.u64 (BitVec.ofNat 64 0))) "w" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkUnionEnv_w _ _ _ _ _ _
  have hcap : 0 + (la.length - 0) + (lb.length - 0) ≤ lo.length := by
    simpa using hcap0
  obtain ⟨ρ', m', hloop, ha', hb', hout', ⟨iB', hiB', hiN'⟩,
      ⟨jB', hjB', hjN'⟩, ⟨wB', hwB', hwN'⟩, hcapI,
      hmem_a', hmem_b', hmem_o'⟩ :=
    memUnionMainLoop_ok vecUnionProg F (la.length + lb.length + 1)
      (envExtend (envExtend (envExtend
        [("a", .stdVecVal la), ("b", .stdVecVal lb),
          ("out", .stdVecVal lo)] "i" (.u64 (BitVec.ofNat 64 0)))
          "j" (.u64 (BitVec.ofNat 64 0)))
          "w" (.u64 (BitVec.ofNat 64 0)))
      ⟨3, [(2, ⟨2, true,
        (BitVec.ofNat 32 la.length) :: la⟩),
        (1, ⟨1, true,
        (BitVec.ofNat 32 lb.length) :: lb⟩),
        (0, ⟨0, true,
        (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩
      [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      la lb lo 0 0 0
      (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
      i j w lo₁ 2 1 0 2 1 0
      (BitVec.ofNat 32 la.length) (BitVec.ofNat 32 lb.length)
      (BitVec.ofNat 32 lo.length)
      (hlay_a := hlay_a₀) (hlay_b := hlay_b₀) (hlay_o := hlay_o₀)
      (hmem_a := hmem_a₀) (hmem_b := hmem_b₀) (hmem_o := hmem_o₀)
      (hna := rfl) (hnb := rfl) (hno := rfl)
      (haa := haa₀) (hab := hab₀)
      (hiN := hv0N) (hjN := hv0N) (hwN := hv0N)
      (hla64 := hla64) (hlb64 := hlb64) (hlo64 := hlo64)
      (ha := ha₃) (hb := hb₃) (hout := hout₃)
      (hi := hi₃) (hj := hj₃) (hw := hw₃)
      (hile := Nat.zero_le _) (hjle := Nat.zero_le _)
      (hF := by omega) (hG := by omega) (hcap := hcap)
      (hreadA := hreadA) (hreadB := hreadB) (hreadO := hreadO)
      (hfwd := hfwdM)
  have hlen₁ : lo₁.length = lo.length :=
    unionMainFwd_length _ _ _ _ _ _ _ _ _ _ _ hfwdM
  have hlo64' : lo₁.length < 2 ^ 64 := by rw [hlen₁]; exact hlo64
  obtain ⟨hi_le, hj_le, hw_le, hlenM⟩ :=
    unionMainFwd_le la lb (la.length + lb.length + 1) 0 0 0 lo i j w
      lo₁ (by omega) (by omega) hcap hfwdM
  have hcapA0 : w + (la.length - i) ≤ lo₁.length := by omega
  have hno₁ : BitVec.ofNat 32 lo.length =
      BitVec.ofNat 32 lo₁.length := by rw [hlen₁]
  obtain ⟨ρ₁, m₁, hloopA, haA, hbA, houtA, ⟨iB₁, hiB₁, hiN₁⟩,
      ⟨wB₁, hwB₁, hwN₁⟩, hcapA, hmonoA, hcntA, hjA,
      hmem_aA, hmem_bA, hmem_oA⟩ :=
    memUnionDrainALoop_ok vecUnionProg F (la.length - i)
      ρ' m' [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      la lb lo₁ i w iB' wB' jB' i₂ w₂ lo₂
      2 1 0 2 1 0
      (BitVec.ofNat 32 la.length) (BitVec.ofNat 32 lb.length)
      (BitVec.ofNat 32 lo.length)
      hlay_a₀ hlay_b₀ hlay_o₀ hmem_a' hmem_b' hmem_o'
      rfl rfl hno₁ haa₀ hab₀ hiN' hwN' hla64 hlo64'
      ha' hb' hout' hiB' hwB' hjB' hi_le
      (by omega) (by omega) hcapA0 hreadA
      (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩) hfwdA
  have hlen₂ : lo₂.length = lo₁.length :=
    unionDrainAFwd_length _ _ _ _ _ _ _ _ hfwdA
  have hlo64'' : lo₂.length < 2 ^ 64 := by rw [hlen₂]; exact hlo64'
  have hexhA := unionDrainAFwd_exhausted la lo₁ (la.length - i) i w
    i₂ w₂ lo₂ hi_le (by omega) hfwdA
  have hcntA' : w + (la.length - i) = w₂ := by
    have h := hcntA
    rw [hexhA] at h
    exact h
  have hcapB0 : w₂ + (lb.length - j) ≤ lo₂.length := by omega
  have hno₂ : BitVec.ofNat 32 lo.length =
      BitVec.ofNat 32 lo₂.length := by rw [hlen₂, hlen₁]
  obtain ⟨ρ₂, m₂, hloopB, haB, hbB, houtB, ⟨jB₂, hjB₂, hjN₂⟩,
      ⟨wB₂, hwB₂, hwN₂⟩, hcapB, hmonoB, hcntB,
      hmem_aB, hmem_bB, hmem_oB⟩ :=
    memUnionDrainBLoop_ok vecUnionProg F (lb.length - j)
      ρ₁ m₁ [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
      la lb lo₂ j w₂ jB' wB₁ j₃ w₃ lo₃
      2 1 0 2 1 0
      (BitVec.ofNat 32 la.length) (BitVec.ofNat 32 lb.length)
      (BitVec.ofNat 32 lo.length)
      hlay_a₀ hlay_b₀ hlay_o₀ hmem_aA hmem_bA hmem_oA
      rfl rfl hno₂ haa₀ hab₀ hjN' hwN₁ hlb64 hlo64''
      haA hbA houtA hjA hwB₁ hj_le
      (by omega) (by omega) hcapB0 hreadB
      (fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩) hfwdB
  have hlen₃ : lo₃.length = lo₂.length :=
    unionDrainBFwd_length _ _ _ _ _ _ _ _ hfwdB
  have hw₃lt : w₃ < 2 ^ 64 := by omega
  have hwB₂eq : wB₂ = BitVec.ofNat 64 w₃ := by
    apply BitVec.eq_of_toNat_eq
    rw [hwN₂, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hw₃lt).symm
  have hevW₃V : evalExpr (.var "w") ρ₂ =
      .ok (.u64 (BitVec.ofNat 64 w₃)) := by
    rw [← hwB₂eq]; exact evalExpr_var_hit _ _ _ hwB₂
  have hevW₃ : memEvalExpr (.var "w") ρ₂ m₂
      [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)] =
      .ok (.u64 (BitVec.ofNat 64 w₃)) :=
    (memEvalExpr_var _ _ _ _).trans hevW₃V
  have hret := memEvalProgStmt_return vecUnionProg F
    (.var "w") ρ₂ m₂ [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]
    (.u64 (BitVec.ofNat 64 w₃)) hevW₃
  simp only [memEvalProgFunc, hbind, hbody]
  rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletI,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletJ,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletW,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloop,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloopA,
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloopB,
    hret]

/-! ## Transfer (`memEval = Eval`) -/

/-- Transfer for `vec_union`: memory evaluation agrees with
    value evaluation on a successful scan. -/
theorem memTransferProg_vecUnion_ok (F : Nat)
    (la lb lo : List (BitVec 32))
    (i j w : Nat) (lo₁ : List (BitVec 32))
    (i₂ w₂ : Nat) (lo₂ : List (BitVec 32))
    (j₃ w₃ : Nat) (lo₃ : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x)
    (hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x)
    (hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x)
    (hcap0 : la.length + lb.length ≤ lo.length)
    (hfwdM : unionMainFwd la lb lo (la.length + lb.length + 1) 0 0 0 =
      .ok (i, j, w, lo₁))
    (hfwdA : unionDrainAFwd la lo₁ (la.length - i) i w =
      .ok (i₂, w₂, lo₂))
    (hfwdB : unionDrainBFwd lb lo₂ (lb.length - j) j w₂ =
      .ok (j₃, w₃, lo₃))
    (_h : oracleNoalias vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo]) :
    memEvalProgFunc vecUnionProg F vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      evalProgFunc vecUnionProg F vecUnionFunc
        [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] := by
  rw [memEvalProgFunc_vecUnion_ok F la lb lo i j w lo₁ i₂ w₂ lo₂ j₃ w₃ lo₃
    hla64 hlb64 hlo64 hF hreadA hreadB hreadO hcap0 hfwdM hfwdA hfwdB,
    evalProgFunc_vecUnion_ok F la lb lo i j w lo₁ i₂ w₂ lo₂ j₃ w₃ lo₃
    hla64 hlb64 hlo64 hF hreadA hreadB hreadO hcap0 hfwdM hfwdA hfwdB]

/-! ## Closing spec (against the independent oracle) -/

/-- Closing union contract (P2-M14): a successful run returns the
    survivor count, which is exactly the independent `set_union`
    oracle length. -/
theorem evalProgFunc_vecUnion_spec_ok (F : Nat)
    (la lb lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : la.length + lb.length ≤ lo.length) :
    ∃ w', evalProgFunc vecUnionProg F vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
      w' = (unionOracle la lb).length := by
  have hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨i, j, w, lo₁, hfwdM⟩ :=
    unionMainFwd_noFail la lb lo (la.length + lb.length + 1) 0 0 0
      (by omega) (by omega) (by omega)
  obtain ⟨i₂, w₂, lo₂, hfwdA⟩ :=
    unionDrainAFwd_noFail la lo₁ (la.length - i) i w (by omega)
  obtain ⟨j₃, w₃, lo₃, hfwdB⟩ :=
    unionDrainBFwd_noFail lb lo₂ (lb.length - j) j w₂ (by omega)
  have heval := evalProgFunc_vecUnion_ok F la lb lo i j w lo₁
    i₂ w₂ lo₂ j₃ w₃ lo₃
    hla64 hlb64 hlo64 hF hreadA hreadB hreadO hcap0 hfwdM hfwdA hfwdB
  have hlen := (vecUnionFwd_correct la lb lo hsA hsB hcap0 i j w lo₁
    i₂ w₂ lo₂ j₃ w₃ lo₃ hfwdM hfwdA hfwdB).2.2
  exact ⟨w₃, heval, hlen⟩

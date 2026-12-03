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
/- Part: binding + guard + body hits (split from `Circe.Transfer.VecUnion`, line budget;
`Circe.Transfer.VecUnion` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUnion
import Circe.Specs

/-! ## Binding (closed form) -/

/-- Intersection binding pins three snapshots: the two shared-borrow
    inputs at addrs `2`/`1`, the mut-borrow record at addr `0`
    (tail-first allocation order). -/
theorem bindMemArgs_vecUnion (la lb lo : List (BitVec 32)) :
    bindMemArgs vecUnionFunc.args
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] emptyMem =
      some ([("a", .stdVecVal la), ("b", .stdVecVal lb),
        ("out", .stdVecVal lo)],
        ⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 lb.length) :: lb⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩,
        [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)]) := by
  rfl

/-- Intersection footprint is three pairwise-disjoint singletons. -/
theorem oracleNoalias_vecUnion (la lb lo : List (BitVec 32)) :
    oracleNoalias vecUnionFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] := by
  have hb := bindMemArgs_vecUnion la lb lo
  have hn : LayoutNoAlias [("a", 2, 2), ("b", 1, 1), ("out", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## Guard agreement (memory/eval) -/

/-- The `tif` guard agrees on memory: both `ult` legs read through
    their length words, and whichever branch the value side takes,
    the memory side follows. -/
theorem memUnionGuard_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb : List (BitVec 32)) (i j : Nat)
    (iB jB : BitVec 64)
    (aa ab : Nat) (ta tb : Nat) (na nb : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB)) :
    memEvalExpr unionGuard ρ m π = evalExpr unionGuard ρ := by
  have hmemLenA : memLoad m aa ta 0 =
      .ok (BitVec.ofNat 32 la.length) := by
    rw [← hna]
    exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a (by simp)
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  have hagA : memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
      evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ :=
    memEvalExpr_ult_agree (.var "i") (.stdVecLen "a") ρ m π
      (memEvalExpr_var _ _ _ _)
      (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
        hlay_a ha hmemLenA)
  have hagB : memEvalExpr (.ult (.var "j") (.stdVecLen "b")) ρ m π =
      evalExpr (.ult (.var "j") (.stdVecLen "b")) ρ :=
    memEvalExpr_ult_agree (.var "j") (.stdVecLen "b") ρ m π
      (memEvalExpr_var _ _ _ _)
      (memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
        hlay_b hb hmemLenB)
  have hultA := evalExpr_ult_u64 (.var "i") (.stdVecLen "a") ρ iB
    (BitVec.ofNat 64 la.length)
    (evalExpr_var_hit _ _ _ hi)
    (evalExpr_stdVecLen_some _ _ _ ha)
  by_cases h1 : (iB.ult (BitVec.ofNat 64 la.length)) = true
  · have hvcA : evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ =
        .ok (.b true) := by rwa [h1] at hultA
    exact memEvalExpr_tif_true _ _ _ _ _ _ hagA hvcA hagB
  · have hvcA : evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ =
        .ok (.b false) := by
      have h1f : (iB.ult (BitVec.ofNat 64 la.length)) = false := by
        cases h : iB.ult (BitVec.ofNat 64 la.length) with
        | true => exact absurd h h1
        | false => rfl
      rwa [h1f] at hultA
    exact memEvalExpr_tif_false _ _ _ _ _ _ hagA hvcA
      (memEvalExpr_lit _ _ _ _)

/-! ## Memory body hits -/

/-- One main-body iteration on memory, take-`a` branch:
    `a[i] < b[j]` holds, so the `a` head is recorded and the `i`
    and `w` cursors bump (the record block locksteps the write). -/
theorem memUnionMainBody_takeA (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32)) (i j w : Nat)
    (iB jB wB : BitVec 64) (x y : BitVec 32)
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hgetA : la[i]? = some x) (hgetB : lb[j]? = some y)
    (hltA : i < la.length) (hltB : j < lb.length)
    (xO : BitVec 32) (hgetO : lo[w]? = some xO) (hwlt : w < lo.length)
    (hlt : (x.slt y) = true) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
      (iB + 1).toNat = i + 1 ∧
      envLookup ρ' "j" = some (.u64 jB) ∧
      envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
      (wB + 1).toNat = w + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w x)) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w x)⟩ := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[iB.toNat]? = some x := by rw [hiN]; exact hgetA
  have hjVar : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hjVarA : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB x aa ta
      hlay_a ha hiVarA hiVar hmemAi hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hgetA'
  have hatM : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      .ok (.i32 x) := hagA.trans hatA
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hjVarA hjVar hmemBj hgetB'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hjVar hgetB'
  have hcmpV : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ = .ok (.b true) := by
    have e := evalExpr_slt_i32 _ _ _ _ _ hatA hatB
    rwa [hlt] at e
  have hcmpM : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ m π = .ok (.b true) :=
    (memEvalExpr_slt_agree _ _ _ _ _ hagA hagB).trans hcmpV
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hwVarA : memEvalExpr (.var "w") ρ m π = evalExpr (.var "w") ρ :=
    memEvalExpr_var _ _ _ _
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    hwVarA.trans hwVar
  have hgetO' : lo[wB.toNat]? = some xO := by rw [hwN]; exact hgetO
  have hlt' : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem_o₁⟩ :=
    memStore_cellsAt_pin m ao to x hmem_o hlt'
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat x)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "a" (.var "i")) ρ m π wB x ao to lo xO m₁ ρ₁
    hwVarM hatM hout hlay_o hgetO' hmstore hu₁
  have hsetB : lo.set wB.toNat x = lo.set w x := by rw [hwN]
  rw [hsetB] at hmem_o₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) x
      hmstore haa
    rw [h]; exact hmem_a
  have hmem_b₁ : memFind m₁ ab = some ⟨tb, true, nb :: lb⟩ := by
    have h := memFind_memStore_other m m₁ ao ab to (wB.toNat + 1) x
      hmstore hab
    rw [h]; exact hmem_b
  have hi₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "out" by decide) hu₁]
    exact hi
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "out" by decide) hu₁]
    exact hj
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]
    exact hw
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "out" by decide) hu₁]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "out" by decide) hu₁]
    exact hb
  have hevI : evalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hi₁) (by simp [evalExpr, litVal])
  have hevIM : memEvalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (iB + 1)) :=
    (memEvalExpr_uadd_agree (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevI
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "i"
    (.u64 iB) (.u64 (iB + 1)) hi₁
  have hstepI := memRevAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (iB + 1)) ρ₂ hevIM hevI hu₂
  have hj₂ : envLookup ρ₂ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "i" by decide) hu₂]
    exact hj₁
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "i" by decide) hu₂]
    exact hw₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal (lo.set wB.toNat x)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "i" by decide) hu₂]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hevW : evalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₂) (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₂
  have hstepW := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (wB + 1)) ρ₃ hevWM hevW hu₃
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hifM : memEvalProgStmt prog F vecUnionBody ρ m π =
      memEvalProgStmt prog F
        (.seq (.vecSet "out" (.var "w")
                 (.stdVecAt "a" (.var "i")))
          (.seq (.assign "i" (.uadd (.var "i")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.assign "w" (.uadd (.var "w")
                      (.lit (.u64 (BitVec.ofNat 64 1))))))) ρ m π := by
    simp only [vecUnionBody]
    exact memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hcmpM
  have hsetW : lo.set wB.toNat x = lo.set w x := by rw [hwN]
  have hseq0 : memEvalProgStmt prog F
      (.seq (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ₁ m₁ π =
      memEvalProgStmt prog F
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ₂ m₁ π :=
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepI
  refine ⟨ρ₃, m₁, ?_, ?_, hiN', ?_, ?_, hwN', ?_, ?_, ?_,
    hmem_a₁, hmem_b₁, hmem_o₁⟩
  · rw [hifM,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep_set,
      hseq0]
    exact hstepW
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "w" by decide) hu₃]
    exact envLookup_update_hit _ _ _ _ hu₂
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "w" by decide) hu₃]
    exact hj₂
  · rw [envLookup_update_hit _ _ _ _ hu₃]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "i" by decide) hu₂]
    exact ha₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "i" by decide) hu₂]
    exact hb₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₃,
      ← hsetW]
    exact hout₂


/-- One main-body iteration on memory, take-`b` branch: the
    first comparison fails but the second holds, so the `b` head
    is recorded and the `j` and `w` cursors bump. -/
theorem memUnionMainBody_takeB (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32)) (i j w : Nat)
    (iB jB wB : BitVec 64) (x y : BitVec 32)
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hgetA : la[i]? = some x) (hgetB : lb[j]? = some y)
    (hltA : i < la.length) (hltB : j < lb.length)
    (yO : BitVec 32) (hgetO : lo[w]? = some yO) (hwlt : w < lo.length)
    (hne : (x.slt y) = false) (hgt : (y.slt x) = true) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "i" = some (.u64 iB) ∧
      envLookup ρ' "j" = some (.u64 (jB + 1)) ∧
      (jB + 1).toNat = j + 1 ∧
      envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
      (wB + 1).toNat = w + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w y)) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w y)⟩ := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[iB.toNat]? = some x := by rw [hiN]; exact hgetA
  have hjVar : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hjVarA : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB x aa ta
      hlay_a ha hiVarA hiVar hmemAi hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hgetA'
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hjVarA hjVar hmemBj hgetB'
  have hatM : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      .ok (.i32 y) := hagB.trans
    (evalExpr_stdVecAt_some _ _ _ _ _ _ hb hjVar hgetB')
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hjVar hgetB'
  have hcmp1V : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ = .ok (.b false) := by
    have e := evalExpr_slt_i32 _ _ _ _ _ hatA hatB
    rwa [hne] at e
  have hcmp1M : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ m π = .ok (.b false) :=
    (memEvalExpr_slt_agree _ _ _ _ _ hagA hagB).trans hcmp1V
  have hcmp2V : evalExpr
      (.slt (.stdVecAt "b" (.var "j")) (.stdVecAt "a" (.var "i")))
      ρ = .ok (.b true) := by
    have e := evalExpr_slt_i32 _ _ _ _ _ hatB hatA
    rwa [hgt] at e
  have hcmp2M : memEvalExpr
      (.slt (.stdVecAt "b" (.var "j")) (.stdVecAt "a" (.var "i")))
      ρ m π = .ok (.b true) :=
    (memEvalExpr_slt_agree _ _ _ _ _ hagB hagA).trans hcmp2V
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hwVarA : memEvalExpr (.var "w") ρ m π = evalExpr (.var "w") ρ :=
    memEvalExpr_var _ _ _ _
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    hwVarA.trans hwVar
  have hgetO' : lo[wB.toNat]? = some yO := by rw [hwN]; exact hgetO
  have hlt' : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem_o₁⟩ :=
    memStore_cellsAt_pin m ao to y hmem_o hlt'
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat y)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "b" (.var "j")) ρ m π wB y ao to lo yO m₁ ρ₁
    hwVarM hatM hout hlay_o hgetO' hmstore hu₁
  have hsetB : lo.set wB.toNat y = lo.set w y := by rw [hwN]
  rw [hsetB] at hmem_o₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) y
      hmstore haa
    rw [h]; exact hmem_a
  have hmem_b₁ : memFind m₁ ab = some ⟨tb, true, nb :: lb⟩ := by
    have h := memFind_memStore_other m m₁ ao ab to (wB.toNat + 1) y
      hmstore hab
    rw [h]; exact hmem_b
  have hi₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "out" by decide) hu₁]
    exact hi
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "out" by decide) hu₁]
    exact hj
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]
    exact hw
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "out" by decide) hu₁]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "out" by decide) hu₁]
    exact hb
  have hevJ : evalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (jB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hj₁) (by simp [evalExpr, litVal])
  have hevJM : memEvalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (jB + 1)) :=
    (memEvalExpr_uadd_agree (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevJ
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "j"
    (.u64 jB) (.u64 (jB + 1)) hj₁
  have hstepJ := memRevAssign prog F "j"
    (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (jB + 1)) ρ₂ hevJM hevJ hu₂
  have hi₂ : envLookup ρ₂ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "j" by decide) hu₂]
    exact hi₁
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "j" by decide) hu₂]
    exact hw₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal (lo.set wB.toNat y)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "j" by decide) hu₂]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hevW : evalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₂) (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₂
  have hstepW := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (wB + 1)) ρ₃ hevWM hevW hu₃
  have hjN' : (jB + 1).toNat = j + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hjN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hifM : memEvalProgStmt prog F vecUnionBody ρ m π =
      memEvalProgStmt prog F
        (.seq (.vecSet "out" (.var "w")
                 (.stdVecAt "b" (.var "j")))
          (.seq (.assign "j" (.uadd (.var "j")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.assign "w" (.uadd (.var "w")
                      (.lit (.u64 (BitVec.ofNat 64 1))))))) ρ m π := by
    simp only [vecUnionBody]
    rw [memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hcmp1M]
    exact memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hcmp2M
  have hsetW : lo.set wB.toNat y = lo.set w y := by rw [hwN]
  have hseq0 : memEvalProgStmt prog F
      (.seq (.assign "j" (.uadd (.var "j")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ₁ m₁ π =
      memEvalProgStmt prog F
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ₂ m₁ π :=
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepJ
  refine ⟨ρ₃, m₁, ?_, ?_, ?_, hjN', ?_, hwN', ?_, ?_, ?_,
    hmem_a₁, hmem_b₁, hmem_o₁⟩
  · rw [hifM,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep_set,
      hseq0]
    exact hstepW
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "j" by decide) hu₂]
    exact hi₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "w" by decide) hu₃]
    exact envLookup_update_hit _ _ _ _ hu₂
  · rw [envLookup_update_hit _ _ _ _ hu₃]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "j" by decide) hu₂]
    exact ha₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "j" by decide) hu₂]
    exact hb₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₃,
      ← hsetW]
    exact hout₂


/-- One main-body iteration on memory, take-both branch: neither
    head is smaller, so the shared head records into `out`
    (lockstepped store) and all three cursors bump. -/
theorem memUnionMainBody_takeBoth (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32)) (i j w : Nat)
    (iB jB wB : BitVec 64) (x y : BitVec 32)
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hgetA : la[i]? = some x) (hgetB : lb[j]? = some y)
    (hltA : i < la.length) (hltB : j < lb.length)
    (xO : BitVec 32) (hgetO : lo[w]? = some xO) (hwlt : w < lo.length)
    (hge1 : (x.slt y) = false) (hge2 : (y.slt x) = false) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
      (iB + 1).toNat = i + 1 ∧
      envLookup ρ' "j" = some (.u64 (jB + 1)) ∧
      (jB + 1).toNat = j + 1 ∧
      envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
      (wB + 1).toNat = w + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w x)) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w x)⟩ := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[iB.toNat]? = some x := by rw [hiN]; exact hgetA
  have hjVar : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hjVarA : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB x aa ta
      hlay_a ha hiVarA hiVar hmemAi hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hgetA'
  have hatM : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      .ok (.i32 x) := hagA.trans hatA
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hjVarA hjVar hmemBj hgetB'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hjVar hgetB'
  have hcmp1V : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ = .ok (.b false) := by
    have e := evalExpr_slt_i32 _ _ _ _ _ hatA hatB
    rwa [hge1] at e
  have hcmp1M : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
      ρ m π = .ok (.b false) :=
    (memEvalExpr_slt_agree _ _ _ _ _ hagA hagB).trans hcmp1V
  have hcmp2V : evalExpr
      (.slt (.stdVecAt "b" (.var "j")) (.stdVecAt "a" (.var "i")))
      ρ = .ok (.b false) := by
    have e := evalExpr_slt_i32 _ _ _ _ _ hatB hatA
    rwa [hge2] at e
  have hcmp2M : memEvalExpr
      (.slt (.stdVecAt "b" (.var "j")) (.stdVecAt "a" (.var "i")))
      ρ m π = .ok (.b false) :=
    (memEvalExpr_slt_agree _ _ _ _ _ hagB hagA).trans hcmp2V
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hwVarA : memEvalExpr (.var "w") ρ m π = evalExpr (.var "w") ρ :=
    memEvalExpr_var _ _ _ _
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    hwVarA.trans hwVar
  have hgetO' : lo[wB.toNat]? = some xO := by rw [hwN]; exact hgetO
  have hlt' : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem_o₁⟩ :=
    memStore_cellsAt_pin m ao to x hmem_o hlt'
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat x)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "a" (.var "i")) ρ m π wB x ao to lo xO m₁ ρ₁
    hwVarM hatM hout hlay_o hgetO' hmstore hu₁
  have hsetB : lo.set wB.toNat x = lo.set w x := by rw [hwN]
  rw [hsetB] at hmem_o₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) x
      hmstore haa
    rw [h]; exact hmem_a
  have hmem_b₁ : memFind m₁ ab = some ⟨tb, true, nb :: lb⟩ := by
    have h := memFind_memStore_other m m₁ ao ab to (wB.toNat + 1) x
      hmstore hab
    rw [h]; exact hmem_b
  have hi₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "out" by decide) hu₁]
    exact hi
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "out" by decide) hu₁]
    exact hj
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]
    exact hw
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "out" by decide) hu₁]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "out" by decide) hu₁]
    exact hb
  have hevI : evalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hi₁) (by simp [evalExpr, litVal])
  have hevIM : memEvalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (iB + 1)) :=
    (memEvalExpr_uadd_agree (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevI
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "i"
    (.u64 iB) (.u64 (iB + 1)) hi₁
  have hstepI := memRevAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (iB + 1)) ρ₂ hevIM hevI hu₂
  have hj₂ : envLookup ρ₂ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "i" by decide) hu₂]
    exact hj₁
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "i" by decide) hu₂]
    exact hw₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal (lo.set wB.toNat x)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "i" by decide) hu₂]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hevJ : evalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (jB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hj₂) (by simp [evalExpr, litVal])
  have hevJM : memEvalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (jB + 1)) :=
    (memEvalExpr_uadd_agree (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevJ
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "j"
    (.u64 jB) (.u64 (jB + 1)) hj₂
  have hstepJ := memRevAssign prog F "j"
    (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (jB + 1)) ρ₃ hevJM hevJ hu₃
  have hw₃ : envLookup ρ₃ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "j" by decide) hu₃]
    exact hw₂
  have hout₃ : envLookup ρ₃ "out" =
      some (.stdVecVal (lo.set wB.toNat x)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "j" by decide) hu₃]
    exact hout₂
  have hevW : evalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₃ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₃) (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₃ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₃ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₄, hu₄⟩ := envUpdate_some_of_lookup ρ₃ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₃
  have hstepW := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₃ m₁ π
    (.u64 (wB + 1)) ρ₄ hevWM hevW hu₄
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  have hjN' : (jB + 1).toNat = j + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hjN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hifM : memEvalProgStmt prog F vecUnionBody ρ m π =
      memEvalProgStmt prog F
        (.seq (.vecSet "out" (.var "w")
                 (.stdVecAt "a" (.var "i")))
          (.seq (.assign "i" (.uadd (.var "i")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.seq (.assign "j" (.uadd (.var "j")
                      (.lit (.u64 (BitVec.ofNat 64 1)))))
              (.assign "w" (.uadd (.var "w")
                        (.lit (.u64 (BitVec.ofNat 64 1)))))))) ρ m π := by
    simp only [vecUnionBody]
    rw [memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hcmp1M,
      memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hcmp2M]
  refine ⟨ρ₄, m₁, ?_, ?_, hiN', ?_, hjN', ?_, hwN', ?_, ?_, ?_,
    hmem_a₁, hmem_b₁, hmem_o₁⟩
  · rw [hifM,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep_set,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepI,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepJ,
      hstepW]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "w" by decide) hu₄,
      envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "j" by decide) hu₃]
    exact envLookup_update_hit _ _ _ _ hu₂
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "w" by decide) hu₄]
    exact envLookup_update_hit _ _ _ _ hu₃
  · rw [envLookup_update_hit _ _ _ _ hu₄]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₄,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "j" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "i" by decide) hu₂]
    exact ha₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "w" by decide) hu₄,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "j" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "i" by decide) hu₂]
    exact hb₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₄,
      ← hsetB]
    exact hout₃
/-- Drain-`a` guard agreement: the memory `ult` over the `a`
    length word matches the value side. -/
theorem memUnionDrainAGuard_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (i : Nat)
    (iB : BitVec 64)
    (aa : Nat) (ta : Nat) (na : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hi : envLookup ρ "i" = some (.u64 iB)) :
    memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
      evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ := by
  have hmemLenA : memLoad m aa ta 0 =
      .ok (BitVec.ofNat 32 la.length) := by
    rw [← hna]
    exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a (by simp)
  exact memEvalExpr_ult_agree (.var "i") (.stdVecLen "a") ρ m π
    (memEvalExpr_var _ _ _ _)
    (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
      hlay_a ha hmemLenA)

/-- Drain-`b` guard agreement: the memory `ult` over the `b`
    length word matches the value side. -/
theorem memUnionDrainBGuard_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (lb : List (BitVec 32)) (j : Nat)
    (jB : BitVec 64)
    (ab : Nat) (tb : Nat) (nb : BitVec 32)
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hjN : jB.toNat = j)
    (hlb64 : lb.length < 2 ^ 64)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB)) :
    memEvalExpr (.ult (.var "j") (.stdVecLen "b")) ρ m π =
      evalExpr (.ult (.var "j") (.stdVecLen "b")) ρ := by
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  exact memEvalExpr_ult_agree (.var "j") (.stdVecLen "b") ρ m π
    (memEvalExpr_var _ _ _ _)
    (memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
      hlay_b hb hmemLenB)

/-- One drain-`a` iteration on memory: the survivor head is copied
    and the `i` and `w` cursors bump (the record block locksteps
    the write; the `b` block is untouched). -/
theorem memUnionDrainABody_hit (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32)) (i w : Nat)
    (iB wB : BitVec 64) (x : BitVec 32) (jB : BitVec 64)
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hiN : iB.toNat = i) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hgetA : la[i]? = some x)
    (hltA : i < la.length)
    (xO : BitVec 32) (hgetO : lo[w]? = some xO) (hwlt : w < lo.length) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionDrainABody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
      (iB + 1).toNat = i + 1 ∧
      envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
      (wB + 1).toNat = w + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w x)) ∧
      envLookup ρ' "j" = some (.u64 jB) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w x)⟩ := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[iB.toNat]? = some x := by rw [hiN]; exact hgetA
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB x aa ta
      hlay_a ha hiVarA hiVar hmemAi hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hgetA'
  have hatM : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      .ok (.i32 x) := hagA.trans hatA
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hwVarA : memEvalExpr (.var "w") ρ m π = evalExpr (.var "w") ρ :=
    memEvalExpr_var _ _ _ _
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    hwVarA.trans hwVar
  have hgetO' : lo[wB.toNat]? = some xO := by rw [hwN]; exact hgetO
  have hlt' : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem_o₁⟩ :=
    memStore_cellsAt_pin m ao to x hmem_o hlt'
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat x)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "a" (.var "i")) ρ m π wB x ao to lo xO m₁ ρ₁
    hwVarM hatM hout hlay_o hgetO' hmstore hu₁
  have hsetB : lo.set wB.toNat x = lo.set w x := by rw [hwN]
  rw [hsetB] at hmem_o₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) x
      hmstore haa
    rw [h]; exact hmem_a
  have hmem_b₁ : memFind m₁ ab = some ⟨tb, true, nb :: lb⟩ := by
    have h := memFind_memStore_other m m₁ ao ab to (wB.toNat + 1) x
      hmstore hab
    rw [h]; exact hmem_b
  have hi₁ : envLookup ρ₁ "i" = some (.u64 iB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "out" by decide) hu₁]
    exact hi
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]
    exact hw
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "out" by decide) hu₁]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "out" by decide) hu₁]
    exact hb
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "out" by decide) hu₁]
    exact hj
  have hevI : evalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hi₁) (by simp [evalExpr, litVal])
  have hevIM : memEvalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (iB + 1)) :=
    (memEvalExpr_uadd_agree (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevI
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "i"
    (.u64 iB) (.u64 (iB + 1)) hi₁
  have hstepI := memRevAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (iB + 1)) ρ₂ hevIM hevI hu₂
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "i" by decide) hu₂]
    exact hw₁
  have hj₂ : envLookup ρ₂ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "i" by decide) hu₂]
    exact hj₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal (lo.set wB.toNat x)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "i" by decide) hu₂]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hevW : evalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₂) (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₂
  have hstepW := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (wB + 1)) ρ₃ hevWM hevW hu₃
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hsetW : lo.set wB.toNat x = lo.set w x := by rw [hwN]
  have hseq0 : memEvalProgStmt prog F
      (.seq (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ₁ m₁ π =
      memEvalProgStmt prog F
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ₂ m₁ π :=
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepI
  refine ⟨ρ₃, m₁, ?_, ?_, hiN', ?_, hwN', ?_, ?_, ?_, ?_,
    hmem_a₁, hmem_b₁, hmem_o₁⟩
  · simp only [vecUnionDrainABody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep_set,
      hseq0]
    exact hstepW
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "w" by decide) hu₃]
    exact envLookup_update_hit _ _ _ _ hu₂
  · rw [envLookup_update_hit _ _ _ _ hu₃]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "i" by decide) hu₂]
    exact ha₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "i" by decide) hu₂]
    exact hb₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₃,
      ← hsetW]
    exact hout₂
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "i" by decide) hu₂]
    exact hj₁

/-- One drain-`b` iteration on memory: the survivor head is copied
    and the `j` and `w` cursors bump (the `a` block is untouched). -/
theorem memUnionDrainBBody_hit (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb lo : List (BitVec 32)) (j w : Nat)
    (jB wB : BitVec 64) (y : BitVec 32)
    (aa ab ao ta tb to : Nat) (na nb no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao) (hab : ab ≠ ao)
    (hjN : jB.toNat = j) (hwN : wB.toNat = w)
    (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hgetB : lb[j]? = some y)
    (hltB : j < lb.length)
    (yO : BitVec 32) (hgetO : lo[w]? = some yO) (hwlt : w < lo.length) :
    ∃ ρ' m', memEvalProgStmt prog F vecUnionDrainBBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "j" = some (.u64 (jB + 1)) ∧
      (jB + 1).toNat = j + 1 ∧
      envLookup ρ' "w" = some (.u64 (wB + 1)) ∧
      (wB + 1).toNat = w + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "b" = some (.stdVecVal lb) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w y)) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ ∧
      memFind m' ab = some ⟨tb, true, nb :: lb⟩ ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w y)⟩ := by
  have hjVar : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hjVarA : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hjVarA hjVar hmemBj hgetB'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hjVar hgetB'
  have hatM : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      .ok (.i32 y) := hagB.trans hatB
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hwVarA : memEvalExpr (.var "w") ρ m π = evalExpr (.var "w") ρ :=
    memEvalExpr_var _ _ _ _
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    hwVarA.trans hwVar
  have hgetO' : lo[wB.toNat]? = some yO := by rw [hwN]; exact hgetO
  have hlt' : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem_o₁⟩ :=
    memStore_cellsAt_pin m ao to y hmem_o hlt'
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat y)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "b" (.var "j")) ρ m π wB y ao to lo yO m₁ ρ₁
    hwVarM hatM hout hlay_o hgetO' hmstore hu₁
  have hsetB : lo.set wB.toNat y = lo.set w y := by rw [hwN]
  rw [hsetB] at hmem_o₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) y
      hmstore haa
    rw [h]; exact hmem_a
  have hmem_b₁ : memFind m₁ ab = some ⟨tb, true, nb :: lb⟩ := by
    have h := memFind_memStore_other m m₁ ao ab to (wB.toNat + 1) y
      hmstore hab
    rw [h]; exact hmem_b
  have hj₁ : envLookup ρ₁ "j" = some (.u64 jB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "out" by decide) hu₁]
    exact hj
  have hw₁ : envLookup ρ₁ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]
    exact hw
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "out" by decide) hu₁]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "out" by decide) hu₁]
    exact hb
  have hevJ : evalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (jB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hj₁) (by simp [evalExpr, litVal])
  have hevJM : memEvalExpr
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (jB + 1)) :=
    (memEvalExpr_uadd_agree (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevJ
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "j"
    (.u64 jB) (.u64 (jB + 1)) hj₁
  have hstepJ := memRevAssign prog F "j"
    (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (jB + 1)) ρ₂ hevJM hevJ hu₂
  have hw₂ : envLookup ρ₂ "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "j" by decide) hu₂]
    exact hw₁
  have hout₂ : envLookup ρ₂ "out" =
      some (.stdVecVal (lo.set wB.toNat y)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "j" by decide) hu₂]
    exact envLookup_update_hit _ _ _ _ hu₁
  have hevW : evalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hw₂) (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "w"
    (.u64 wB) (.u64 (wB + 1)) hw₂
  have hstepW := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (wB + 1)) ρ₃ hevWM hevW hu₃
  have hjN' : (jB + 1).toNat = j + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hjN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hsetW : lo.set wB.toNat y = lo.set w y := by rw [hwN]
  have hseq0 : memEvalProgStmt prog F
      (.seq (.assign "j" (.uadd (.var "j")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ₁ m₁ π =
      memEvalProgStmt prog F
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))) ρ₂ m₁ π :=
    memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstepJ
  refine ⟨ρ₃, m₁, ?_, ?_, hjN', ?_, hwN', ?_, ?_, ?_,
    hmem_a₁, hmem_b₁, hmem_o₁⟩
  · simp only [vecUnionDrainBBody]
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hstep_set,
      hseq0]
    exact hstepW
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "w" by decide) hu₃]
    exact envLookup_update_hit _ _ _ _ hu₂
  · rw [envLookup_update_hit _ _ _ _ hu₃]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "j" by decide) hu₂]
    exact ha₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "w" by decide) hu₃,
      envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "j" by decide) hu₂]
    exact hb₁
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₃,
      ← hsetW]
    exact hout₂




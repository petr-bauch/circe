/-
Circe.Transfer.VecSearch — mem transfer for first-occurrence subsequence
search (`std::search`, P2-M20).

Mem-level mirrors of the eval-level equations in `Circe.Emit.VecSearch`:
the two `sharedBorrow` inputs pin reified snapshots (length word up
front, elements behind); inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit`, the inner `ult` guard through
`memEvalExpr_ult_agree`, the outer `tif` guard through
`memEvalExpr_tif_true/false` over a `uadd`+`ult` agreement, the cursor
bumps through `memRevAssign`, and the lets through `memRevLet`. Nothing
writes memory, so both loops re-induct over `(ρ, m, π)` with `m`/`π`
fixed and only the cursors moving. Entries close against the forward
contract; the closing spec ties the `u64` result to the independent
oracle (`searchIndex` in `Circe.Emit.VecSearch`).
-/
import Circe.Transfer.VecReverse
import Circe.Emit.VecSearch

/-! ## Binding (closed form) -/

/-- Search binding pins two snapshots: the two shared-borrow inputs at
    addrs `1`/`0` (tail-first allocation order). -/
theorem bindMemArgs_vecSearch (la lb : List (BitVec 32)) :
    bindMemArgs vecSearchFunc.args
      [.stdVecVal la, .stdVecVal lb] emptyMem = some
      ([("a", .stdVecVal la), ("b", .stdVecVal lb)],
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lb.length) :: lb⟩)], []⟩,
        [("a", 1, 1), ("b", 0, 0)]) := by
  rfl

/-- Search footprint is two pairwise-disjoint singletons. -/
theorem oracleNoalias_vecSearch (la lb : List (BitVec 32)) :
    oracleNoalias vecSearchFunc
      [.stdVecVal la, .stdVecVal lb] := by
  have hb := bindMemArgs_vecSearch la lb
  have hn : LayoutNoAlias [("a", 1, 1), ("b", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## Guard agreement (memory/eval) -/

/-- The inner `ult` guard agrees on memory: both sides read the same
    offset and length word. -/
theorem memSearchGuardInner_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (lb : List (BitVec 32))
    (ab tb : Nat) (nb : BitVec 32)
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hb : envLookup ρ "b" = some (.stdVecVal lb)) :
    memEvalExpr searchGuardInner ρ m π =
      evalExpr searchGuardInner ρ := by
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  have hagB : memEvalExpr (.stdVecLen "b") ρ m π =
      evalExpr (.stdVecLen "b") ρ :=
    memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
      hlay_b hb hmemLenB
  exact memEvalExpr_ult_agree (.var "j") (.stdVecLen "b") ρ m π
    (memEvalExpr_var _ _ _ _) hagB

/-- The outer `tif` guard agrees on memory: the `uadd` leg and the
    `ult` leg both read through their words. -/
theorem memSearchGuardOuter_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb : List (BitVec 32)) (iB : BitVec 64)
    (aa ab ta tb : Nat) (na nb : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB)) :
    memEvalExpr searchGuardOuter ρ m π =
      evalExpr searchGuardOuter ρ := by
  have hmemLenA : memLoad m aa ta 0 =
      .ok (BitVec.ofNat 32 la.length) := by
    rw [← hna]
    exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a (by simp)
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  have hagA : memEvalExpr (.stdVecLen "a") ρ m π =
      evalExpr (.stdVecLen "a") ρ :=
    memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
      hlay_a ha hmemLenA
  have hagB : memEvalExpr (.stdVecLen "b") ρ m π =
      evalExpr (.stdVecLen "b") ρ :=
    memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
      hlay_b hb hmemLenB
  have hadd : memEvalExpr (.uadd (.var "i") (.stdVecLen "b")) ρ m π =
      evalExpr (.uadd (.var "i") (.stdVecLen "b")) ρ :=
    memEvalExpr_uadd_agree (.var "i") (.stdVecLen "b") ρ m π
      (memEvalExpr_var _ _ _ _) hagB
  have hult : memEvalExpr (.ult (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b"))) ρ m π =
      evalExpr (.ult (.stdVecLen "a")
        (.uadd (.var "i") (.stdVecLen "b"))) ρ :=
    memEvalExpr_ult_agree (.stdVecLen "a")
      (.uadd (.var "i") (.stdVecLen "b")) ρ m π hagA hadd
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hoLenB : evalExpr (.stdVecLen "b") ρ =
      .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
    evalExpr_stdVecLen_some _ _ _ hb
  have hevAdd : evalExpr (.uadd (.var "i") (.stdVecLen "b")) ρ =
      .ok (.u64 (iB + BitVec.ofNat 64 lb.length)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI hoLenB
  have hoLenA : evalExpr (.stdVecLen "a") ρ =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha
  have hultV := evalExpr_ult_u64 (.stdVecLen "a")
    (.uadd (.var "i") (.stdVecLen "b")) ρ
    (BitVec.ofNat 64 la.length) (iB + BitVec.ofNat 64 lb.length)
    hoLenA hevAdd
  by_cases hc : ((BitVec.ofNat 64 la.length).ult
      (iB + BitVec.ofNat 64 lb.length)) = true
  · have hvc : evalExpr (.ult (.stdVecLen "a")
        (.uadd (.var "i") (.stdVecLen "b"))) ρ = .ok (.b true) := by
      rwa [hc] at hultV
    have ht : memEvalExpr (.lit (.b false)) ρ m π =
        evalExpr (.lit (.b false)) ρ :=
      memEvalExpr_lit _ _ _ _
    exact memEvalExpr_tif_true _ _ _ _ _ _ hult hvc ht
  · have hvc : evalExpr (.ult (.stdVecLen "a")
        (.uadd (.var "i") (.stdVecLen "b"))) ρ = .ok (.b false) := by
      have h1f : ((BitVec.ofNat 64 la.length).ult
          (iB + BitVec.ofNat 64 lb.length)) = false := by
        cases h : (BitVec.ofNat 64 la.length).ult
            (iB + BitVec.ofNat 64 lb.length) with
        | true => exact absurd h hc
        | false => rfl
      rwa [h1f] at hultV
    have he : memEvalExpr (.lit (.b true)) ρ m π =
        evalExpr (.lit (.b true)) ρ :=
      memEvalExpr_lit _ _ _ _
    exact memEvalExpr_tif_false _ _ _ _ _ _ hult hvc he

/-! ## Memory body hits -/

/-- One inner step on memory, mismatch leg: both reads agree with the
    value side, the `une` is true, and the window breaks out loudly;
    memory is untouched. -/
theorem memSearchInnerBreak (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb : List (BitVec 32)) (j k : Nat) (jB kB : BitVec 64)
    (x y : BitVec 32)
    (aa ab ta tb : Nat) (na nb : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hjN : jB.toNat = j) (hkN : kB.toNat = k)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hgetA : la[k]? = some x) (hgetB : lb[j]? = some y)
    (htru : (x != y) = true) :
    memEvalProgStmt prog F vecSearchInnerBody ρ m π =
      .ok ((ρ, m, π), .broke) := by
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hk
  have hiVarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hiVarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[kB.toNat]? = some x := by rw [hkN]; exact hgetA
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemAk : memLoad m aa ta (kB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (kB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "k")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "k")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "k") ρ m π la kB x aa ta
      hlay_a ha hiVarK hevK hmemAk hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "k")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevK hgetA'
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hiVarJ hevJ hmemBj hgetB'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hevJ hgetB'
  have huneV : evalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ = .ok (.b true) := by
    have e := evalExpr_une_i32 _ _ _ _ _ hatA hatB
    rwa [htru] at e
  have huneM : memEvalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ m π = .ok (.b true) :=
    (memEvalExpr_une_agree _ _ _ _ _ hagA hagB).trans huneV
  have hbrkM : memEvalProgStmt prog F .break_ ρ m π =
      .ok ((ρ, m, π), .broke) := by
    cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
      memEvalStmtZero, memEvalStmtWith]
  have hifM : memEvalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "k"))
        (.stdVecAt "b" (.var "j")))
        .break_ .skip) ρ m π = .ok ((ρ, m, π), .broke) :=
    (memEvalProgStmt_if_true _ _ _ _ _ _ _ _ huneM).trans hbrkM
  simp only [vecSearchInnerBody]
  simp only [memEvalProgStmt, hifM]

/-- One inner step on memory, match leg: both reads agree, the `une`
    is false, and both cursors bump; memory is untouched. -/
theorem memSearchInnerBump (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lb : List (BitVec 32)) (j k : Nat) (jB kB : BitVec 64)
    (x y : BitVec 32)
    (aa ab ta tb : Nat) (na nb : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hjN : jB.toNat = j) (hkN : kB.toNat = k)
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hkk : k + (lb.length - j) ≤ la.length)
    (hjb : j ≤ lb.length)
    (hltJ : j < lb.length)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hk : envLookup ρ "k" = some (.u64 kB))
    (hgetA : la[k]? = some x) (hgetB : lb[j]? = some y)
    (hfls : (x != y) = false) :
    ∃ ρ₁, memEvalProgStmt prog F vecSearchInnerBody ρ m π =
        .ok ((ρ₁, m, π), .fellThrough) ∧
      envLookup ρ₁ "a" = some (.stdVecVal la) ∧
      envLookup ρ₁ "b" = some (.stdVecVal lb) ∧
      envLookup ρ₁ "j" = some (.u64 (jB + 1)) ∧
      envLookup ρ₁ "k" = some (.u64 (kB + 1)) ∧
      envLookup ρ₁ "i" = envLookup ρ "i" ∧
      (jB + 1).toNat = j + 1 ∧ (kB + 1).toNat = k + 1 := by
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hk
  have hiVarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hiVarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hgetA' : la[kB.toNat]? = some x := by rw [hkN]; exact hgetA
  have hgetB' : lb[jB.toNat]? = some y := by rw [hjN]; exact hgetB
  have hmemAk : memLoad m aa ta (kB.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (kB.toNat + 1) (na :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "k")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "k")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "k") ρ m π la kB x aa ta
      hlay_a ha hiVarK hevK hmemAk hgetA'
  have hatA : evalExpr (.stdVecAt "a" (.var "k")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevK hgetA'
  have hmemBj : memLoad m ab tb (jB.toNat + 1) = .ok y :=
    memLoad_cellsAt m ab tb (jB.toNat + 1) (nb :: lb) y hmem_b
      (by rw [List.getElem?_cons_succ]; exact hgetB')
  have hagB : memEvalExpr (.stdVecAt "b" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "b" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "b" (.var "j") ρ m π lb jB y ab tb
      hlay_b hb hiVarJ hevJ hmemBj hgetB'
  have hatB : evalExpr (.stdVecAt "b" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ hb hevJ hgetB'
  have huneV : evalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ = .ok (.b false) := by
    have e := evalExpr_une_i32 _ _ _ _ _ hatA hatB
    rwa [hfls] at e
  have huneM : memEvalExpr (.une (.stdVecAt "a" (.var "k"))
      (.stdVecAt "b" (.var "j"))) ρ m π = .ok (.b false) :=
    (memEvalExpr_une_agree _ _ _ _ _ hagA hagB).trans huneV
  have hskipM : memEvalProgStmt prog F .skip ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
    cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
      memEvalStmtZero, memEvalStmtWith]
  have hifM : memEvalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "k"))
        (.stdVecAt "b" (.var "j")))
        .break_ .skip) ρ m π = .ok ((ρ, m, π), .fellThrough) :=
    (memEvalProgStmt_if_false _ _ _ _ _ _ _ _ huneM).trans hskipM
  have hev1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ =
      .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
  have hevJ1 : evalExpr (.uadd (.var "j")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ = .ok (.u64 (jB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevJ hev1
  have hevJ1M : memEvalExpr (.uadd (.var "j")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π =
      .ok (.u64 (jB + 1)) :=
    (memEvalExpr_uadd_agree (.var "j")
      (.lit (.u64 (BitVec.ofNat 64 1))) ρ m π
      hiVarJ (memEvalExpr_lit _ _ _ _)).trans hevJ1
  obtain ⟨ρJ, huJ⟩ := envUpdate_some_of_lookup ρ "j"
    (.u64 jB) (.u64 (jB + 1)) hj
  have hstepJ := memRevAssign prog F "j"
    (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π
    (.u64 (jB + 1)) ρJ hevJ1M hevJ1 huJ
  have hkJ : envLookup ρJ "k" = some (.u64 kB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("k" : String) ≠ "j" by decide) huJ]
    exact hk
  have hevKρ : evalExpr (.var "k") ρJ = .ok (.u64 kB) :=
    evalExpr_var_hit _ _ _ hkJ
  have hevKρM : memEvalExpr (.var "k") ρJ m π =
      evalExpr (.var "k") ρJ :=
    memEvalExpr_var _ _ _ _
  have hev1J : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρJ =
      .ok (.u64 (BitVec.ofNat 64 1)) := by simp [evalExpr, litVal]
  have hevK1 : evalExpr (.uadd (.var "k")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρJ = .ok (.u64 (kB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevKρ hev1J
  have hevK1M : memEvalExpr (.uadd (.var "k")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρJ m π =
      .ok (.u64 (kB + 1)) :=
    (memEvalExpr_uadd_agree (.var "k")
      (.lit (.u64 (BitVec.ofNat 64 1))) ρJ m π
      hevKρM (memEvalExpr_lit _ _ _ _)).trans hevK1
  obtain ⟨ρ₁, huK⟩ := envUpdate_some_of_lookup ρJ "k"
    (.u64 kB) (.u64 (kB + 1)) hkJ
  have hstepK := memRevAssign prog F "k"
    (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))) ρJ m π
    (.u64 (kB + 1)) ρ₁ hevK1M hevK1 huK
  have hbumps : memEvalProgStmt prog F
      (.seq (.assign "j" (.uadd (.var "j")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "k" (.uadd (.var "k")
        (.lit (.u64 (BitVec.ofNat 64 1)))))) ρ m π =
      .ok ((ρ₁, m, π), .fellThrough) := by
    rw [memEvalProgStmt_seq_fallthrough prog F _ _ ρ m π ρJ m π hstepJ]
    exact hstepK
  have hbodyM : memEvalProgStmt prog F vecSearchInnerBody ρ m π =
      .ok ((ρ₁, m, π), .fellThrough) := by
    simp only [vecSearchInnerBody]
    rw [memEvalProgStmt_seq_fallthrough prog F _ _ ρ m π ρ m π hifM]
    exact hbumps
  have hjN' : (jB + 1).toNat = j + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hjN]
    exact Nat.mod_eq_of_lt (by omega)
  have hkN' : (kB + 1).toNat = k + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hkN]
    exact Nat.mod_eq_of_lt (by omega)
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "k" by decide) huK]
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "j" by decide) huJ]
    exact ha
  have hb₁ : envLookup ρ₁ "b" = some (.stdVecVal lb) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "k" by decide) huK]
    rw [envLookup_update_miss _ _ _ _ _
      (show ("b" : String) ≠ "j" by decide) huJ]
    exact hb
  have hj₁ : envLookup ρ₁ "j" = some (.u64 (jB + 1)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("j" : String) ≠ "k" by decide) huK]
    exact envLookup_update_hit _ _ _ _ huJ
  have hk₁ : envLookup ρ₁ "k" = some (.u64 (kB + 1)) :=
    envLookup_update_hit _ _ _ _ huK
  have hi₁ : envLookup ρ₁ "i" = envLookup ρ "i" := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "k" by decide) huK]
    exact envLookup_update_miss _ _ _ _ _
      (show ("i" : String) ≠ "j" by decide) huJ
  exact ⟨ρ₁, hbodyM, ha₁, hb₁, hj₁, hk₁, hi₁, hjN', hkN'⟩

/-! ## Memory hit -/

/-- Hit on memory, full-match leg: `j == b.size()` returns the start;
    memory is untouched. -/
theorem memSearchHitReturn (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (lb : List (BitVec 32)) (j : Nat) (iB jB : BitVec 64)
    (ab tb : Nat) (nb : BitVec 32)
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (heq : j = lb.length) :
    memEvalProgStmt prog F vecSearchHit ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) := by
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  have hagB : memEvalExpr (.stdVecLen "b") ρ m π =
      evalExpr (.stdVecLen "b") ρ :=
    memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
      hlay_b hb hmemLenB
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hiVarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hJB : jB = BitVec.ofNat 64 lb.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hjN, hlenB]
    exact heq
  have htb : (jB == BitVec.ofNat 64 lb.length) = true := by
    rw [hJB, beq_self_eq_true]
  have hueqV : evalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ =
      .ok (.b true) := by
    have hoLenB : evalExpr (.stdVecLen "b") ρ =
        .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
      evalExpr_stdVecLen_some _ _ _ hb
    have h := evalExpr_ueq_u64 (.var "j") (.stdVecLen "b") ρ jB
      (BitVec.ofNat 64 lb.length) hevJ hoLenB
    rwa [htb] at h
  have hueqM : memEvalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ m π =
      .ok (.b true) :=
    (memEvalExpr_ueq_agree (.var "j") (.stdVecLen "b") ρ m π
      hiVarJ hagB).trans hueqV
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevIM : memEvalExpr (.var "i") ρ m π = .ok (.u64 iB) := by
    rw [memEvalExpr_var _ _ _ _]
    exact hevI
  have hretM : memEvalProgStmt prog F (.return_ (.var "i")) ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) :=
    memEvalProgStmt_return prog F _ ρ m π _ hevIM
  have hifM : memEvalProgStmt prog F
      (.if_ (.ueq (.var "j") (.stdVecLen "b"))
        (.return_ (.var "i")) .skip) ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) :=
    (memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hueqM).trans hretM
  simp only [vecSearchHit]
  exact hifM

/-- Hit on memory, miss leg: `j != b.size()` skips; memory untouched. -/
theorem memSearchHitSkip (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (lb : List (BitVec 32)) (j : Nat) (jB : BitVec 64)
    (ab tb : Nat) (nb : BitVec 32)
    (hlay_b : layoutLookup π "b" = some (ab, tb))
    (hmem_b : memFind m ab = some ⟨tb, true, nb :: lb⟩)
    (hnb : nb = BitVec.ofNat 32 lb.length)
    (hjN : jB.toNat = j)
    (hb : envLookup ρ "b" = some (.stdVecVal lb))
    (hj : envLookup ρ "j" = some (.u64 jB))
    (hlb64 : lb.length < 2 ^ 64)
    (hne : j ≠ lb.length) :
    memEvalProgStmt prog F vecSearchHit ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
  have hmemLenB : memLoad m ab tb 0 =
      .ok (BitVec.ofNat 32 lb.length) := by
    rw [← hnb]
    exact memLoad_cellsAt m ab tb 0 (nb :: lb) nb hmem_b (by simp)
  have hagB : memEvalExpr (.stdVecLen "b") ρ m π =
      evalExpr (.stdVecLen "b") ρ :=
    memEvalExpr_stdVecLen_hit "b" ρ m π lb ab tb
      hlay_b hb hmemLenB
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 jB) :=
    evalExpr_var_hit _ _ _ hj
  have hiVarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hlenB : (BitVec.ofNat 64 lb.length).toNat = lb.length :=
    ofNat64_toNat _ (by omega)
  have hneB : jB ≠ BitVec.ofNat 64 lb.length := by
    intro hcon
    apply hne
    have h1 := congrArg BitVec.toNat hcon
    rwa [hjN, hlenB] at h1
  have hfb : (jB == BitVec.ofNat 64 lb.length) = false := by
    rw [beq_eq_false_iff_ne]
    exact hneB
  have hueqV : evalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ =
      .ok (.b false) := by
    have hoLenB : evalExpr (.stdVecLen "b") ρ =
        .ok (.u64 (BitVec.ofNat 64 lb.length)) :=
      evalExpr_stdVecLen_some _ _ _ hb
    have h := evalExpr_ueq_u64 (.var "j") (.stdVecLen "b") ρ jB
      (BitVec.ofNat 64 lb.length) hevJ hoLenB
    rwa [hfb] at h
  have hueqM : memEvalExpr (.ueq (.var "j") (.stdVecLen "b")) ρ m π =
      .ok (.b false) :=
    (memEvalExpr_ueq_agree (.var "j") (.stdVecLen "b") ρ m π
      hiVarJ hagB).trans hueqV
  have hskipM : memEvalProgStmt prog F .skip ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
    cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
      memEvalStmtZero, memEvalStmtWith]
  have hifM : memEvalProgStmt prog F
      (.if_ (.ueq (.var "j") (.stdVecLen "b"))
        (.return_ (.var "i")) .skip) ρ m π =
      .ok ((ρ, m, π), .fellThrough) :=
    (memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hueqM).trans hskipM
  simp only [vecSearchHit]
  exact hifM

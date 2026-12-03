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
/- Part: binding + seed + body hits (split from `Circe.Transfer.VecUniqueCopy`, line budget;
`Circe.Transfer.VecUniqueCopy` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecUniqueCopy
import Circe.Specs

/-! ## Binding (closed form) -/

/-- Unique-copy binding pins two snapshots: the shared-borrow
    input at addr `1`, the mut-borrow record at addr `0`
    (tail-first allocation order — the M12 precedent). -/
theorem bindMemArgs_vecUniqueCopy (la lo : List (BitVec 32)) :
    bindMemArgs vecUniqueCopyFunc.args
      [.stdVecVal la, .stdVecVal lo] emptyMem =
      some ([("a", .stdVecVal la), ("out", .stdVecVal lo)],
        (⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lo.length) :: lo⟩)], []⟩ : Mem),
        [("a", 1, 1), ("out", 0, 0)]) := by
  rfl

/-- Unique-copy footprint is two disjoint singletons. -/
theorem oracleNoalias_vecUniqueCopy (la lo : List (BitVec 32)) :
    oracleNoalias vecUniqueCopyFunc
      [.stdVecVal la, .stdVecVal lo] := by
  have hb := bindMemArgs_vecUniqueCopy la lo
  have hn : LayoutNoAlias [("a", 1, 1), ("out", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩


/-! ## Memory seed store -/

/-- Seed store on memory, hit branch: `out` is nonempty, so
    the checked seed store plants `a[0]` at record index 0 in
    lockstep (the `a` block framed across the `out` store). -/
theorem memUniqueCopySeed_hit (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32)) (a0 o0 : BitVec 32)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (ha0 : la[0]? = some a0) (ho0 : lo[0]? = some o0) :
    ∃ ρ' m', memEvalProgStmt prog F vecUniqueCopySeed ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set 0 a0)) ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set 0 a0)⟩ ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  have h0lt : 0 < lo.length := transformRead_lt lo 0 o0 ho0
  have h0N : (BitVec.ofNat 64 0).toNat = 0 := by
    simp [BitVec.toNat_ofNat]
  have hlitM : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ :=
    memEvalExpr_lit _ _ _ _
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have hmemLenO : memLoad m ao to 0 =
      .ok (BitVec.ofNat 32 lo.length) := by
    rw [← hno]
    exact memLoad_cellsAt m ao to 0 (no :: lo) no hmem_o (by simp)
  have hlenM : memEvalExpr (.stdVecLen "out") ρ m π =
      evalExpr (.stdVecLen "out") ρ :=
    memEvalExpr_stdVecLen_hit "out" ρ m π lo ao to
      hlay_o hout hmemLenO
  have hguardV : evalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out")) ρ =
      .ok (.b true) := by
    have hult := evalExpr_ult_u64lit (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 lo.length) (.stdVecLen "out") ρ
      (evalExpr_stdVecLen_some _ _ _ hout)
    have htb : ((BitVec.ofNat 64 0).ult
        (BitVec.ofNat 64 lo.length)) = true := by
      have hlenN : (BitVec.ofNat 64 lo.length).toNat = lo.length := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hlo64
      rw [BitVec.ult_eq_decide, h0N, hlenN]
      exact decide_eq_true (by omega)
    rwa [htb] at hult
  have hguardM : memEvalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out"))
      ρ m π = .ok (.b true) := by
    have hag := memEvalExpr_ult_agree
      (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out") ρ m π
      hlitM hlenM
    rw [hag]; exact hguardV
  have hgetA0 : la[(BitVec.ofNat 64 0).toNat]? = some a0 := by
    rw [h0N]; exact ha0
  have hgetO : lo[(BitVec.ofNat 64 0).toNat]? = some o0 := by
    rw [h0N]; exact ho0
  have hmemA0 : memLoad m aa ta ((BitVec.ofNat 64 0).toNat + 1)
      = .ok a0 :=
    memLoad_cellsAt m aa ta ((BitVec.ofNat 64 0).toNat + 1)
      (na :: la) a0 hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetA0)
  have hatA : evalExpr
      (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ =
      .ok (.i32 a0) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hlitV hgetA0
  have hatM : memEvalExpr
      (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ m π =
      .ok (.i32 a0) := by
    have hag := memEvalExpr_stdVecAt_hit "a"
      (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π la
      (BitVec.ofNat 64 0) a0 aa ta
      hlay_a ha (memEvalExpr_lit _ _ _ _) hlitV
      hmemA0 hgetA0
    rw [hag]; exact hatA
  have hlt₁ : (BitVec.ofNat 64 0).toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem₁⟩ :=
    memStore_cellsAt_pin m ao to a0 hmem_o hlt₁
  have hsetB : lo.set (BitVec.ofNat 64 0).toNat a0
      = lo.set 0 a0 := by rw [h0N]
  rw [hsetB] at hmem₁
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo)
    (.stdVecVal (lo.set (BitVec.ofNat 64 0).toNat a0)) hout
  have hstep_set := memRevVecSet prog F "out"
    (.lit (.u64 (BitVec.ofNat 64 0)))
    (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0))))
    ρ m π (BitVec.ofNat 64 0) a0 ao to lo o0 m₁ ρ₁
    hlitM hatM hout hlay_o hgetO hmstore hu₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to
      ((BitVec.ofNat 64 0).toNat + 1) a0 hmstore haa
    rw [h]; exact hmem_a
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    have h := envLookup_update_miss ρ "a" "out" _ ρ₁
      (show ("a" : String) ≠ "out" by decide) hu₁
    rw [h]; exact ha
  have hupd := envLookup_update_hit _ _ _ _ hu₁
  have hout₁ : envLookup ρ₁ "out"
      = some (.stdVecVal (lo.set 0 a0)) := by
    rwa [hsetB] at hupd
  have hif : memEvalProgStmt prog F
      (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
              (.stdVecLen "out"))
        (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
          (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
        .fail) ρ m π = .ok ((ρ₁, m₁, π), .fellThrough) :=
    (memEvalProgStmt_if_true prog F _ _ _ _ _ _ hguardM).trans
      hstep_set
  have hseed : vecUniqueCopySeed =
      (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
              (.stdVecLen "out"))
        (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
          (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
        .fail) := rfl
  have heval : memEvalProgStmt prog F vecUniqueCopySeed ρ m π =
      .ok ((ρ₁, m₁, π), .fellThrough) := by
    rw [hseed]; exact hif
  exact ⟨ρ₁, m₁, heval, ha₁, hout₁, hmem₁, hmem_a₁⟩

/-- Seed store on memory, short branch: `out` is empty, so the
    checked seed store fails loud. -/
theorem memUniqueCopySeed_short (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32)) (a0 : BitVec 32)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hno : no = BitVec.ofNat 32 lo.length)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (ha0 : la[0]? = some a0) (hmiss : lo[0]? = none) :
    memEvalProgStmt prog F vecUniqueCopySeed ρ m π =
      .error .AssertFail := by
  have hnl : ¬ 0 < lo.length := by
    intro h
    have hsome : lo[0]? = some lo[0] := List.getElem?_eq_getElem h
    rw [hsome] at hmiss
    simp at hmiss
  have h0N : (BitVec.ofNat 64 0).toNat = 0 := by
    simp [BitVec.toNat_ofNat]
  have hlitM : memEvalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ m π =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ :=
    memEvalExpr_lit _ _ _ _
  have hmemLenO : memLoad m ao to 0 =
      .ok (BitVec.ofNat 32 lo.length) := by
    rw [← hno]
    exact memLoad_cellsAt m ao to 0 (no :: lo) no hmem_o (by simp)
  have hlenM : memEvalExpr (.stdVecLen "out") ρ m π =
      evalExpr (.stdVecLen "out") ρ :=
    memEvalExpr_stdVecLen_hit "out" ρ m π lo ao to
      hlay_o hout hmemLenO
  have hguardV : evalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out")) ρ =
      .ok (.b false) := by
    have hult := evalExpr_ult_u64lit (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 lo.length) (.stdVecLen "out") ρ
      (evalExpr_stdVecLen_some _ _ _ hout)
    have hlenN : (BitVec.ofNat 64 lo.length).toNat = lo.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlo64
    have hfb : ((BitVec.ofNat 64 0).ult
        (BitVec.ofNat 64 lo.length)) = false := by
      rw [BitVec.ult_eq_decide, h0N, hlenN]
      exact decide_eq_false (by omega)
    rwa [hfb] at hult
  have hguardM : memEvalExpr
      (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out"))
      ρ m π = .ok (.b false) := by
    have hag := memEvalExpr_ult_agree
      (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out") ρ m π
      hlitM hlenM
    rw [hag]; exact hguardV
  have hfail : memEvalProgStmt prog F .fail ρ m π =
      .error .AssertFail := by
    simpa [memEvalProgStmt] using (memEvalStmtFuel_fail F ρ m π)
  have hseed : vecUniqueCopySeed =
      (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0)))
              (.stdVecLen "out"))
        (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
          (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
        .fail) := rfl
  rw [hseed]
  exact (memEvalProgStmt_if_false prog F _ _ _ _ _ _ hguardM).trans
    hfail

/-! ## Memory body hits -/

/-- One body iteration on memory, keep branch: the reads
    agree with the value side, the keep test fires, the `out`
    guard holds, the survivor stores into the `out` block in
    lockstep (the `a` block framed across the store), and both
    cursors bump. -/
theorem memUniqueCopyBody_keep (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32))
    (r w : Nat) (rB wB : BitVec 64) (y p wOld : BitVec 32)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hno : no = BitVec.ofNat 32 lo.length)
    (haa : aa ≠ ao)
    (hrN : rB.toNat = r) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hrlt : r < la.length) (hw1 : 1 ≤ w)
    (hy : la[r]? = some y) (hp : lo[w - 1]? = some p)
    (hwget : lo[w]? = some wOld)
    (hwlt : w < lo.length)
    (hkeep : (y != p) = true) :
    ∃ ρ' m', memEvalProgStmt prog F vecUniqueCopyBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "out" = some (.stdVecVal (lo.set w y)) ∧
      (∃ rB', envLookup ρ' "r" = some (.u64 rB') ∧ rB'.toNat = r + 1) ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w + 1) ∧
      memFind m' ao = some ⟨to, true, no :: (lo.set w y)⟩ ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  have hrVar : evalExpr (.var "r") ρ = .ok (.u64 rB) :=
    evalExpr_var_hit _ _ _ hr
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hrVarM : memEvalExpr (.var "r") ρ m π = .ok (.u64 rB) :=
    (memEvalExpr_var _ _ _ _).trans hrVar
  have hwVarM : memEvalExpr (.var "w") ρ m π = .ok (.u64 wB) :=
    (memEvalExpr_var _ _ _ _).trans hwVar
  have hgetR : la[rB.toNat]? = some y := by rw [hrN]; exact hy
  have hgetW : lo[wB.toNat]? = some wOld := by rw [hwN]; exact hwget
  have hmemR : memLoad m aa ta (rB.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (rB.toNat + 1) (na :: la) y
      hmem_a (by rw [List.getElem?_cons_succ]; exact hgetR)
  have hat : evalExpr (.stdVecAt "a" (.var "r")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hrVar hgetR
  have hatM_ag : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "r")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "r") ρ m π la rB y aa ta
      hlay_a ha (memEvalExpr_var _ _ _ _) hrVar hmemR hgetR
  have hatM : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      .ok (.i32 y) := by rw [hatM_ag]; exact hat
  have hsub : evalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ =
      .ok (.u64 (wB - 1)) :=
    evalExpr_u64_usub wB 1 (.var "w") ρ hwVar
  have hsubN : (wB - 1).toNat = w - 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hno' : ¬ BitVec.usubOverflow wB 1 := by
      rw [BitVec.usubOverflow, decide_eq_true_eq, hwN, h1]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow hno', hwN, h1]
  have hsubM_ag : memEvalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π =
      evalExpr (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ :=
    memEvalExpr_usub_agree (.var "w") (.lit (.u64 (1 : BitVec 64)))
      ρ m π (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
  have hgetP : lo[(wB - 1).toNat]? = some p := by
    rw [hsubN]; exact hp
  have hmemP : memLoad m ao to ((wB - 1).toNat + 1) = .ok p :=
    memLoad_cellsAt m ao to ((wB - 1).toNat + 1) (no :: lo) p
      hmem_o (by rw [List.getElem?_cons_succ]; exact hgetP)
  have hatP : evalExpr vecUniqueCopyPrev ρ = .ok (.i32 p) := by
    show evalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ = _
    exact evalExpr_stdVecAt_some _ _ _ _ _ _ hout hsub hgetP
  have hatPM_ag : memEvalExpr vecUniqueCopyPrev ρ m π =
      evalExpr vecUniqueCopyPrev ρ := by
    show memEvalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ m π = _
    exact memEvalExpr_stdVecAt_hit "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π lo (wB - 1) p ao to
      hlay_o hout hsubM_ag hsub hmemP hgetP
  have hatPM : memEvalExpr vecUniqueCopyPrev ρ m π =
      .ok (.i32 p) := by rw [hatPM_ag]; exact hatP
  have huneV : evalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ =
      .ok (.b true) := by
    have h := evalExpr_une_i32 (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ y p hat hatP
    rwa [hkeep] at h
  have huneM : memEvalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ m π =
      .ok (.b true) :=
    (memEvalExpr_une_agree (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ m π hatM_ag hatPM_ag).trans huneV
  have hmemLenO : memLoad m ao to 0 =
      .ok (BitVec.ofNat 32 lo.length) := by
    rw [← hno]
    exact memLoad_cellsAt m ao to 0 (no :: lo) no hmem_o (by simp)
  have hlenM : memEvalExpr (.stdVecLen "out") ρ m π =
      evalExpr (.stdVecLen "out") ρ :=
    memEvalExpr_stdVecLen_hit "out" ρ m π lo ao to
      hlay_o hout hmemLenO
  have hguardV : evalExpr (.ult (.var "w") (.stdVecLen "out")) ρ =
      .ok (.b true) := by
    have hlenN : (BitVec.ofNat 64 lo.length).toNat = lo.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlo64
    have hult := evalExpr_ult_u64 (.var "w") (.stdVecLen "out") ρ wB
      (BitVec.ofNat 64 lo.length) hwVar
      (evalExpr_stdVecLen_some _ _ _ hout)
    have htb : (wB.ult (BitVec.ofNat 64 lo.length)) = true := by
      rw [BitVec.ult_eq_decide, hwN, hlenN]
      exact decide_eq_true (by omega)
    rwa [htb] at hult
  have hguardM : memEvalExpr (.ult (.var "w") (.stdVecLen "out"))
      ρ m π = .ok (.b true) := by
    have hag := memEvalExpr_ult_agree (.var "w") (.stdVecLen "out")
      ρ m π (memEvalExpr_var _ _ _ _) hlenM
    rw [hag]; exact hguardV
  have hlt₁ : wB.toNat + 1 < (no :: lo).length := by
    simp only [List.length_cons]
    omega
  obtain ⟨m₁, hmstore, hmem₁⟩ :=
    memStore_cellsAt_pin m ao to y hmem_o hlt₁
  have hsetB : lo.set wB.toNat y = lo.set w y := by rw [hwN]
  rw [hsetB] at hmem₁
  obtain ⟨ρ₁, hu₁⟩ := envUpdate_some_of_lookup ρ "out"
    (.stdVecVal lo) (.stdVecVal (lo.set wB.toNat y)) hout
  have hstep_set := memRevVecSet prog F "out" (.var "w")
    (.stdVecAt "a" (.var "r")) ρ m π wB y ao to lo wOld m₁ ρ₁
    hwVarM hatM hout hlay_o hgetW hmstore hu₁
  have hmem_a₁ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ := by
    have h := memFind_memStore_other m m₁ ao aa to (wB.toNat + 1) y
      hmstore haa
    rw [h]; exact hmem_a
  have ha₁ : envLookup ρ₁ "a" = some (.stdVecVal la) := by
    have h := envLookup_update_miss ρ "a" "out" _ ρ₁
      (show ("a" : String) ≠ "out" by decide) hu₁
    rw [h]; exact ha
  have hr₁ : envLookup ρ₁ "r" = some (.u64 rB) := by
    have h := envLookup_update_miss ρ "r" "out" _ ρ₁
      (show ("r" : String) ≠ "out" by decide) hu₁
    rw [h]; exact hr
  have hwVarM₁ : memEvalExpr (.var "w") ρ₁ m₁ π =
      .ok (.u64 wB) :=
    (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _
        (by rw [envLookup_update_miss _ _ _ _ _
          (show ("w" : String) ≠ "out" by decide) hu₁]; exact hw))
  have hevW : evalExpr (.uadd (.var "w")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ =
      .ok (.u64 (wB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _
        (by rw [envLookup_update_miss _ _ _ _ _
          (show ("w" : String) ≠ "out" by decide) hu₁]; exact hw))
      (by simp [evalExpr, litVal])
  have hevWM : memEvalExpr
      (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π =
      .ok (.u64 (wB + 1)) :=
    (memEvalExpr_uadd_agree (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₁ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevW
  obtain ⟨ρ₂, hu₂⟩ := envUpdate_some_of_lookup ρ₁ "w"
    (.u64 wB) (.u64 (wB + 1))
    (by rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "out" by decide) hu₁]; exact hw)
  have hstep_w := memRevAssign prog F "w"
    (.uadd (.var "w") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₁ m₁ π
    (.u64 (wB + 1)) ρ₂ hevWM hevW hu₂
  have hr₂ : envLookup ρ₂ "r" = some (.u64 rB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("r" : String) ≠ "w" by decide) hu₂]
    exact hr₁
  have ha₂ : envLookup ρ₂ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "w" by decide) hu₂]
    exact ha₁
  have hrVarM₂ : memEvalExpr (.var "r") ρ₂ m₁ π =
      .ok (.u64 rB) := by
    have hr₂' := hr₂
    exact (memEvalExpr_var _ _ _ _).trans
      (evalExpr_var_hit _ _ _ hr₂')
  have hevR : evalExpr (.uadd (.var "r")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ =
      .ok (.u64 (rB + 1)) := by
    have hr₂' := hr₂
    exact evalExpr_uadd_u64 _ _ _ _ _
      (evalExpr_var_hit _ _ _ hr₂') (by simp [evalExpr, litVal])
  have hevRM : memEvalExpr
      (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π =
      .ok (.u64 (rB + 1)) :=
    (memEvalExpr_uadd_agree (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ₂ m₁ π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevR
  obtain ⟨ρ₃, hu₃⟩ := envUpdate_some_of_lookup ρ₂ "r"
    (.u64 rB) (.u64 (rB + 1)) hr₂
  have hstep_r := memRevAssign prog F "r"
    (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ₂ m₁ π
    (.u64 (rB + 1)) ρ₃ hevRM hevR hu₃
  have hout₃ : envLookup ρ₃ "out" =
      some (.stdVecVal (lo.set w y)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "r" by decide) hu₃]
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "w" by decide) hu₂]
    have h := envLookup_update_hit _ _ _ _ hu₁
    rwa [hsetB] at h
  have ha₃ : envLookup ρ₃ "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "r" by decide) hu₃]
    exact ha₂
  have hmem_a₃ : memFind m₁ aa = some ⟨ta, true, na :: la⟩ :=
    hmem_a₁
  have hrN' : (rB + 1).toNat = r + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hrN]
    exact Nat.mod_eq_of_lt (by omega)
  have hwN' : (wB + 1).toNat = w + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hwN]
    exact Nat.mod_eq_of_lt (by omega)
  have hr' : envLookup ρ₃ "r" = some (.u64 (rB + 1)) :=
    envLookup_update_hit _ _ _ _ hu₃
  have hw₂ : envLookup ρ₂ "w" = some (.u64 (wB + 1)) :=
    envLookup_update_hit _ _ _ _ hu₂
  have hw' : envLookup ρ₃ "w" = some (.u64 (wB + 1)) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "r" by decide) hu₃]
    exact hw₂
  have hinner : memEvalProgStmt prog F
      (.if_ (.ult (.var "w") (.stdVecLen "out"))
        (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "a" (.var "r")))
          (.assign "w" (.uadd (.var "w")
            (.lit (.u64 (BitVec.ofNat 64 1))))))
        .fail) ρ m π = .ok ((ρ₂, m₁, π), .fellThrough) := by
    have hthen : memEvalProgStmt prog F
        (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "a" (.var "r")))
          (.assign "w" (.uadd (.var "w")
            (.lit (.u64 (BitVec.ofNat 64 1))))))
        ρ m π = .ok ((ρ₂, m₁, π), .fellThrough) := by
      rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _
        hstep_set, hstep_w]
    exact (memEvalProgStmt_if_true prog F _ _ _ _ _ _
      hguardM).trans hthen
  have hif : memEvalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
        (.if_ (.ult (.var "w") (.stdVecLen "out"))
          (.seq (.vecSet "out" (.var "w")
                  (.stdVecAt "a" (.var "r")))
            (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1))))))
          .fail)
        .skip) ρ m π = .ok ((ρ₂, m₁, π), .fellThrough) :=
    (memEvalProgStmt_if_true prog F _ _ _ _ _ _ huneM).trans hinner
  have hbody : vecUniqueCopyBody =
      (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w")
                    (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail)
          .skip)
        (.assign "r" (.uadd (.var "r")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have heval : memEvalProgStmt prog F vecUniqueCopyBody ρ m π =
      .ok ((ρ₃, m₁, π), .fellThrough) := by
    rw [hbody,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hif,
      hstep_r]
  exact ⟨ρ₃, m₁, heval, ha₃, hout₃, ⟨(rB + 1), hr', hrN'⟩,
    ⟨(wB + 1), hw', hwN'⟩, hmem₁, hmem_a₃⟩

/-- One body iteration on memory, short-`out` branch: the
    `une` test fires but `w` is past the record, so the inner
    guard fails and the loud `.fail` leg fires. -/
theorem memUniqueCopyBody_short (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32))
    (r w : Nat) (rB wB : BitVec 64) (y p : BitVec 32)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hno : no = BitVec.ofNat 32 lo.length)
    (hlo64 : lo.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hrN : rB.toNat = r) (hwN : wB.toNat = w)
    (hrlt : r < la.length) (hw1 : 1 ≤ w)
    (hy : la[r]? = some y) (hp : lo[w - 1]? = some p)
    (hmiss : lo[w]? = none)
    (hkeep : (y != p) = true) :
    memEvalProgStmt prog F vecUniqueCopyBody ρ m π =
      .error .AssertFail := by
  have hrVar : evalExpr (.var "r") ρ = .ok (.u64 rB) :=
    evalExpr_var_hit _ _ _ hr
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hgetR : la[rB.toNat]? = some y := by rw [hrN]; exact hy
  have hsub : evalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ =
      .ok (.u64 (wB - 1)) :=
    evalExpr_u64_usub wB 1 (.var "w") ρ hwVar
  have hsubN : (wB - 1).toNat = w - 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hno' : ¬ BitVec.usubOverflow wB 1 := by
      rw [BitVec.usubOverflow, decide_eq_true_eq, hwN, h1]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow hno', hwN, h1]
  have hgetP : lo[(wB - 1).toNat]? = some p := by
    rw [hsubN]; exact hp
  have hmemR : memLoad m aa ta (rB.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (rB.toNat + 1) (na :: la) y
      hmem_a (by rw [List.getElem?_cons_succ]; exact hgetR)
  have hat : evalExpr (.stdVecAt "a" (.var "r")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hrVar hgetR
  have hatM_ag : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "r")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "r") ρ m π la rB y aa ta
      hlay_a ha (memEvalExpr_var _ _ _ _) hrVar hmemR hgetR
  have hatM : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      .ok (.i32 y) := by rw [hatM_ag]; exact hat
  have hsubM_ag : memEvalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π =
      evalExpr (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ :=
    memEvalExpr_usub_agree (.var "w") (.lit (.u64 (1 : BitVec 64)))
      ρ m π (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
  have hmemP : memLoad m ao to ((wB - 1).toNat + 1) = .ok p :=
    memLoad_cellsAt m ao to ((wB - 1).toNat + 1) (no :: lo) p
      hmem_o (by rw [List.getElem?_cons_succ]; exact hgetP)
  have hatP : evalExpr vecUniqueCopyPrev ρ = .ok (.i32 p) := by
    show evalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ = _
    exact evalExpr_stdVecAt_some _ _ _ _ _ _ hout hsub hgetP
  have hatPM_ag : memEvalExpr vecUniqueCopyPrev ρ m π =
      evalExpr vecUniqueCopyPrev ρ := by
    show memEvalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ m π = _
    exact memEvalExpr_stdVecAt_hit "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π lo (wB - 1) p ao to
      hlay_o hout hsubM_ag hsub hmemP hgetP
  have hatPM : memEvalExpr vecUniqueCopyPrev ρ m π =
      .ok (.i32 p) := by rw [hatPM_ag]; exact hatP
  have huneV : evalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ =
      .ok (.b true) := by
    have h := evalExpr_une_i32 (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ y p hat hatP
    rwa [hkeep] at h
  have huneM : memEvalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ m π =
      .ok (.b true) :=
    (memEvalExpr_une_agree (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ m π hatM_ag hatPM_ag).trans huneV
  have hmemLenO : memLoad m ao to 0 =
      .ok (BitVec.ofNat 32 lo.length) := by
    rw [← hno]
    exact memLoad_cellsAt m ao to 0 (no :: lo) no hmem_o (by simp)
  have hlenM : memEvalExpr (.stdVecLen "out") ρ m π =
      evalExpr (.stdVecLen "out") ρ :=
    memEvalExpr_stdVecLen_hit "out" ρ m π lo ao to
      hlay_o hout hmemLenO
  have hnl : ¬ w < lo.length := by
    intro h
    have hsome : lo[w]? = some lo[w] := List.getElem?_eq_getElem h
    rw [hsome] at hmiss
    simp at hmiss
  have hlenN : (BitVec.ofNat 64 lo.length).toNat = lo.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlo64
  have hguardV : evalExpr (.ult (.var "w") (.stdVecLen "out")) ρ =
      .ok (.b false) := by
    have hwVar' : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
      evalExpr_var_hit _ _ _ hw
    have hult := evalExpr_ult_u64 (.var "w") (.stdVecLen "out") ρ wB
      (BitVec.ofNat 64 lo.length) hwVar'
      (evalExpr_stdVecLen_some _ _ _ hout)
    have hfb : (wB.ult (BitVec.ofNat 64 lo.length)) = false := by
      rw [BitVec.ult_eq_decide, hwN, hlenN]
      exact decide_eq_false (by omega)
    rwa [hfb] at hult
  have hguardM : memEvalExpr (.ult (.var "w") (.stdVecLen "out"))
      ρ m π = .ok (.b false) := by
    have hag := memEvalExpr_ult_agree (.var "w") (.stdVecLen "out")
      ρ m π (memEvalExpr_var _ _ _ _) hlenM
    rw [hag]; exact hguardV
  have hfail : memEvalProgStmt prog F .fail ρ m π =
      .error .AssertFail := by
    simpa [memEvalProgStmt] using (memEvalStmtFuel_fail F ρ m π)
  have hinner : memEvalProgStmt prog F
      (.if_ (.ult (.var "w") (.stdVecLen "out"))
        (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "a" (.var "r")))
          (.assign "w" (.uadd (.var "w")
            (.lit (.u64 (BitVec.ofNat 64 1))))))
        .fail) ρ m π = .error .AssertFail :=
    (memEvalProgStmt_if_false prog F _ _ _ _ _ _ hguardM).trans hfail
  have hif : memEvalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
        (.if_ (.ult (.var "w") (.stdVecLen "out"))
          (.seq (.vecSet "out" (.var "w")
                  (.stdVecAt "a" (.var "r")))
            (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1))))))
          .fail)
        .skip) ρ m π = .error .AssertFail :=
    (memEvalProgStmt_if_true prog F _ _ _ _ _ _ huneM).trans hinner
  have hbody : vecUniqueCopyBody =
      (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w")
                    (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail)
          .skip)
        (.assign "r" (.uadd (.var "r")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  rw [hbody]
  exact memEvalProgStmt_seq_err _ _ _ _ _ _ _ _ hif

/-- One body iteration on memory, drop branch: the `une`
    test against the last recorded survivor fails, the state
    (env and memory) threads untouched, only `r` advances. -/
theorem memUniqueCopyBody_drop (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lo : List (BitVec 32))
    (r w : Nat) (rB wB : BitVec 64) (y p : BitVec 32)
    (aa ao : Nat) (ta to : Nat) (na no : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_o : layoutLookup π "out" = some (ao, to))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hmem_o : memFind m ao = some ⟨to, true, no :: lo⟩)
    (hrN : rB.toNat = r) (hwN : wB.toNat = w)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hout : envLookup ρ "out" = some (.stdVecVal lo))
    (hr : envLookup ρ "r" = some (.u64 rB))
    (hw : envLookup ρ "w" = some (.u64 wB))
    (hrlt : r < la.length) (hw1 : 1 ≤ w)
    (hy : la[r]? = some y) (hp : lo[w - 1]? = some p)
    (hdrop : (y != p) = false) :
    ∃ ρ' m', memEvalProgStmt prog F vecUniqueCopyBody ρ m π =
      .ok ((ρ', m', π), .fellThrough) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "out" = some (.stdVecVal lo) ∧
      (∃ rB', envLookup ρ' "r" = some (.u64 rB') ∧ rB'.toNat = r + 1) ∧
      (∃ wB', envLookup ρ' "w" = some (.u64 wB') ∧ wB'.toNat = w) ∧
      memFind m' ao = some ⟨to, true, no :: lo⟩ ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  have hrVar : evalExpr (.var "r") ρ = .ok (.u64 rB) :=
    evalExpr_var_hit _ _ _ hr
  have hwVar : evalExpr (.var "w") ρ = .ok (.u64 wB) :=
    evalExpr_var_hit _ _ _ hw
  have hrVarM : memEvalExpr (.var "r") ρ m π = .ok (.u64 rB) :=
    (memEvalExpr_var _ _ _ _).trans hrVar
  have hgetR : la[rB.toNat]? = some y := by rw [hrN]; exact hy
  have hsub : evalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ =
      .ok (.u64 (wB - 1)) :=
    evalExpr_u64_usub wB 1 (.var "w") ρ hwVar
  have hsubN : (wB - 1).toNat = w - 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    have hno' : ¬ BitVec.usubOverflow wB 1 := by
      rw [BitVec.usubOverflow, decide_eq_true_eq, hwN, h1]
      omega
    rw [BitVec.toNat_sub_of_not_usubOverflow hno', hwN, h1]
  have hsubM_ag : memEvalExpr (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π =
      evalExpr (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))) ρ :=
    memEvalExpr_usub_agree (.var "w") (.lit (.u64 (1 : BitVec 64)))
      ρ m π (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
  have hgetP : lo[(wB - 1).toNat]? = some p := by
    rw [hsubN]; exact hp
  have hmemR : memLoad m aa ta (rB.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (rB.toNat + 1) (na :: la) y
      hmem_a (by rw [List.getElem?_cons_succ]; exact hgetR)
  have hat : evalExpr (.stdVecAt "a" (.var "r")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hrVar hgetR
  have hatM_ag : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "r")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "r") ρ m π la rB y aa ta
      hlay_a ha (memEvalExpr_var _ _ _ _) hrVar hmemR hgetR
  have hatM : memEvalExpr (.stdVecAt "a" (.var "r")) ρ m π =
      .ok (.i32 y) := by rw [hatM_ag]; exact hat
  have hmemP : memLoad m ao to ((wB - 1).toNat + 1) = .ok p :=
    memLoad_cellsAt m ao to ((wB - 1).toNat + 1) (no :: lo) p
      hmem_o (by rw [List.getElem?_cons_succ]; exact hgetP)
  have hatP : evalExpr vecUniqueCopyPrev ρ = .ok (.i32 p) := by
    show evalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ = _
    exact evalExpr_stdVecAt_some _ _ _ _ _ _ hout hsub hgetP
  have hatPM_ag : memEvalExpr vecUniqueCopyPrev ρ m π =
      evalExpr vecUniqueCopyPrev ρ := by
    show memEvalExpr (.stdVecAt "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64))))) ρ m π = _
    exact memEvalExpr_stdVecAt_hit "out" (.usub (.var "w")
      (.lit (.u64 (1 : BitVec 64)))) ρ m π lo (wB - 1) p ao to
      hlay_o hout hsubM_ag hsub hmemP hgetP
  have hatPM : memEvalExpr vecUniqueCopyPrev ρ m π =
      .ok (.i32 p) := by rw [hatPM_ag]; exact hatP
  have huneV : evalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ =
      .ok (.b false) := by
    have h := evalExpr_une_i32 (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ y p hat hatP
    rwa [hdrop] at h
  have huneM : memEvalExpr
      (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev) ρ m π =
      .ok (.b false) :=
    (memEvalExpr_une_agree (.stdVecAt "a" (.var "r"))
      vecUniqueCopyPrev ρ m π hatM_ag hatPM_ag).trans huneV
  have hskipV : memEvalProgStmt prog F .skip ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
    simpa [memEvalProgStmt] using
      (show memEvalStmtFuel F .skip ρ m π =
        .ok ((ρ, m, π), .fellThrough) by
        cases F <;> simp [memEvalStmtFuel, memEvalStmtZero,
          memEvalStmtWith])
  have hif : memEvalProgStmt prog F
      (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
        (.if_ (.ult (.var "w") (.stdVecLen "out"))
          (.seq (.vecSet "out" (.var "w")
                  (.stdVecAt "a" (.var "r")))
            (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1))))))
          .fail)
        .skip) ρ m π = .ok ((ρ, m, π), .fellThrough) :=
    (memEvalProgStmt_if_false prog F _ _ _ _ _ _ huneM).trans hskipV
  have hevR : evalExpr (.uadd (.var "r")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
      .ok (.u64 (rB + 1)) := by
    have hrVar' := hrVar
    exact evalExpr_uadd_u64 _ _ _ _ _
      hrVar' (by simp [evalExpr, litVal])
  have hevRM : memEvalExpr
      (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π =
      .ok (.u64 (rB + 1)) :=
    (memEvalExpr_uadd_agree (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ m π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevR
  obtain ⟨ρ', hu⟩ := envUpdate_some_of_lookup ρ "r"
    (.u64 rB) (.u64 (rB + 1)) hr
  have hstep_r := memRevAssign prog F "r"
    (.uadd (.var "r") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π
    (.u64 (rB + 1)) ρ' hevRM hevR hu
  have hout' : envLookup ρ' "out" = some (.stdVecVal lo) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("out" : String) ≠ "r" by decide) hu]
    exact hout
  have ha' : envLookup ρ' "a" = some (.stdVecVal la) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "r" by decide) hu]
    exact ha
  have hw' : envLookup ρ' "w" = some (.u64 wB) := by
    rw [envLookup_update_miss _ _ _ _ _
      (show ("w" : String) ≠ "r" by decide) hu]
    exact hw
  have hrN' : (rB + 1).toNat = r + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hrN]
    exact Nat.mod_eq_of_lt (by omega)
  have hr' : envLookup ρ' "r" = some (.u64 (rB + 1)) :=
    envLookup_update_hit _ _ _ _ hu
  have hbody : vecUniqueCopyBody =
      (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w")
                    (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail)
          .skip)
        (.assign "r" (.uadd (.var "r")
          (.lit (.u64 (BitVec.ofNat 64 1)))))) := rfl
  have heval : memEvalProgStmt prog F vecUniqueCopyBody ρ m π =
      .ok ((ρ', m, π), .fellThrough) := by
    rw [hbody,
      memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hif,
      hstep_r]
  exact ⟨ρ', m, heval, ha', hout', ⟨(rB + 1), hr', hrN'⟩,
    ⟨wB, hw', hwN⟩, hmem_o, hmem_a⟩


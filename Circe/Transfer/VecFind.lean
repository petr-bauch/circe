/-
Circe.Transfer.VecFind — mem transfer for first-occurrence query
(`vec_find`, the `std::find` idiom; P2-M21).

Mem-level mirrors of the eval-level equations in
`Circe.Emit.VecFind`: the single `sharedBorrow` input pins a
reified snapshot (length word up front, elements behind) while
the owned scalar threads the environment; inline `stdVecAt`
reads go through `memEvalExpr_stdVecAt_hit`, the single `ult`
guard through `memEvalExpr_ult_agree`, and the cursor bump
through `memRevAssign`. Nothing writes memory, so the loop
re-inducts over `(ρ, m, π)` with `m`/`π` fixed and only the
cursor moving. Entries close against the forward contract; the
closing spec ties the `u64` result to the independent oracle
(`findIndex` in `Circe.Emit.VecFind`).
-/
import Circe.Transfer.VecMismatch
import Circe.Emit.VecFind

/-! ## Binding (closed form) -/

/-- Find binding pins one snapshot: the shared-borrow input at
    addr `0`; the owned scalar allocates nothing. -/
theorem bindMemArgs_vecFind (la : List (BitVec 32)) (x : BitVec 32) :
    bindMemArgs vecFindFunc.args
      [.stdVecVal la, .i32 x] emptyMem =
      some ([("a", .stdVecVal la), ("x", .i32 x)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 la.length) :: la⟩)], []⟩,
        [("a", 0, 0)]) := by
  rfl

/-- Find footprint is a single disjoint singleton. -/
theorem oracleNoalias_vecFind (la : List (BitVec 32)) (x : BitVec 32) :
    oracleNoalias vecFindFunc
      [.stdVecVal la, .i32 x] := by
  have hb := bindMemArgs_vecFind la x
  have hn : LayoutNoAlias [("a", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## Guard agreement (memory/eval) -/

/-- The single `ult` guard agrees on memory: the bound reads
    through its length word, and both sides take the same leg. -/
theorem memFindGuard_agree
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (x : BitVec 32) (i : Nat)
    (iB : BitVec 64)
    (aa ta : Nat) (na : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hi : envLookup ρ "i" = some (.u64 iB)) :
    memEvalExpr findGuard ρ m π = evalExpr findGuard ρ := by
  have hmemLen : memLoad m aa ta 0 =
      .ok (BitVec.ofNat 32 la.length) := by
    rw [← hna]
    exact memLoad_cellsAt m aa ta 0 (na :: la) na hmem_a (by simp)
  have hag : memEvalExpr (.ult (.var "i") (.stdVecLen "a")) ρ m π =
      evalExpr (.ult (.var "i") (.stdVecLen "a")) ρ :=
    memEvalExpr_ult_agree (.var "i") (.stdVecLen "a") ρ m π
      (memEvalExpr_var _ _ _ _)
      (memEvalExpr_stdVecLen_hit "a" ρ m π la aa ta
        hlay_a ha hmemLen)
  simp only [findGuard]
  exact hag

/-! ## Memory body hits -/

/-- One body iteration on memory, miss leg: the read agrees
    with the value side, the `ueq` is false, and only the `i`
    cursor bumps (memory untouched). -/
theorem memFindBody_bump (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (x : BitVec 32) (i : Nat)
    (iB : BitVec 64) (y : BitVec 32)
    (aa ta : Nat) (na : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hlt : i < la.length)
    (hget : la[i]? = some y)
    (hdrop : (x == y) = false) :
    ∃ ρ', memEvalProgStmt prog F vecFindBody ρ m π =
      .ok ((ρ', m, π), .fellThrough) ∧
      envLookup ρ' "i" = some (.u64 (iB + 1)) ∧
      (iB + 1).toNat = i + 1 ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "x" = some (.i32 x) := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hxVar : evalExpr (.var "x") ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hx
  have hxVarA : memEvalExpr (.var "x") ρ m π = evalExpr (.var "x") ρ :=
    memEvalExpr_var _ _ _ _
  have hget' : la[iB.toNat]? = some y := by rw [hiN]; exact hget
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hget')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB y aa ta
      hlay_a ha hiVarA hiVar hmemAi hget'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hget'
  have hueqV : evalExpr
      (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
      ρ = .ok (.b false) := by
    have e := evalExpr_ueq_i32 _ _ _ _ _ hatA hxVar
    rw [Bool.beq_comm] at e
    rwa [hdrop] at e
  have hueqM : memEvalExpr
      (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
      ρ m π = .ok (.b false) :=
    (memEvalExpr_ueq_agree _ _ _ _ _ hagA hxVarA).trans hueqV
  have hskipM : memEvalProgStmt prog F .skip ρ m π =
      .ok ((ρ, m, π), .fellThrough) := by
    cases F <;> simp [memEvalProgStmt, memEvalStmtFuel,
      memEvalStmtZero, memEvalStmtWith]
  have hif : memEvalProgStmt prog F
      (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
        (.return_ (.var "i")) .skip) ρ m π =
      .ok ((ρ, m, π), .fellThrough) :=
    (memEvalProgStmt_if_false _ _ _ _ _ _ _ _ hueqM).trans hskipM
  have hevI : evalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hiVar (by simp [evalExpr, litVal])
  have hevIM : memEvalExpr
      (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π =
      .ok (.u64 (iB + 1)) :=
    (memEvalExpr_uadd_agree (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))
      ρ m π (memEvalExpr_var _ _ _ _)
      (memEvalExpr_lit _ _ _ _)).trans hevI
  obtain ⟨ρ', hu⟩ := envUpdate_some_of_lookup ρ "i"
    (.u64 iB) (.u64 (iB + 1)) hi
  have hstep := memRevAssign prog F "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))) ρ m π
    (.u64 (iB + 1)) ρ' hevIM hevI hu
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  have hbody : memEvalProgStmt prog F vecFindBody ρ m π =
      .ok ((ρ', m, π), .fellThrough) := by
    simp only [vecFindBody]
    rw [memEvalProgStmt_seq_fallthrough prog F _ _ ρ m π ρ m π hif]
    exact hstep
  refine ⟨ρ', hbody, ?_, hiN', ?_, ?_⟩
  · rw [envLookup_update_hit _ _ _ _ hu]
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "i" by decide) hu]
    exact ha
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("x" : String) ≠ "i" by decide) hu]
    exact hx

/-- One body iteration on memory, hit leg: the read agrees with
    the value side, the `ueq` is true, and the body returns the
    cursor; the trailing bump never runs. -/
theorem memFindBody_return (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (x : BitVec 32) (i : Nat)
    (iB : BitVec 64) (y : BitVec 32)
    (aa ta : Nat) (na : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hget : la[i]? = some y)
    (htru : (x == y) = true) :
    memEvalProgStmt prog F vecFindBody ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) := by
  have hiVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hiVarA : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hxVar : evalExpr (.var "x") ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hx
  have hxVarA : memEvalExpr (.var "x") ρ m π = evalExpr (.var "x") ρ :=
    memEvalExpr_var _ _ _ _
  have hget' : la[iB.toNat]? = some y := by rw [hiN]; exact hget
  have hmemAi : memLoad m aa ta (iB.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (iB.toNat + 1) (na :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hget')
  have hagA : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la iB y aa ta
      hlay_a ha hiVarA hiVar hmemAi hget'
  have hatA : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hiVar hget'
  have hueqV : evalExpr
      (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
      ρ = .ok (.b true) := by
    have e := evalExpr_ueq_i32 _ _ _ _ _ hatA hxVar
    rw [Bool.beq_comm] at e
    rwa [htru] at e
  have hueqM : memEvalExpr
      (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
      ρ m π = .ok (.b true) :=
    (memEvalExpr_ueq_agree _ _ _ _ _ hagA hxVarA).trans hueqV
  have hiVarM : memEvalExpr (.var "i") ρ m π = .ok (.u64 iB) := by
    rw [hiVarA]; exact hiVar
  have hretM : memEvalProgStmt prog F (.return_ (.var "i")) ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) :=
    memEvalProgStmt_return prog F _ ρ m π _ hiVarM
  have hifM : memEvalProgStmt prog F
      (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
        (.return_ (.var "i")) .skip) ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) :=
    (memEvalProgStmt_if_true _ _ _ _ _ _ _ _ hueqM).trans hretM
  have hseq : memEvalProgStmt prog F vecFindBody ρ m π =
      .ok ((ρ, m, π), .returned (.u64 iB)) := by
    simp only [vecFindBody]
    exact memEvalProgStmt_seq_returned prog F _ _ ρ m π
      ρ m π (.u64 iB) hifM
  exact hseq

/-! ## Memory loop agreement -/

/-- Memory loop agreement: the loop either falls through having
    advanced the cursor, or returns the position early. Memory is
    untouched throughout. -/
theorem memFindLoop_ok (prog : Prog) (F G : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la : List (BitVec 32)) (x : BitVec 32) (i r : Nat) (iB : BitVec 64)
    (aa ta : Nat) (na : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hmem_a : memFind m aa = some ⟨ta, true, na :: la⟩)
    (hna : na = BitVec.ofNat 32 la.length)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hF : la.length - i ≤ F)
    (hG : la.length - i ≤ G)
    (hfwd : findFwd la x G i = .ok r) :
    ∃ ρ' m' out, memEvalProgStmt prog F vecFindLoop ρ m π =
      .ok ((ρ', m', π), out) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "x" = some (.i32 x) ∧
      (∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = r ∧
        (out = .fellThrough ∨ out = .returned (.u64 iB'))) ∧
      memFind m' aa = some ⟨ta, true, na :: la⟩ := by
  induction F generalizing G ρ m i iB r with
  | zero =>
    have hge : la.length ≤ i := by omega
    have hguardV : evalExpr findGuard ρ = .ok (.b false) :=
      findGuard_eval_false ρ la i iB hiN ha hi hla64 hge
    have hguardM : memEvalExpr findGuard ρ m π = .ok (.b false) :=
      (memFindGuard_agree ρ m π la x i iB aa ta na
        hlay_a hmem_a hna hiN hla64 ha hi).trans hguardV
    have hexit : memEvalProgStmt prog 0 vecFindLoop ρ m π =
        .ok ((ρ, m, π), .fellThrough) :=
      memEvalProgStmt_while_false prog 0 _ _ _ _ _ hguardM
    have hdrop : la.drop i = [] := by
      rw [List.drop_eq_nil_of_le]
      omega
    have e1 := findFwd_eq la x G i
      (by simp only [List.length_drop]; exact hG)
    rw [hdrop, findIndex_nil] at e1
    have hir : r = i := by
      have h := hfwd.symm.trans e1
      simpa using h
    exact ⟨ρ, m, .fellThrough, hexit, ha, hx, ⟨iB, hi, by omega, Or.inl rfl⟩, hmem_a⟩
  | succ F ih =>
    by_cases hlt : i < la.length
    · obtain ⟨y, hget⟩ : ∃ y, la[i]? = some y :=
        ⟨la[i]'hlt, List.getElem?_eq_getElem hlt⟩
      have hguardV : evalExpr findGuard ρ = .ok (.b true) :=
        findGuard_eval_true ρ la i iB hiN ha hi hla64 hlt
      have hguardM : memEvalExpr findGuard ρ m π =
          .ok (.b true) :=
        (memFindGuard_agree ρ m π la x i iB aa ta na
          hlay_a hmem_a hna hiN hla64 ha hi).trans hguardV
      by_cases heq : x == y
      · -- Equal heads: return the cursor.
        have htru : (x == y) = true := heq
        have hbodyret : memEvalProgStmt prog F vecFindBody ρ m π =
            .ok ((ρ, m, π), .returned (.u64 iB)) :=
          memFindBody_return prog F ρ m π la x i iB y
            aa ta na hlay_a hmem_a hiN ha hx hi hget htru
        have hdone : memEvalProgStmt prog (F + 1) vecFindLoop
            ρ m π = .ok ((ρ, m, π), .returned (.u64 iB)) := by
          cir_unfold_prog (vecFindLoop, prog, F, hguardM, hbodyret)
        have e1 := findFwd_eq la x G i
          (by simp only [List.length_drop]; exact hG)
        rw [drop_eq_cons_of_getElem hget, findIndex_cons,
          ite_eq_left heq] at e1
        have hir : r = i := by
          have h := hfwd.symm.trans e1
          simpa using h
        exact ⟨ρ, m, .returned (.u64 iB), hdone, ha, hx, ⟨iB, hi, by omega, Or.inr rfl⟩, hmem_a⟩
      · -- Unequal heads: bump and continue.
        have hdrop : (x == y) = false := by simpa using heq
        cir_fuel_step (F, G,
          (la.length - (i + 1)))
        obtain ⟨ρ₁, hbody, hiB₁, hiN₁, ha₁, hx₁⟩ :=
          memFindBody_bump prog F ρ m π la x i iB y
            aa ta na hlay_a hmem_a hna hiN hla64 ha hx hi
            hlt hget hdrop
        have e1 := findFwd_eq la x (G' + 1) i
          (by simp only [List.length_drop]; exact hG)
        rw [drop_eq_cons_of_getElem hget, findIndex_cons,
          ite_eq_right heq] at e1
        have e2 := findFwd_eq la x G' (i + 1)
          (by simp only [List.length_drop]; exact hG')
        have hfwd' : findFwd la x G' (i + 1) = .ok r := by
          rw [e2]
          have h := hfwd.symm.trans e1
          have hrr : r = (i + 1) +
              findIndex x (la.drop (i + 1)) := by
            simpa [Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using h
          rw [hrr]
        have ihapp :=
          ih G' ρ₁ m (i + 1) r (iB + 1)
            hmem_a hiN₁ ha₁ hx₁ hiB₁ hF' hG' hfwd'
        obtain ⟨ρ', ih1⟩ := ihapp
        obtain ⟨m', ih2⟩ := ih1
        obtain ⟨out, hloop, ha', hx', ih3, hmem_a'⟩ := ih2
        cases ih3 with
        | intro iB' ih4 =>
          cases ih4 with
          | intro hiB' ih5 =>
            cases ih5 with
            | intro hr' hout =>
        refine ⟨ρ', m', out, ?_, ha', hx',
          ⟨iB', hiB', hr', hout⟩, hmem_a'⟩
        have hwhile : memEvalProgStmt prog (F + 1) vecFindLoop
            ρ m π =
            memEvalProgStmt prog F vecFindLoop ρ₁ m π := by
          cir_unfold_prog (vecFindLoop, prog, F, hguardM, hbody)
        rw [hwhile]
        exact hloop
    · -- Exhausted: exit, tail returns `i`.
      have hge : la.length ≤ i := by omega
      have hguardV : evalExpr findGuard ρ = .ok (.b false) :=
        findGuard_eval_false ρ la i iB hiN ha hi hla64 hge
      have hguardM : memEvalExpr findGuard ρ m π =
          .ok (.b false) :=
        (memFindGuard_agree ρ m π la x i iB aa ta na
          hlay_a hmem_a hna hiN hla64 ha hi).trans hguardV
      have hexit : memEvalProgStmt prog (F + 1) vecFindLoop ρ m π =
          .ok ((ρ, m, π), .fellThrough) :=
        memEvalProgStmt_while_false prog (F + 1) _ _ _ _ _ hguardM
      have hdrop : la.drop i = [] := by
        rw [List.drop_eq_nil_of_le]
        omega
      have e1 := findFwd_eq la x G i
        (by simp only [List.length_drop]; exact hG)
      rw [hdrop, findIndex_nil] at e1
      have hir : r = i := by
        have h := hfwd.symm.trans e1
        simpa using h
      exact ⟨ρ, m, .fellThrough, hexit, ha, hx, ⟨iB, hi, by omega, Or.inl rfl⟩, hmem_a⟩

/-! ## Value entry -/

/-- Value entry: prelude binds the cursor, the loop runs, and either
    the tail return or the early return delivers the forward value. -/
theorem evalProgFunc_vecFind_ok (F : Nat)
    (la : List (BitVec 32)) (x : BitVec 32) (r : Nat)
    (hla64 : la.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hfwd : findFwd la x (la.length + 1) 0 = .ok r) :
    evalProgFunc vecFindProg F vecFindFunc
      [.stdVecVal la, .i32 x] =
      .ok (.u64 (BitVec.ofNat 64 r)) := by
  have hbind : bindArgs vecFindFunc.args
      [.stdVecVal la, .i32 x] =
      some [("a", .stdVecVal la), ("x", .i32 x)] := rfl
  have hbody : vecFindFunc.body =
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq vecFindLoop
          (.return_ (.var "i")))) := rfl
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("x", .i32 x)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletI := revLet vecFindProg F "i" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal la), ("x", .i32 x)]
    (.u64 (BitVec.ofNat 64 0)) hlitV
  have henv : envExtend [("a", .stdVecVal la), ("x", .i32 x)]
      "i" (.u64 (BitVec.ofNat 64 0)) =
      mkVecFindEnv la x (BitVec.ofNat 64 0) := rfl
  have hv0N : (BitVec.ofNat 64 0).toNat = 0 := by
    rw [BitVec.toNat_ofNat]
  have ha₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "a" =
      some (.stdVecVal la) := by
    rw [henv]; exact mkVecFindEnv_a _ _ _
  have hx₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "x" =
      some (.i32 x) := by
    rw [henv]; exact mkVecFindEnv_x _ _ _
  have hi₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "i" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkVecFindEnv_i _ _ _
  have hF' : la.length - 0 ≤ F := by omega
  have hG' : la.length - 0 ≤
      la.length + 1 := by omega
  obtain ⟨ρ', out, hloop, ha', hx', iB', hiB', hr', hout⟩ :=
    vecFindLoop_ok F (la.length + 1) vecFindProg
      (envExtend [("a", .stdVecVal la), ("x", .i32 x)]
        "i" (.u64 (BitVec.ofNat 64 0)))
      la x 0 r (BitVec.ofNat 64 0) hv0N hla64
      ha₃ hx₃ hi₃ hF' hG' hfwd
  have hrw : r = findIndex x la := by
    have e1 := findFwd_eq la x (la.length + 1) 0
      (by simp only [List.length_drop]; omega)
    have h := hfwd.symm.trans e1
    simpa using h
  have hr64 : r < 2 ^ 64 := by
    have hle := findIndex_le_length x la
    omega
  have hiB'eq : iB' = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq
    rw [hr', BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hr64).symm
  subst hiB'eq
  have hevI' : evalExpr (.var "i") ρ' =
      .ok (.u64 (BitVec.ofNat 64 r)) :=
    evalExpr_var_hit _ _ _ hiB'
  simp only [evalProgFunc, hbind, hbody]
  rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hletI]
  cases hout with
  | inl hfall =>
    rw [hfall] at hloop
    have hret := evalProgStmt_return vecFindProg F (.var "i") ρ'
      (.u64 (BitVec.ofNat 64 r)) hevI'
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hloop, hret]
  | inr hret' =>
    rw [hret'] at hloop
    have hseq : evalProgStmt vecFindProg F
        (.seq vecFindLoop (.return_ (.var "i")))
        (envExtend [("a", .stdVecVal la), ("x", .i32 x)]
          "i" (.u64 (BitVec.ofNat 64 0))) =
        .ok (ρ', .returned (.u64 (BitVec.ofNat 64 r))) :=
      evalProgStmt_seq_returned vecFindProg F _ _ _ _ _ hloop
    rw [hseq]

/-! ## Memory entry -/

/-- Memory entry: same prelude on the pinned block, the memory
    loop, and the `i` return. -/
theorem memEvalProgFunc_vecFind_ok (F : Nat)
    (la : List (BitVec 32)) (x : BitVec 32) (r : Nat)
    (hla64 : la.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hfwd : findFwd la x (la.length + 1) 0 = .ok r) :
    memEvalProgFunc vecFindProg F vecFindFunc
      [.stdVecVal la, .i32 x] =
      .ok (.u64 (BitVec.ofNat 64 r)) := by
  have hbind := bindMemArgs_vecFind la x
  have hbody : vecFindFunc.body =
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        (.seq vecFindLoop
          (.return_ (.var "i")))) := rfl
  have hmem_a₀ : memFind
      ⟨1, [(0, ⟨0, true,
        (BitVec.ofNat 32 la.length) :: la⟩)], []⟩ 0 =
      some ⟨0, true, (BitVec.ofNat 32 la.length) :: la⟩ :=
    memFind_cons_hit _ _ _ _ _
  have hlay_a₀ : layoutLookup [("a", 0, 0)]
      "a" = some (0, 0) := by simp [layoutLookup]
  have hlitM : memEvalExpr
      (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("x", .i32 x)]
      ⟨1, [(0, ⟨0, true,
        (BitVec.ofNat 32 la.length) :: la⟩)], []⟩
      [("a", 0, 0)] =
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
        [("a", .stdVecVal la), ("x", .i32 x)] :=
    memEvalExpr_lit _ _ _ _
  have hlitV : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      [("a", .stdVecVal la), ("x", .i32 x)] =
      .ok (.u64 (BitVec.ofNat 64 0)) := by simp [evalExpr, litVal]
  have hletI := memRevLet vecFindProg F "i" (.u 64)
    (.lit (.u64 (BitVec.ofNat 64 0)))
    [("a", .stdVecVal la), ("x", .i32 x)]
    ⟨1, [(0, ⟨0, true,
      (BitVec.ofNat 32 la.length) :: la⟩)], []⟩
    [("a", 0, 0)]
    (.u64 (BitVec.ofNat 64 0))
    (by intro se h; cases h) (by intro se h; cases h)
    (by intro ce h; cases h) (by intro h; cases h) hlitM hlitV
  have henv : envExtend [("a", .stdVecVal la), ("x", .i32 x)]
      "i" (.u64 (BitVec.ofNat 64 0)) =
      mkVecFindEnv la x (BitVec.ofNat 64 0) := rfl
  have hv0N : (BitVec.ofNat 64 0).toNat = 0 := by
    rw [BitVec.toNat_ofNat]
  have ha₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "a" =
      some (.stdVecVal la) := by
    rw [henv]; exact mkVecFindEnv_a _ _ _
  have hx₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "x" =
      some (.i32 x) := by
    rw [henv]; exact mkVecFindEnv_x _ _ _
  have hi₃ : envLookup (envExtend [("a", .stdVecVal la),
      ("x", .i32 x)] "i" (.u64 (BitVec.ofNat 64 0))) "i" =
      some (.u64 (BitVec.ofNat 64 0)) := by
    rw [henv]; exact mkVecFindEnv_i _ _ _
  have hF' : la.length - 0 ≤ F := by omega
  have hG' : la.length - 0 ≤
      la.length + 1 := by omega
  have ihapp :=
    memFindLoop_ok vecFindProg F (la.length + 1)
      (envExtend [("a", .stdVecVal la), ("x", .i32 x)]
        "i" (.u64 (BitVec.ofNat 64 0)))
      ⟨1, [(0, ⟨0, true,
        (BitVec.ofNat 32 la.length) :: la⟩)], []⟩
      [("a", 0, 0)]
      la x 0 r (BitVec.ofNat 64 0) 0 0
      (BitVec.ofNat 32 la.length)
      hlay_a₀ hmem_a₀ rfl hv0N hla64
      ha₃ hx₃ hi₃ hF' hG' hfwd
  obtain ⟨ρ', m', out, hloop, ha', hx',
      ⟨iB', hiB', hr', hout⟩, hmem_a'⟩ := ihapp
  have hrw : r = findIndex x la := by
    have e1 := findFwd_eq la x (la.length + 1) 0
      (by simp only [List.length_drop]; omega)
    have h := hfwd.symm.trans e1
    simpa using h
  have hr64 : r < 2 ^ 64 := by
    have hle := findIndex_le_length x la
    omega
  have hiB'eq : iB' = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq
    rw [hr', BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hr64).symm
  subst hiB'eq
  have hevI'V : evalExpr (.var "i") ρ' =
      .ok (.u64 (BitVec.ofNat 64 r)) :=
    evalExpr_var_hit _ _ _ hiB'
  have hevI' : memEvalExpr (.var "i") ρ' m' [("a", 0, 0)] =
      .ok (.u64 (BitVec.ofNat 64 r)) :=
    (memEvalExpr_var _ _ _ _).trans hevI'V
  have hret := memEvalProgStmt_return vecFindProg F
    (.var "i") ρ' m' [("a", 0, 0)]
    (.u64 (BitVec.ofNat 64 r)) hevI'
  simp only [memEvalProgFunc, hbind, hbody]
  rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hletI]
  cases hout with
  | inl hfall =>
    rw [hfall] at hloop
    rw [memEvalProgStmt_seq_fallthrough _ _ _ _ _ _ _ _ _ _ hloop,
      hret]
  | inr hret' =>
    rw [hret'] at hloop
    have hseq : memEvalProgStmt vecFindProg F
        (.seq vecFindLoop (.return_ (.var "i")))
        (envExtend [("a", .stdVecVal la), ("x", .i32 x)]
          "i" (.u64 (BitVec.ofNat 64 0)))
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 la.length) :: la⟩)], []⟩
        [("a", 0, 0)] =
        .ok ((ρ', m', [("a", 0, 0)]),
          .returned (.u64 (BitVec.ofNat 64 r))) :=
      memEvalProgStmt_seq_returned vecFindProg F _ _ _ _ _ _ _ _
        (.u64 (BitVec.ofNat 64 r)) hloop
    rw [hseq]

/-! ## Transfer (`memEval = Eval`) -/

/-- Transfer for `vec_find`: memory evaluation agrees with value
    evaluation on a successful scan. -/
theorem memTransferProg_vecFind_ok (F : Nat)
    (la : List (BitVec 32)) (x : BitVec 32) (r : Nat)
    (hla64 : la.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hfwd : findFwd la x (la.length + 1) 0 = .ok r)
    (_h : oracleNoalias vecFindFunc
      [.stdVecVal la, .i32 x]) :
    memEvalProgFunc vecFindProg F vecFindFunc
      [.stdVecVal la, .i32 x] =
      evalProgFunc vecFindProg F vecFindFunc
        [.stdVecVal la, .i32 x] := by
  rw [memEvalProgFunc_vecFind_ok F la x r
    hla64 hF hfwd,
    evalProgFunc_vecFind_ok F la x r
    hla64 hF hfwd]

/-! ## Closing spec (against the independent oracle) -/

/-- Closing find contract (P2-M21): a successful run returns the
    oracle position — the first index holding `x`, or the length
    when absent. -/
theorem evalProgFunc_vecFind_spec_ok (F : Nat)
    (la : List (BitVec 32)) (x : BitVec 32)
    (hla64 : la.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F) :
    evalProgFunc vecFindProg F vecFindFunc
      [.stdVecVal la, .i32 x] =
      .ok (.u64 (BitVec.ofNat 64 (findIndex x la))) := by
  have hfwd := findFwd_eq la x (la.length + 1) 0
    (by simp only [List.length_drop]; omega)
  have heval := evalProgFunc_vecFind_ok F la x _ hla64 hF hfwd
  simpa using heval

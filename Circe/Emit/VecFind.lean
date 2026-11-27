import Circe.Emit.VecMismatch

/-! P2-M21: first-occurrence query of a value in one read-only
`std::vector<int>` (`std::find` idiom) — the simplest query: one
loop, one `ult` guard, one equality test, early return. Single
cursor `i` walks the input; the first element equal to `x`
returns the position at once, exhaustion returns `a.size()`.
The owned-scalar second parameter is the one new admission
wrinkle (no new CoreIR surface). No writes, no records, no
loud leg on valid inputs. -/

/-- Find entry name (mangled, as captured). -/
def vecFindName : String :=
  "_Z8vec_findRKSt6vectorIiSaIiEEi"

/-- Loop guard: `i < a.size()` (single `ult`, no short-circuit). -/
def findGuard : CExpr :=
  .ult (.var "i") (.stdVecLen "a")

/-- Loop body: an equal head returns the position at once;
    otherwise the single cursor bumps. -/
def vecFindBody : CStmt :=
  (.seq (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
            (.return_ (.var "i"))
            .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The find scan loop. -/
def vecFindLoop : CStmt :=
  .while_ findGuard vecFindBody

/-- Whole function: cursor from zero, tail returns `i`
    (the exhausted length). -/
def vecFindFunc : Func :=
  ⟨vecFindName,
   [{ name := "a", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "x", ty := .i 32, role := .owned }],
   .u 64,
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecFindLoop
       (.return_ (.var "i"))))⟩

/-- Program over which the entry evaluates (no callees). -/
abbrev vecFindProg : Prog := [vecFindFunc]

/-! ## Loop environment -/

/-- Loop environment (borrowed words + sought value + `u64`
    cursor), in prelude `let_` cons order (`i` over `[a, x]`,
    so the entry bridge is `rfl`). -/
def mkVecFindEnv (la : List (BitVec 32)) (x : BitVec 32)
    (i : BitVec 64) : Env :=
  [("i", .u64 i),
   ("a", .stdVecVal la), ("x", .i32 x)]

theorem mkVecFindEnv_a (la : List (BitVec 32)) (x : BitVec 32)
    (i : BitVec 64) :
    envLookup (mkVecFindEnv la x i) "a" = some (.stdVecVal la) := by
  simp [mkVecFindEnv, envLookup]

theorem mkVecFindEnv_x (la : List (BitVec 32)) (x : BitVec 32)
    (i : BitVec 64) :
    envLookup (mkVecFindEnv la x i) "x" = some (.i32 x) := by
  simp [mkVecFindEnv, envLookup]

theorem mkVecFindEnv_i (la : List (BitVec 32)) (x : BitVec 32)
    (i : BitVec 64) :
    envLookup (mkVecFindEnv la x i) "i" = some (.u64 i) := by
  simp [mkVecFindEnv, envLookup]

theorem vecFindEnv_update_i (la : List (BitVec 32)) (x : BitVec 32)
    (i i' : BitVec 64) :
    envUpdate (mkVecFindEnv la x i) "i" (.u64 i') =
      some (mkVecFindEnv la x i') := by
  simp [mkVecFindEnv, envUpdate]

/-! ## Oracle: first index holding the value -/

/-- First index holding `x`, or the length when absent. Stated
    with `==` so the loop's `ueq` leg rewrites directly. -/
def findIndex (x : BitVec 32) : List (BitVec 32) → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + findIndex x ys

theorem findIndex_nil (x : BitVec 32) :
    findIndex x [] = 0 := by
  rfl

theorem findIndex_cons (x y : BitVec 32)
    (ys : List (BitVec 32)) :
    findIndex x (y :: ys) =
      if x == y then (0 : Nat) else 1 + findIndex x ys := by
  rfl

/-- The answer never exceeds the input length. -/
theorem findIndex_le_length (x : BitVec 32) (l : List (BitVec 32)) :
    findIndex x l ≤ l.length := by
  induction l with
  | nil => rw [findIndex_nil]; exact Nat.zero_le _
  | cons y ys ih =>
    rw [findIndex_cons]
    by_cases heq : x == y
    · simp [heq]
    · rw [ite_eq_right heq]
      have h := ih
      simp only [List.length_cons]
      omega

/-! ## Forward model (value level) -/

/-- Forward scan: single cursor walks the input; the first
    element equal to `x` returns the position, exhaustion
    returns the cursor. Total: every read is guarded, so the
    only error arm is the unreachable `AssertFail`. -/
def findFwd (la : List (BitVec 32)) (x : BitVec 32) :
    Nat → Nat → Result Nat
  | 0, i => .ok i
  | fuel + 1, i =>
    if i < la.length then
      match la[i]? with
      | some y =>
        if x == y then .ok i else findFwd la x fuel (i + 1)
      | none => .error .AssertFail
    else .ok i

/-- Whole-function forward: cursor from zero. -/
def vecFindFwd (la : List (BitVec 32)) (x : BitVec 32) :
    Result Value :=
  match findFwd la x (la.length + 1) 0 with
  | .error e => .error e
  | .ok n => .ok (.u64 (BitVec.ofNat 64 n))

/-- The forward scan from `i` returns `i` plus the oracle on
    the drop (fuel covers the remaining suffix). -/
theorem findFwd_eq (la : List (BitVec 32)) (x : BitVec 32)
    (F i : Nat)
    (hF : (la.drop i).length ≤ F) :
    findFwd la x F i =
      .ok (i + findIndex x (la.drop i)) := by
  induction F generalizing i with
  | zero =>
    have h0 : la.drop i = [] := by
      rw [List.drop_eq_nil_of_le]
      simp only [List.length_drop] at hF
      omega
    rw [h0, findIndex_nil]
    rfl
  | succ F ih =>
    -- Unfold one step; the guard and read decide the leg.
    simp only [findFwd]
    by_cases hlt : i < la.length
    · rw [ite_eq_left hlt]
      obtain ⟨y, hget⟩ : ∃ y, la[i]? = some y :=
        ⟨la[i]'hlt, List.getElem?_eq_getElem hlt⟩
      rw [hget, drop_eq_cons_of_getElem hget, findIndex_cons]
      have hlen : (la.drop (i + 1)).length ≤ F := by
        have e : (la.drop (i + 1)).length = la.length - (i + 1) :=
          List.length_drop
        simp only [List.length_drop] at hF
        omega
      by_cases heq : x == y
      · simp [heq]
      · simp only [heq]
        have hIH := ih (i + 1) hlen
        rw [hIH]
        simp [Nat.add_assoc]
    · rw [ite_eq_right hlt]
      have hdrop : la.drop i = [] := by
        rw [List.drop_eq_nil_of_le]
        omega
      rw [hdrop, findIndex_nil]
      simp

/-! ## Loop agreement -/

/-- The guard reads `true` when the cursor is in bounds. -/
theorem findGuard_eval_true (ρ : Env)
    (la : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hla64 : la.length < 2 ^ 64)
    (hlt : i < la.length) :
    evalExpr findGuard ρ = .ok (.b true) := by
  have hlen : (BitVec.ofNat 64 la.length).toNat = la.length :=
    ofNat64_toNat _ (by omega)
  have hoLen : evalExpr (.stdVecLen "a") ρ =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have h := evalExpr_ult_u64 (.var "i") (.stdVecLen "a") ρ iB
    (BitVec.ofNat 64 la.length) hevI hoLen
  have htb : (iB.ult (BitVec.ofNat 64 la.length)) = true := by
    rw [BitVec.ult_eq_decide, hiN, hlen]
    exact decide_eq_true hlt
  simp only [findGuard]
  rwa [htb] at h

/-- The guard reads `false` when the input is exhausted. -/
theorem findGuard_eval_false (ρ : Env)
    (la : List (BitVec 32)) (i : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hla64 : la.length < 2 ^ 64)
    (hge : la.length ≤ i) :
    evalExpr findGuard ρ = .ok (.b false) := by
  have hlen : (BitVec.ofNat 64 la.length).toNat = la.length :=
    ofNat64_toNat _ (by omega)
  have hoLen : evalExpr (.stdVecLen "a") ρ =
      .ok (.u64 (BitVec.ofNat 64 la.length)) :=
    evalExpr_stdVecLen_some _ _ _ ha
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have h := evalExpr_ult_u64 (.var "i") (.stdVecLen "a") ρ iB
    (BitVec.ofNat 64 la.length) hevI hoLen
  have hfb : (iB.ult (BitVec.ofNat 64 la.length)) = false := by
    rw [BitVec.ult_eq_decide, hiN, hlen]
    exact decide_eq_false (by omega)
  simp only [findGuard]
  rwa [hfb] at h

/-- Body step, miss leg: the `ueq` is false, the `if` falls
    to `skip`, and the cursor bumps by one. -/
theorem findBody_bump (prog : Prog) (F : Nat) (ρ : Env)
    (la : List (BitVec 32)) (x : BitVec 32) (i : Nat) (iB : BitVec 64)
    (y : BitVec 32)
    (hiN : iB.toNat = i)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hla64 : la.length < 2 ^ 64)
    (hlt : i < la.length)
    (hget : la[i]? = some y)
    (hdrop : (x == y) = false) :
    ∃ ρ₁, evalProgStmt prog F vecFindBody ρ =
        .ok (ρ₁, .fellThrough) ∧
      envLookup ρ₁ "a" = some (.stdVecVal la) ∧
      envLookup ρ₁ "x" = some (.i32 x) ∧
      envLookup ρ₁ "i" = some (.u64 (iB + 1)) ∧
      (iB + 1).toNat = i + 1 := by
  have hevVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hget' : la[iB.toNat]? = some y := by rw [hiN]; exact hget
  have hat : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevVar hget'
  have hxev : evalExpr (.var "x") ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hx
  have hueq : evalExpr (.ueq (.stdVecAt "a" (.var "i")) (.var "x")) ρ =
      .ok (.b false) := by
    have h := evalExpr_ueq_i32 (.stdVecAt "a" (.var "i")) (.var "x")
      ρ y x hat hxev
    rw [Bool.beq_comm] at h
    rwa [hdrop] at h
  have hskipV : evalProgStmt prog F .skip ρ =
      .ok (ρ, .fellThrough) := by
    simpa [evalProgStmt] using
      (show evalStmtFuel F .skip ρ = .ok (ρ, .fellThrough) by
        cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])
  have hif : evalProgStmt prog F
      (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
        (.return_ (.var "i")) .skip) ρ = .ok (ρ, .fellThrough) :=
    (evalProgStmt_if_false _ _ _ _ _ _ hueq).trans hskipV
  have hevI : evalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ = .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevVar (by simp [evalExpr, litVal])
  obtain ⟨ρ₁, hu⟩ := envUpdate_some_of_lookup ρ "i"
    (.u64 iB) (.u64 (iB + 1)) hi
  have hstep : evalProgStmt prog F
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1))))) ρ =
      .ok (ρ₁, .fellThrough) := by
    simpa [evalProgStmt] using
      (evalStmtFuel_assign F "i"
        (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
        ρ (.u64 (iB + 1)) ρ₁ hevI hu)
  have hbody : evalProgStmt prog F vecFindBody ρ =
      .ok (ρ₁, .fellThrough) := by
    simp only [vecFindBody]
    exact evalProgStmt_seq_fallthrough_trans prog F _ _ ρ ρ _ hif hstep
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨ρ₁, hbody, ?_, ?_, ?_, hiN'⟩
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("a" : String) ≠ "i" by decide) hu]
    exact ha
  · rw [envLookup_update_miss _ _ _ _ _
      (show ("x" : String) ≠ "i" by decide) hu]
    exact hx
  · rw [envLookup_update_hit _ _ _ _ hu]

/-- Body step, hit leg: the `ueq` is true and the body returns
    the cursor; the trailing bump never runs. -/
theorem findBody_return (prog : Prog) (F : Nat) (ρ : Env)
    (la : List (BitVec 32)) (x : BitVec 32) (i : Nat) (iB : BitVec 64)
    (y : BitVec 32)
    (hiN : iB.toNat = i)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hget : la[i]? = some y)
    (htru : (x == y) = true) :
    evalProgStmt prog F vecFindBody ρ =
      .ok (ρ, .returned (.u64 iB)) := by
  have hevVar : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hget' : la[iB.toNat]? = some y := by rw [hiN]; exact hget
  have hat : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some _ _ _ _ _ _ ha hevVar hget'
  have hxev : evalExpr (.var "x") ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hx
  have hueq : evalExpr (.ueq (.stdVecAt "a" (.var "i")) (.var "x")) ρ =
      .ok (.b true) := by
    have h := evalExpr_ueq_i32 (.stdVecAt "a" (.var "i")) (.var "x")
      ρ y x hat hxev
    rw [Bool.beq_comm] at h
    rwa [htru] at h
  have hret : evalProgStmt prog F (.return_ (.var "i")) ρ =
      .ok (ρ, .returned (.u64 iB)) :=
    evalProgStmt_return prog F _ ρ _ hevVar
  have hif : evalProgStmt prog F
      (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
        (.return_ (.var "i")) .skip) ρ =
      .ok (ρ, .returned (.u64 iB)) :=
    (evalProgStmt_if_true _ _ _ _ _ _ hueq).trans hret
  have hseq : evalProgStmt prog F vecFindBody ρ =
      .ok (ρ, .returned (.u64 iB)) := by
    simp only [vecFindBody]
    exact evalProgStmt_seq_returned prog F _ _ ρ ρ (.u64 iB) hif
  exact hseq

/-- Loop agreement: the loop either falls through having
    advanced the cursor, or returns the position early. In both
    cases the cursor value agrees with the forward model. Fuel
    covers the remaining suffix (value fuel `F`, forward
    fuel `G`). -/
theorem vecFindLoop_ok (F G : Nat) (prog : Prog) (ρ : Env)
    (la : List (BitVec 32)) (x : BitVec 32) (i r : Nat) (iB : BitVec 64)
    (hiN : iB.toNat = i)
    (hla64 : la.length < 2 ^ 64)
    (ha : envLookup ρ "a" = some (.stdVecVal la))
    (hx : envLookup ρ "x" = some (.i32 x))
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hF : la.length - i ≤ F)
    (hG : la.length - i ≤ G)
    (hfwd : findFwd la x G i = .ok r) :
    ∃ ρ' out, evalProgStmt prog F vecFindLoop ρ = .ok (ρ', out) ∧
      envLookup ρ' "a" = some (.stdVecVal la) ∧
      envLookup ρ' "x" = some (.i32 x) ∧
      ∃ iB', envLookup ρ' "i" = some (.u64 iB') ∧ iB'.toNat = r ∧
        (out = .fellThrough ∨ out = .returned (.u64 iB')) := by
  induction F generalizing G ρ i iB r with
  | zero =>
    have hge : la.length ≤ i := by omega
    have hguardF : evalExpr findGuard ρ = .ok (.b false) :=
      findGuard_eval_false ρ la i iB hiN ha hi hla64 hge
    have hexit : evalProgStmt prog 0 vecFindLoop ρ =
        .ok (ρ, .fellThrough) :=
      evalProgStmt_while_false prog 0 _ _ _ hguardF
    have hdrop : la.drop i = [] := by
      rw [List.drop_eq_nil_of_le]
      omega
    have e1 := findFwd_eq la x G i
      (by simp only [List.length_drop]; exact hG)
    rw [hdrop, findIndex_nil] at e1
    have hir : r = i := by
      have h := hfwd.symm.trans e1
      simpa using h
    exact ⟨ρ, .fellThrough, hexit, ha, hx, iB, hi,
      by omega, Or.inl rfl⟩
  | succ F ih =>
    by_cases hlt : i < la.length
    · obtain ⟨y, hget⟩ : ∃ y, la[i]? = some y :=
        ⟨la[i]'hlt, List.getElem?_eq_getElem hlt⟩
      have hguardT : evalExpr findGuard ρ = .ok (.b true) :=
        findGuard_eval_true ρ la i iB hiN ha hi hla64 hlt
      by_cases heq : x == y
      · -- Equal heads: return the cursor.
        have htru : (x == y) = true := heq
        have hbodyret : evalProgStmt prog F vecFindBody ρ =
            .ok (ρ, .returned (.u64 iB)) :=
          findBody_return prog F ρ la x i iB y hiN hi ha hx
            hget htru
        have hdone : evalProgStmt prog (F + 1) vecFindLoop ρ =
            .ok (ρ, .returned (.u64 iB)) := by
          cir_unfold_prog (vecFindLoop, prog, F, hguardT, hbodyret)
        have e1 := findFwd_eq la x G i
          (by simp only [List.length_drop]; exact hG)
        rw [drop_eq_cons_of_getElem hget, findIndex_cons,
          ite_eq_left heq] at e1
        have hir : r = i := by
          have h := hfwd.symm.trans e1
          simpa using h
        exact ⟨ρ, .returned (.u64 iB), hdone, ha, hx, iB, hi,
          by omega, Or.inr rfl⟩
      · -- Unequal heads: bump and continue.
        have hdrop : (x == y) = false := by simpa using heq
        cir_fuel_step (F, G,
          (la.length - (i + 1)))
        obtain ⟨ρ₁, hbody, ha₁, hx₁, hiB₁, hiN₁⟩ :=
          findBody_bump prog F ρ la x i iB y hiN ha hx hi
            hla64 hlt hget hdrop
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
        obtain ⟨ρ', out, hloop, ha', hx', iB', hiB', hr', hout⟩ :=
          ih (G := G') (ρ := ρ₁) (i := i + 1) (iB := iB + 1) (r := r)
            hiN₁ ha₁ hx₁ hiB₁ hF' hG' hfwd'
        refine ⟨ρ', out, ?_, ha', hx', iB', hiB', hr', hout⟩
        have hwhile : evalProgStmt prog (F + 1) vecFindLoop ρ =
            evalProgStmt prog F vecFindLoop ρ₁ := by
          cir_unfold_prog (vecFindLoop, prog, F, hguardT, hbody)
        rw [hwhile]
        exact hloop
    · -- Exhausted: exit, tail returns `i`.
      have hge : la.length ≤ i := by omega
      have hguardF : evalExpr findGuard ρ = .ok (.b false) :=
        findGuard_eval_false ρ la i iB hiN ha hi hla64 hge
      have hexit : evalProgStmt prog (F + 1) vecFindLoop ρ =
          .ok (ρ, .fellThrough) :=
        evalProgStmt_while_false prog (F + 1) _ _ _ hguardF
      have hdrop : la.drop i = [] := by
        rw [List.drop_eq_nil_of_le]
        omega
      have e1 := findFwd_eq la x G i
        (by simp only [List.length_drop]; exact hG)
      rw [hdrop, findIndex_nil] at e1
      have hir : r = i := by
        have h := hfwd.symm.trans e1
        simpa using h
      exact ⟨ρ, .fellThrough, hexit, ha, hx, iB, hi,
        by omega, Or.inl rfl⟩

/-! ## Oracle bounds (entry support) -/

/-- Whole-function forward agrees with the oracle. -/
theorem vecFindFwd_eq (la : List (BitVec 32)) (x : BitVec 32)
    (_hla64 : la.length < 2 ^ 64) :
    vecFindFwd la x =
      .ok (.u64 (BitVec.ofNat 64 (findIndex x la))) := by
  have hF : (la.drop 0).length ≤ la.length + 1 := by
    simp only [List.drop_zero]
    omega
  have h := findFwd_eq la x (la.length + 1) 0 hF
  simp only [List.drop_zero, Nat.zero_add] at h
  simp only [vecFindFwd, h]

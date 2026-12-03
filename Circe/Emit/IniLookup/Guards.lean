/- Part: guard lemmas + single steps (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry
import Circe.Emit.IniLookup.Fwd
import Circe.Emit.IniLookup.Env

/-! ## Loop agreement: guards and single steps -/

/-- The loop guard reads `true` when the cursor is in bounds. -/
theorem iniGuard_eval_true (ρ : Env) (iB nB : BitVec 64)
    (i n : Nat) (hiN : iB.toNat = i) (hnN : nB.toNat = n)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hn : envLookup ρ "n" = some (.u64 nB))
    (hlt : i < n) :
    evalExpr iniGuard ρ = .ok (.b true) := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevN : evalExpr (.var "n") ρ = .ok (.u64 nB) :=
    evalExpr_var_hit _ _ _ hn
  have h := evalExpr_ult_u64 (.var "i") (.var "n") ρ iB nB hevI hevN
  have htb : (iB.ult nB) = true := by
    rw [BitVec.ult_eq_decide, hiN, hnN]
    exact decide_eq_true hlt
  simp only [iniGuard]
  rwa [htb] at h

/-- The loop guard reads `false` when the input is exhausted. -/
theorem iniGuard_eval_false (ρ : Env) (iB nB : BitVec 64)
    (i n : Nat) (hiN : iB.toNat = i) (hnN : nB.toNat = n)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hn : envLookup ρ "n" = some (.u64 nB))
    (hge : n ≤ i) :
    evalExpr iniGuard ρ = .ok (.b false) := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hevN : evalExpr (.var "n") ρ = .ok (.u64 nB) :=
    evalExpr_var_hit _ _ _ hn
  have h := evalExpr_ult_u64 (.var "i") (.var "n") ρ iB nB hevI hevN
  have hfb : (iB.ult nB) = false := by
    rw [BitVec.ult_eq_decide, hiN, hnN]
    exact decide_eq_false (by omega)
  simp only [iniGuard]
  rwa [hfb] at h

/-- `ueq` of a variable against an `i32` literal. -/
theorem iniEvalUeqLit (ρ : Env) (v : String) (x c : BitVec 32)
    (hv : envLookup ρ v = some (.i32 x)) :
    evalExpr (.ueq (.var v) (.lit (.i32 c))) ρ =
      .ok (.b (x == c)) := by
  have hevV : evalExpr (.var v) ρ = .ok (.i32 x) :=
    evalExpr_var_hit _ _ _ hv
  have hevL : evalExpr (.lit (.i32 c)) ρ = .ok (.i32 c) := by
    simp [evalExpr, litVal]
  exact evalExpr_ueq_i32 _ _ ρ x c hevV hevL

/-- Distinct literals disagree against the same word. -/
theorem iniUeqLitNe (chB : BitVec 32) (a b : Nat)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b)
    (h : (chB == BitVec.ofNat 32 a) = true) :
    (chB == BitVec.ofNat 32 b) = false := by
  cases hh : (chB == BitVec.ofNat 32 b) with
  | true =>
    have e1 : chB = BitVec.ofNat 32 a := beq_iff_eq.mp h
    have e2 : chB = BitVec.ofNat 32 b := beq_iff_eq.mp hh
    have eab : BitVec.ofNat 32 a = BitVec.ofNat 32 b :=
      e1.symm.trans e2
    have hto : (BitVec.ofNat 32 a).toNat =
        (BitVec.ofNat 32 b).toNat := by rw [eab]
    rw [ofNat32_toNat a ha, ofNat32_toNat b hb] at hto
    exact (hne hto).elim
  | false => rfl

/-- Assign with an exact post-env: every register write in
    the machine lands a `mkIniEnv`-shaped env. -/
theorem iniAssignShape (prog : Prog) (F : Nat) (ρ : Env)
    (vr : String) (e : CExpr) (v : Value) (ρ' : Env)
    (hev : evalExpr e ρ = .ok v)
    (hu : envUpdate ρ vr v = some ρ') :
    evalProgStmt prog F (.assign vr e) ρ =
      .ok (ρ', .fellThrough) := by
  simpa [evalProgStmt] using
    (evalStmtFuel_assign F vr e ρ v ρ' hev hu)

/-- Cursor bump with exact post-env plus the no-wrap bound. -/
theorem iniBumpShape (prog : Prog) (F : Nat) (ρ ρ' : Env)
    (iB : BitVec 64) (i : Nat)
    (hiN : iB.toNat = i)
    (hi : envLookup ρ "i" = some (.u64 iB))
    (hlt64 : i + 1 < 2 ^ 64)
    (hu : envUpdate ρ "i" (.u64 (iB + 1)) = some ρ') :
    evalProgStmt prog F iniBump ρ = .ok (ρ', .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hev1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp [evalExpr, litVal]
  have hev : evalExpr (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ =
      .ok (.u64 (iB + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI hev1
  have hbump : iniBump =
      .assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))) := rfl
  have hiN' : (iB + 1).toNat = i + 1 := by
    have h1 : ((1 : BitVec 64)).toNat = 1 := by decide
    rw [BitVec.toNat_add, h1, hiN]
    exact Nat.mod_eq_of_lt hlt64
  rw [hbump]
  exact ⟨iniAssignShape prog F ρ "i" _ _ _ hev hu, hiN'⟩

/-- `fail` aborts loudly at any fuel. -/
theorem iniFailOk (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F iniAbort ρ = .error .AssertFail := by
  simp only [iniAbort, evalProgStmt]
  exact evalStmtFuel_fail F ρ

/-- `skip` under a program is a no-op. -/
theorem iniSkipOk (prog : Prog) (F : Nat) (ρ : Env) :
    evalProgStmt prog F .skip ρ = .ok (ρ, .fellThrough) := by
  simpa [evalProgStmt] using
    (show evalStmtFuel F .skip ρ = .ok (ρ, .fellThrough) by
      cases F <;> simp [evalStmtFuel, evalStmtZero, evalStmtWith])

/-- The digit continuation with matching guards returns the
    digit; any miss falls to the line-end transition. -/
theorem iniDigitCont_ok (hv cur sec kch want : BitVec 32)
    (d : Nat) (k5 : Result (BitVec 32)) :
    iniDigitCont hv cur sec kch want d k5 =
      if hv == BitVec.ofNat 32 1 then
        if cur == sec then
          if kch == want then .ok (BitVec.ofNat 32 d)
          else k5
        else k5
      else k5 := rfl

/-- The digit continuation on any miss answers the line-end
    transition (one case analysis, reused by all ten digits). -/
theorem iniDigitCont_miss (hv cur sec kch want : BitVec 32)
    (d : Nat) (k5 : Result (BitVec 32))
    (hmiss : ¬((hv == BitVec.ofNat 32 1) = true ∧
      (cur == sec) = true ∧ (kch == want) = true)) :
    iniDigitCont hv cur sec kch want d k5 = k5 := by
  simp only [iniDigitCont]
  by_cases h1 : (hv == BitVec.ofNat 32 1) = true
  · by_cases h2 : (cur == sec) = true
    · have h3 : ¬((kch == want) = true) := fun h =>
        hmiss ⟨h1, h2, h⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
    · rw [ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right h1]


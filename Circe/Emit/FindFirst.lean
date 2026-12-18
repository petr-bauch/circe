/-
Circe.Emit.FindFirst — `find_first`: index of the first nonzero
element among the first `n`, or `n` when none (early `return`
inside the loop; Phase 2.8).
-/
import Circe.Emit.Fragment
import Circe.Emit.Sum

/-- Index of the first nonzero element within the first `n`
    elements of `l`, offset by `k` (or `k + n`-bounded scan end
    when none is found). -/
def findFirstIdx : List (BitVec 32) → Nat → Nat → Nat
  | [], _, k => k
  | _, 0, k => k
  | x :: xs, m + 1, k => if x == 0#32 then findFirstIdx xs m (k + 1) else k

theorem findFirstIdx_zero_count (l : List (BitVec 32)) (k : Nat) :
    findFirstIdx l 0 k = k := by
  cases l <;> rfl

theorem findFirstIdx_le (l : List (BitVec 32)) (n k : Nat) :
    findFirstIdx l n k ≤ k + n := by
  induction n generalizing l k with
  | zero => cases l <;> simp [findFirstIdx]
  | succ n ih =>
    cases l with
    | nil => simp [findFirstIdx]
    | cons x xs =>
      by_cases hx : x == 0#32
      · have hstep : findFirstIdx (x :: xs) (n + 1) k =
            findFirstIdx xs n (k + 1) := by
          simp [findFirstIdx, hx]
        rw [hstep]
        have := ih xs (k + 1)
        omega
      · have hstep : findFirstIdx (x :: xs) (n + 1) k = k := by
          simp [findFirstIdx, hx]
        rw [hstep]
        omega

/-- Loop body: return the index at the first nonzero, else step. -/
def findFirstBody : CStmt :=
  .seq (.if_ (.une (.idx "a" (.var "i")) (.lit (.u32 0#32)))
          (.return_ (.var "i")) .skip)
    (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- The `find_first` loop. -/
def findFirstWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) findFirstBody

/-- Canonical CoreIR for `tests/c/find_first.c`. -/
def findFirstFunc : Func :=
  ⟨"find_first",
   [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 32, role := .owned }],
   .u 32,
   .seq (.let_ "i" (.u 32) (.lit (.u32 0#32)))
     (.seq findFirstWhile (.return_ (.var "n")))⟩

/-- Verified forward function for `find_first` (cf. rendered
    `find_first_fwd`). -/
def findFirstFwd (l : List (BitVec 32)) (nv : BitVec 32) : Result Value :=
  let k := findFirstIdx l nv.toNat 0
  if k < l.length ∨ nv.toNat ≤ l.length then .ok (.u32 (BitVec.ofNat 32 k))
  else .error .OOB

/-- Loop env (no accumulator). -/
def mkFindFirstEnv (l : List (BitVec 32)) (nv : BitVec 32) (k : Nat) : Env :=
  [("i", .u32 (BitVec.ofNat 32 k)), ("a", .arr32 l), ("n", .u32 nv)]

theorem mkFindFirstEnv_i (l : List (BitVec 32)) (nv : BitVec 32) (k : Nat) :
    envLookup (mkFindFirstEnv l nv k) "i" =
      some (.u32 (BitVec.ofNat 32 k)) := by
  simp [mkFindFirstEnv, envLookup]

theorem mkFindFirstEnv_a (l : List (BitVec 32)) (nv : BitVec 32) (k : Nat) :
    envLookup (mkFindFirstEnv l nv k) "a" = some (.arr32 l) := by
  simp [mkFindFirstEnv, envLookup, show ("a" : String) ≠ "i" by decide]

theorem mkFindFirstEnv_n (l : List (BitVec 32)) (nv : BitVec 32) (k : Nat) :
    envLookup (mkFindFirstEnv l nv k) "n" = some (.u32 nv) := by
  simp [mkFindFirstEnv, envLookup, show ("n" : String) ≠ "i" by decide,
    show ("n" : String) ≠ "a" by decide]

theorem findFirstEnv_update_i (l : List (BitVec 32)) (nv : BitVec 32) (k k' : Nat) :
    envUpdate (mkFindFirstEnv l nv k) "i" (.u32 (BitVec.ofNat 32 k')) =
      some (mkFindFirstEnv l nv k') := by
  simp [mkFindFirstEnv, envUpdate]

/-- The loop condition reads the index against the bound. -/
theorem findFirstCond_eval (l : List (BitVec 32)) (nv : BitVec 32) (k : Nat)
    (h : k < 2 ^ 32) :
    evalExpr (.ult (.var "i") (.var "n")) (mkFindFirstEnv l nv k) =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkFindFirstEnv_i l nv k
  have hn := mkFindFirstEnv_n l nv k
  simp [evalExpr, hi, hn, ofNat32_ult k nv h]

/-- Body at a zero element: step the index, fall through. -/
theorem findFirstBody_step (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = true) :
    evalStmtFuel F findFirstBody (mkFindFirstEnv l nv k) =
      .ok (mkFindFirstEnv l nv (k + 1), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkFindFirstEnv_a l nv k
  have hii := mkFindFirstEnv_i l nv k
  have h0eq : l[k] = 0#32 := by simpa using h0
  have hcond : evalExpr (.une (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkFindFirstEnv l nv k) = .ok (.b false) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget]
    simp [h0eq]
  have hinc : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkFindFirstEnv l nv k) = .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    simp only [evalExpr, litVal, hii, ofNat32_add_one]
  have up := findFirstEnv_update_i l nv k (k + 1)
  cases F <;>
    simp [findFirstBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hcond, hinc, up]

/-- Body at a nonzero element: return the index. -/
theorem findFirstBody_return (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = false) :
    evalStmtFuel F findFirstBody (mkFindFirstEnv l nv k) =
      .ok (mkFindFirstEnv l nv k, .returned (.u32 (BitVec.ofNat 32 k))) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkFindFirstEnv_a l nv k
  have hii := mkFindFirstEnv_i l nv k
  have h0ne : l[k] ≠ 0#32 := by simpa using h0
  have hcond : evalExpr (.une (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkFindFirstEnv l nv k) = .ok (.b true) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget]
    simp [h0ne]
  have hret : evalExpr (.var "i") (mkFindFirstEnv l nv k) =
      .ok (.u32 (BitVec.ofNat 32 k)) := by
    simp [evalExpr, hii]
  cases F <;>
    simp [findFirstBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hcond, hret]

/-- The OOB step: at `k = length` the element read fails loudly. -/
theorem findFirstBody_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (h32 : l.length < 2 ^ 32) :
    evalStmtFuel F findFirstBody
        (mkFindFirstEnv l nv l.length) = .error .OOB := by
  have hkk : (BitVec.ofNat 32 l.length).toNat = l.length :=
    ofNat32_toNat _ h32
  have hget : l[l.length]? = none :=
    List.getElem?_eq_none (Nat.le_refl _)
  have ha := mkFindFirstEnv_a l nv l.length
  have hii := mkFindFirstEnv_i l nv l.length
  have hcond : evalExpr (.une (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkFindFirstEnv l nv l.length) = .error .OOB := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget]
  cases F <;>
    simp [findFirstBody, evalStmtFuel, evalStmtZero, evalStmtWith, hcond]

/-- Loop correctness, in-range: the loop returns at the first
    nonzero index, or falls through at the bound. -/
theorem findFirstWhile_correct (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat)
    (hk : k ≤ nv.toNat)
    (hlen : nv.toNat ≤ l.length)
    (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F findFirstWhile (mkFindFirstEnv l nv k) =
      .ok (mkFindFirstEnv l nv (findFirstIdx (l.drop k) (nv.toNat - k) k),
        if findFirstIdx (l.drop k) (nv.toNat - k) k < nv.toNat
        then .returned (.u32 (BitVec.ofNat 32
          (findFirstIdx (l.drop k) (nv.toNat - k) k)))
        else .fellThrough) := by
  induction F generalizing k with
  | zero =>
    have hkk : k = nv.toNat := by omega
    subst hkk
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkFindFirstEnv l nv nv.toNat) = .ok (.b false) := by
      rw [findFirstCond_eval l nv nv.toNat h32]
      simp
    simp [findFirstWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler,
      evalStmtWith, hcond, findFirstIdx_zero_count]
  | succ F ih =>
    by_cases hlt : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hklen : k < l.length := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkFindFirstEnv l nv k) = .ok (.b true) := by
        rw [findFirstCond_eval l nv k hk32]
        simp [hlt]
      have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) :=
        drop_cons_getElem l k hklen
      by_cases h0 : (l[k] == 0#32) = true
      · have hbody := findFirstBody_step F l nv k hklen hk32 h0
        have hstep : evalStmtFuel (F + 1) findFirstWhile (mkFindFirstEnv l nv k)
            = evalStmtFuel F findFirstWhile (mkFindFirstEnv l nv (k + 1)) := by
          simp [findFirstWhile, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcond, hbody]
        rw [hstep]
        have hrec := ih (k + 1) (by omega) (by omega)
        rw [hrec]
        have hidx : findFirstIdx (l.drop k) (nv.toNat - k) k =
            findFirstIdx (l.drop (k + 1)) (nv.toNat - (k + 1)) (k + 1) := by
          rw [hkk1, hdrop]
          simp [findFirstIdx, h0]
        rw [hidx]
      · have h0f : (l[k] == 0#32) = false := by
          cases h : (l[k] == 0#32) with
          | false => rfl
          | true => exact absurd h h0
        have hbody := findFirstBody_return F l nv k hklen hk32 h0f
        have hidx : findFirstIdx (l.drop k) (nv.toNat - k) k = k := by
          rw [hkk1, hdrop]
          simp [findFirstIdx, h0f]
        simp [findFirstWhile, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcond, hbody, hidx, hlt]
    · have hkk : k = nv.toNat := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkFindFirstEnv l nv nv.toNat) = .ok (.b false) := by
        rw [findFirstCond_eval l nv nv.toNat h32]
        simp
      simp [findFirstWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        hcond, findFirstIdx_zero_count]

/-- Loop correctness, out-of-range: with no nonzero in the buffer,
    an over-long bound walks off the end and fails loudly. -/
theorem findFirstWhile_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat)
    (hk : k ≤ l.length)
    (hfail : ¬ nv.toNat ≤ l.length)
    (hz : ∀ j (hj : j < l.length), l[j]'hj = 0#32)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F findFirstWhile (mkFindFirstEnv l nv k) = .error .OOB := by
  induction F generalizing k with
  | zero => omega
  | succ F ih =>
    by_cases hlt2 : k < l.length
    · have hk32 : k < 2 ^ 32 := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkFindFirstEnv l nv k) = .ok (.b true) := by
        have hkn : k < nv.toNat := by omega
        rw [findFirstCond_eval l nv k hk32]
        simp [hkn]
      have h0 : (l[k] == 0#32) = true := by
        simp [hz k hlt2]
      have hbody := findFirstBody_step F l nv k hlt2 hk32 h0
      have hstep : evalStmtFuel (F + 1) findFirstWhile (mkFindFirstEnv l nv k)
          = evalStmtFuel F findFirstWhile (mkFindFirstEnv l nv (k + 1)) := by
        simp [findFirstWhile, evalStmtFuel, evalStmtSuccHandler,
          evalStmtWith, hcond, hbody]
      rw [hstep]
      exact ih (k + 1) (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkFindFirstEnv l nv l.length) = .ok (.b true) := by
        rw [findFirstCond_eval l nv l.length hlen32]
        simp [show l.length < nv.toNat by omega]
      have hbody := findFirstBody_oob F l nv hlen32
      simp [findFirstWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        hcond, hbody]

/-- Whole-function correctness, in-range (fuel-generalized). -/
theorem evalFuncFuel_findFirst (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F findFirstFunc [.arr32 l, .u32 nv] =
      findFirstFwd l nv := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkFindFirstEnv l nv 0 := rfl
  have hret := mkFindFirstEnv_n l nv nv.toNat
  have hJle : findFirstIdx l nv.toNat 0 ≤ nv.toNat := by
    have h := findFirstIdx_le l nv.toNat 0
    simpa using h
  have hof : BitVec.ofNat 32 nv.toNat = nv :=
    BitVec.eq_of_toNat_eq (by simp)
  by_cases hJ : findFirstIdx l nv.toNat 0 < nv.toNat
  · have hJlen : findFirstIdx l nv.toNat 0 < l.length := by omega
    cases F with
    | zero =>
      have hloopH0 : evalStmtWith evalStmtZeroHandler
            findFirstWhile (mkFindFirstEnv l nv 0)
          = .ok (mkFindFirstEnv l nv
              (findFirstIdx (l.drop 0) (nv.toNat - 0) 0),
              if findFirstIdx (l.drop 0) (nv.toNat - 0) 0 < nv.toNat
              then .returned (.u32 (BitVec.ofNat 32
                (findFirstIdx (l.drop 0) (nv.toNat - 0) 0)))
              else .fellThrough) :=
        findFirstWhile_correct l nv 0 0 (Nat.zero_le _) hle h32 (by cir_fuel)
      simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtZero,
        evalStmtWith, evalExpr, litVal, envExtend, findFirstFwd, henv,
        hloopH0, hret, hle, hJ, hJlen, hof]
    | succ F =>
      have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            findFirstWhile (mkFindFirstEnv l nv 0)
          = .ok (mkFindFirstEnv l nv
              (findFirstIdx (l.drop 0) (nv.toNat - 0) 0),
              if findFirstIdx (l.drop 0) (nv.toNat - 0) 0 < nv.toNat
              then .returned (.u32 (BitVec.ofNat 32
                (findFirstIdx (l.drop 0) (nv.toNat - 0) 0)))
              else .fellThrough) :=
        findFirstWhile_correct l nv (F + 1) 0 (Nat.zero_le _) hle h32
          (by cir_fuel)
      simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtWith,
        evalExpr, litVal, envExtend, findFirstFwd, henv, hloopS, hret, hle,
        hJ, hJlen, hof]
  · have hJeq : findFirstIdx l nv.toNat 0 = nv.toNat := by omega
    cases F with
    | zero =>
      have hloopH0 : evalStmtWith evalStmtZeroHandler
            findFirstWhile (mkFindFirstEnv l nv 0)
          = .ok (mkFindFirstEnv l nv
              (findFirstIdx (l.drop 0) (nv.toNat - 0) 0),
              if findFirstIdx (l.drop 0) (nv.toNat - 0) 0 < nv.toNat
              then .returned (.u32 (BitVec.ofNat 32
                (findFirstIdx (l.drop 0) (nv.toNat - 0) 0)))
              else .fellThrough) :=
        findFirstWhile_correct l nv 0 0 (Nat.zero_le _) hle h32 (by cir_fuel)
      simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtZero,
        evalStmtWith, evalExpr, litVal, envExtend, findFirstFwd, henv,
        hloopH0, hret, hle, hJ, hJeq, hof]
    | succ F =>
      have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            findFirstWhile (mkFindFirstEnv l nv 0)
          = .ok (mkFindFirstEnv l nv
              (findFirstIdx (l.drop 0) (nv.toNat - 0) 0),
              if findFirstIdx (l.drop 0) (nv.toNat - 0) 0 < nv.toNat
              then .returned (.u32 (BitVec.ofNat 32
                (findFirstIdx (l.drop 0) (nv.toNat - 0) 0)))
              else .fellThrough) :=
        findFirstWhile_correct l nv (F + 1) 0 (Nat.zero_le _) hle h32
          (by cir_fuel)
      simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtWith,
        evalExpr, litVal, envExtend, findFirstFwd, henv, hloopS, hret, hle,
        hJ, hJeq, hof]

/-- `emit_correct` for `find_first` at the default fuel. -/
theorem emit_correct_findFirst (l : List (BitVec 32)) (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc findFirstFunc [.arr32 l, .u32 nv] = findFirstFwd l nv := by
  have h32 : nv.toNat < 2 ^ 32 := word32_lt_two32_of_fuel _ hfuel
  exact evalFuncFuel_findFirst EVAL_FUEL l nv hle h32 hfuel

/-- OOB whole-function correctness (fuel-generalized): an
    over-long bound with no nonzero in the buffer fails loudly. -/
theorem evalFuncFuel_findFirst_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hfail : ¬ nv.toNat ≤ l.length)
    (hz : ∀ j (hj : j < l.length), l[j]'hj = 0#32)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length + 1 ≤ F) :
    evalFuncFuel F findFirstFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkFindFirstEnv l nv 0 := rfl
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          findFirstWhile (mkFindFirstEnv l nv 0) = .error .OOB :=
      findFirstWhile_oob l nv 0 0 (Nat.zero_le _) hfail hz hlen32 (by cir_fuel)
    simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloopH0]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          findFirstWhile (mkFindFirstEnv l nv 0) = .error .OOB :=
      findFirstWhile_oob l nv (F + 1) 0 (Nat.zero_le _) hfail hz hlen32
        (by cir_fuel)
    simp [evalFuncFuel, findFirstFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, henv, hloopS]

/-- OOB corollary at the default fuel. -/
theorem emit_correct_findFirst_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (hfail : ¬ nv.toNat ≤ l.length)
    (hz : ∀ j (hj : j < l.length), l[j]'hj = 0#32)
    (hfuel : l.length + 1 ≤ EVAL_FUEL) :
    evalFunc findFirstFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have hlen32 : l.length < 2 ^ 32 := by cir_fuel
  exact evalFuncFuel_findFirst_oob EVAL_FUEL l nv hfail hz hlen32 hfuel

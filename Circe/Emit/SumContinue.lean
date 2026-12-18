/-
Circe.Emit.SumContinue — `sum_continue`: bounded sum skipping
zeros via `continue` (Phase 2.8). The lowered continue branch
runs the step (`i++`) before continuing, so the loop invariant
is the exact-position fold `sumSkipList` (zeros contribute
nothing). Corpus: `tests/c/sum_continue.c` → `tests/cir/sum_continue.cir`.
-/
import Circe.Emit.Fragment
import Circe.Emit.Sum
import Circe.LeafTactics

/-- Skip-zero prefix fold: sum of the nonzero elements among the
    first `n`. -/
def sumSkipList : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0
  | _, 0 => 0
  | x :: xs, k + 1 => (if x == 0#32 then 0 else x) + sumSkipList xs k

theorem sumSkipList_nil (k : Nat) : sumSkipList [] k = 0 := by
  cases k <;> rfl

theorem sumSkipList_zero (l : List (BitVec 32)) : sumSkipList l 0 = 0 := by
  cases l <;> rfl

theorem sumSkipList_cons (x : BitVec 32) (xs : List (BitVec 32)) (k : Nat) :
    sumSkipList (x :: xs) (k + 1) =
      (if x == 0#32 then 0 else x) + sumSkipList xs k := rfl

/-- Loop body: skip zeros (step, then `continue`), else accumulate
    and step. -/
def sumContinueBody : CStmt :=
  .seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
          (.seq (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))
                .continue_)
          .skip)
    (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
          (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32)))))

/-- The `sum_continue` loop. -/
def sumContinueWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) sumContinueBody

/-- Canonical CoreIR for `tests/c/sum_continue.c`. -/
def sumContinueFunc : Func :=
  ⟨"sum_continue",
   [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 32, role := .owned }],
   .u 32,
   .seq (.let_ "s" (.u 32) (.lit (.u32 0#32)))
     (.seq (.let_ "i" (.u 32) (.lit (.u32 0#32)))
           (.seq sumContinueWhile (.return_ (.var "s"))))⟩

/-- Verified forward function for `sum_continue` (cf. rendered
    `sum_continue_fwd`). -/
def sumContinueFwd (l : List (BitVec 32)) (nv : BitVec 32) : Result Value :=
  if nv.toNat ≤ l.length then .ok (.u32 (sumSkipList l nv.toNat))
  else .error .OOB

theorem sumContinueFwd_of_le (l : List (BitVec 32)) (nv : BitVec 32)
    (h : nv.toNat ≤ l.length) :
    sumContinueFwd l nv = .ok (.u32 (sumSkipList l nv.toNat)) := by
  simp [sumContinueFwd, h]

/-- Body at a zero element: step the index, then `continue`
    (accumulator untouched). -/
theorem sumContinueBody_continue (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = true) :
    evalStmtFuel F sumContinueBody (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv (k + 1) acc, .continued) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkSumEnv_a l nv k acc
  have hii := mkSumEnv_i l nv k acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv k acc) = .ok (.b true) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget, h0]
  have hinc : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkSumEnv l nv k acc) = .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    simp only [evalExpr, litVal, hii, ofNat32_add_one]
  have up := sumEnv_update_i l nv k (k + 1) acc
  cases F <;>
    simp [sumContinueBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hcond, hinc, up]

/-- Body at a nonzero element: accumulate and step. -/
theorem sumContinueBody_step (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = false) :
    evalStmtFuel F sumContinueBody (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv (k + 1) (acc + l[k]), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkSumEnv_a l nv k acc
  have hii := mkSumEnv_i l nv k acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv k acc) = .ok (.b false) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget, h0]
  have hacc : evalExpr (.uadd (.var "s") (.idx "a" (.var "i")))
        (mkSumEnv l nv k acc) = .ok (.u32 (acc + l[k])) := by
    have hs := mkSumEnv_s l nv k acc
    simp only [evalExpr, hs, ha, hii, hkk, hget]
  have hinc : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkSumEnv l nv k (acc + l[k])) =
        .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    have hii2 := mkSumEnv_i l nv k (acc + l[k])
    simp only [evalExpr, litVal, hii2, ofNat32_add_one]
  have up1 := sumEnv_update_s l nv k acc (acc + l[k])
  have up2 := sumEnv_update_i l nv k (k + 1) (acc + l[k])
  cases F <;>
    simp [sumContinueBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hcond, hacc, hinc, up1, up2]

/-- The OOB step: at `k = length` the sentinel read fails loudly. -/
theorem sumContinueBody_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (acc : BitVec 32) (h32 : l.length < 2 ^ 32) :
    evalStmtFuel F sumContinueBody
        (mkSumEnv l nv l.length acc) = .error .OOB := by
  have hkk : (BitVec.ofNat 32 l.length).toNat = l.length :=
    ofNat32_toNat _ h32
  have hget : l[l.length]? = none :=
    List.getElem?_eq_none (Nat.le_refl _)
  have ha := mkSumEnv_a l nv l.length acc
  have hii := mkSumEnv_i l nv l.length acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv l.length acc) = .error .OOB := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget]
  cases F <;>
    simp [sumContinueBody, evalStmtFuel, evalStmtZero, evalStmtWith, hcond]

/-- Loop correctness, in-range: the loop folds the remaining suffix. -/
theorem sumContinueWhile_correct (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ nv.toNat)
    (hlen : nv.toNat ≤ l.length)
    (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F sumContinueWhile (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv nv.toNat
        (acc + sumSkipList (l.drop k) (nv.toNat - k)), .fellThrough) := by
  induction F generalizing k acc with
  | zero =>
    have hkk : k = nv.toNat := by omega
    subst hkk
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkSumEnv l nv nv.toNat acc) = .ok (.b false) := by
      rw [sumCond_eval l nv nv.toNat acc h32]
      simp
    have hsub : nv.toNat - nv.toNat = 0 := Nat.sub_self _
    have hpre : sumSkipList (l.drop nv.toNat) 0 = 0 := sumSkipList_zero _
    simp [sumContinueWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler,
      evalStmtWith, hcond, hsub, hpre]
  | succ F ih =>
    by_cases hlt : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hklen : k < l.length := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv k acc) = .ok (.b true) := by
        rw [sumCond_eval l nv k acc hk32]
        simp [hlt]
      by_cases h0 : (l[k] == 0#32) = true
      · have hbody := sumContinueBody_continue F l nv k acc hklen hk32 h0
        have hstep : evalStmtFuel (F + 1) sumContinueWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumContinueWhile (mkSumEnv l nv (k + 1) acc) := by
          simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcond, hbody]
        rw [hstep]
        have hrec := ih (k + 1) acc (by omega) (by omega)
        rw [hrec]
        have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
        have hdrop : l.drop k = l[k] :: l.drop (k + 1) :=
          drop_cons_getElem l k hklen
        have hacc : acc + sumSkipList (l.drop (k + 1)) (nv.toNat - (k + 1))
            = acc + sumSkipList (l.drop k) (nv.toNat - k) := by
          rw [hkk1, hdrop, sumSkipList_cons]
          simp [h0]
        rw [hacc]
      · have h0f : (l[k] == 0#32) = false := by
          cases h : (l[k] == 0#32) with
          | false => rfl
          | true => exact absurd h h0
        have hbody := sumContinueBody_step F l nv k acc hklen hk32 h0f
        have hstep : evalStmtFuel (F + 1) sumContinueWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumContinueWhile
                (mkSumEnv l nv (k + 1) (acc + l[k])) := by
          simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcond, hbody]
        rw [hstep]
        have hrec := ih (k + 1) (acc + l[k]) (by omega) (by omega)
        rw [hrec]
        have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
        have hdrop : l.drop k = l[k] :: l.drop (k + 1) :=
          drop_cons_getElem l k hklen
        have hacc : (acc + l[k]) +
              sumSkipList (l.drop (k + 1)) (nv.toNat - (k + 1))
            = acc + sumSkipList (l.drop k) (nv.toNat - k) := by
          rw [hkk1, hdrop, sumSkipList_cons]
          simp [h0f]
          exact BitVec.add_assoc _ _ _
        rw [hacc]
    · have hkk : k = nv.toNat := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv nv.toNat acc) = .ok (.b false) := by
        rw [sumCond_eval l nv nv.toNat acc h32]
        simp
      have hsub : nv.toNat - nv.toNat = 0 := Nat.sub_self _
      have hpre : sumSkipList (l.drop nv.toNat) 0 = 0 := sumSkipList_zero _
      simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        hcond, hsub, hpre]

/-- Loop correctness, out-of-range: the loop reports `OOB` at the end. -/
theorem sumContinueWhile_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ l.length)
    (hlt : l.length < nv.toNat)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F sumContinueWhile (mkSumEnv l nv k acc) = .error .OOB := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt2 : k < l.length
    · have hk32 : k < 2 ^ 32 := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv k acc) = .ok (.b true) := by
        have hkn : k < nv.toNat := by omega
        rw [sumCond_eval l nv k acc hk32]
        simp [hkn]
      by_cases h0 : (l[k] == 0#32) = true
      · have hbody := sumContinueBody_continue F l nv k acc hlt2 hk32 h0
        have hstep : evalStmtFuel (F + 1) sumContinueWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumContinueWhile (mkSumEnv l nv (k + 1) acc) := by
          simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcond, hbody]
        rw [hstep]
        exact ih (k + 1) acc (by omega) (by omega)
      · have h0f : (l[k] == 0#32) = false := by
          cases h : (l[k] == 0#32) with
          | false => rfl
          | true => exact absurd h h0
        have hbody := sumContinueBody_step F l nv k acc hlt2 hk32 h0f
        have hstep : evalStmtFuel (F + 1) sumContinueWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumContinueWhile
                (mkSumEnv l nv (k + 1) (acc + l[k])) := by
          simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler,
            evalStmtWith, hcond, hbody]
        rw [hstep]
        exact ih (k + 1) (acc + l[k]) (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv l.length acc) = .ok (.b true) := by
        rw [sumCond_eval l nv l.length acc hlen32]
        simp [hlt]
      have hbody := sumContinueBody_oob F l nv acc hlen32
      simp [sumContinueWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        hcond, hbody]

/-- Whole-function correctness, in-range (fuel-generalized). -/
theorem evalFuncFuel_sumContinue (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F sumContinueFunc [.arr32 l, .u32 nv] =
      sumContinueFwd l nv := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  have hret := mkSumEnv_s l nv nv.toNat (sumSkipList l nv.toNat)
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          sumContinueWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0))
        = .ok (mkSumEnv l nv nv.toNat
            (BitVec.ofNat 32 0 + sumSkipList (l.drop 0) (nv.toNat - 0)),
            .fellThrough) :=
      sumContinueWhile_correct l nv 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _)
        hle h32 (by cir_fuel)
    simp [evalFuncFuel, sumContinueFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, sumContinueFwd, henv,
      hloopH0, hret, hle]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          sumContinueWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0))
        = .ok (mkSumEnv l nv nv.toNat
            (BitVec.ofNat 32 0 + sumSkipList (l.drop 0) (nv.toNat - 0)),
            .fellThrough) :=
      sumContinueWhile_correct l nv (F + 1) 0 (BitVec.ofNat 32 0)
        (Nat.zero_le _) hle h32 (by cir_fuel)
    simp [evalFuncFuel, sumContinueFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, sumContinueFwd, henv, hloopS, hret, hle]

/-- `emit_correct` for `sum_continue` at the default fuel. -/
theorem emit_correct_sumContinue (l : List (BitVec 32)) (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc sumContinueFunc [.arr32 l, .u32 nv] = sumContinueFwd l nv := by
  have h32 : nv.toNat < 2 ^ 32 := word32_lt_two32_of_fuel _ hfuel
  exact evalFuncFuel_sumContinue EVAL_FUEL l nv hle h32 hfuel

/-- OOB whole-function correctness (fuel-generalized). -/
theorem evalFuncFuel_sumContinue_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hlt : l.length < nv.toNat) (hlen32 : l.length < 2 ^ 32)
    (hF : l.length + 1 ≤ F) :
    evalFuncFuel F sumContinueFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          sumContinueWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) =
        .error .OOB :=
      sumContinueWhile_oob l nv 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hlt
        hlen32 (by cir_fuel)
    simp [evalFuncFuel, sumContinueFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloopH0]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          sumContinueWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) =
        .error .OOB :=
      sumContinueWhile_oob l nv (F + 1) 0 (BitVec.ofNat 32 0) (Nat.zero_le _)
        hlt hlen32 (by cir_fuel)
    simp [evalFuncFuel, sumContinueFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, henv, hloopS]

/-- OOB corollary at the default fuel. -/
theorem emit_correct_sumContinue_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (hlt : l.length < nv.toNat) (hfuel : l.length + 1 ≤ EVAL_FUEL) :
    evalFunc sumContinueFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have hlen32 : l.length < 2 ^ 32 := by cir_fuel
  exact evalFuncFuel_sumContinue_oob EVAL_FUEL l nv hlt hlen32 hfuel

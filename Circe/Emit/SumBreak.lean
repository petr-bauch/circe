/-
Circe.Emit.SumBreak — `sum_break`: bounded sum with early break
on a zero sentinel (Phase 2.3). The loop invariant is existential
in the exit index (the break point is data-dependent).
-/
import Circe.Emit.Fragment
import Circe.Emit.Sum
import Circe.LeafTactics

/-- Prefix sum until the first zero (exclusive) or `k` elements. -/
def sumBreakList : List (BitVec 32) → Nat → BitVec 32
  | [], _ => 0
  | _, 0 => 0
  | x :: xs, k + 1 => if x == 0#32 then 0 else x + sumBreakList xs k

theorem sumBreakList_nil (k : Nat) :
    sumBreakList [] k = 0 := by
  cases k <;> rfl

theorem sumBreakList_zero (l : List (BitVec 32)) :
    sumBreakList l 0 = 0 := by
  cases l <;> rfl

theorem sumBreakList_cons (x : BitVec 32) (xs : List (BitVec 32)) (k : Nat) :
    sumBreakList (x :: xs) (k + 1) =
      if x == 0#32 then 0 else x + sumBreakList xs k := rfl

/-- One loop body: break on a zero element, else accumulate. -/
def sumBreakBody : CStmt :=
  .seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
          .break_ .skip)
       (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
             (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32)))))

/-- Loop: `while (i < n) { ... }` (`cir.for` cond region). -/
def sumBreakWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) sumBreakBody

/-- Canonical CoreIR for `tests/c/sum_break.c`. -/
def sumBreakFunc : Func :=
  ⟨"sum_break",
   [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 32, role := .owned }],
   .u 32,
   .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
   (.seq sumBreakWhile (.return_ (.var "s"))))⟩

/-- Verified forward function for `sum_break` (cf. rendered
    `sum_break_fwd`): the zero-truncated prefix sum; over-long
    bounds fail loudly (the read at the first missing index). -/
def sumBreakFwd (l : List (BitVec 32)) (nv : BitVec 32) : Result Value :=
  if nv.toNat ≤ l.length then .ok (.u32 (sumBreakList l nv.toNat))
  else .error .OOB

theorem sumBreakFwd_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (h : ¬ nv.toNat ≤ l.length) : sumBreakFwd l nv = .error .OOB := by
  simp [sumBreakFwd, h]

theorem sumBreakFwd_ok (l : List (BitVec 32)) (nv : BitVec 32)
    (h : nv.toNat ≤ l.length) :
    sumBreakFwd l nv = .ok (.u32 (sumBreakList l nv.toNat)) := by
  simp [sumBreakFwd, h]

/-- The loop condition reads the index against the bound. -/
theorem sumBreakCond_eval (l : List (BitVec 32)) (nv : BitVec 32)
    (k : Nat) (acc : BitVec 32) (h : k < 2 ^ 32) :
    evalExpr (.ult (.var "i") (.var "n")) (mkSumEnv l nv k acc) =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkSumEnv_i l nv k acc
  have hn := mkSumEnv_n l nv k acc
  simp [evalExpr, hi, hn, ofNat32_ult k nv h]

/-- Body at a zero element: signal `broke`, env untouched. -/
theorem sumBreakBody_break (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = true) :
    evalStmtFuel F sumBreakBody (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv k acc, .broke) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkSumEnv_a l nv k acc
  have hii := mkSumEnv_i l nv k acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv k acc) = .ok (.b true) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget, h0]
  cases F <;>
    simp [sumBreakBody, evalStmtFuel, evalStmtZero, evalStmtWith, hcond]

/-- Body at a nonzero element: accumulate and step. -/
theorem sumBreakBody_step (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (hko : k < l.length) (hk32 : k < 2 ^ 32)
    (h0 : (l[k] == 0#32) = false) :
    evalStmtFuel F sumBreakBody (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv (k + 1) (acc + l[k]), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hko
  have ha := mkSumEnv_a l nv k acc
  have hii := mkSumEnv_i l nv k acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv k acc) = .ok (.b false) := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget, h0]
  have hs : evalExpr (.uadd (.var "s") (.idx "a" (.var "i")))
        (mkSumEnv l nv k acc) = .ok (.u32 (acc + l[k])) := by
    have h1 := mkSumEnv_s l nv k acc
    simp only [evalExpr, h1, ha, hii, hkk, hget]
  have hi2 : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkSumEnv l nv k (acc + l[k])) =
        .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    have h1 := mkSumEnv_i l nv k (acc + l[k])
    simp only [evalExpr, litVal, h1, ofNat32_add_one]
  have up1 := sumEnv_update_s l nv k acc (acc + l[k])
  have up2 := sumEnv_update_i l nv k (k + 1) (acc + l[k])
  cases F <;>
    simp [sumBreakBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hcond, hs, hi2, up1, up2]

/-- The out-of-range step: the sentinel read fails loudly. -/
theorem sumBreakBody_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (hko : ¬ k < l.length) (hk32 : k < 2 ^ 32) :
    evalStmtFuel F sumBreakBody (mkSumEnv l nv k acc) = .error .OOB := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = none :=
    List.getElem?_eq_none (Nat.le_of_not_gt hko)
  have ha := mkSumEnv_a l nv k acc
  have hii := mkSumEnv_i l nv k acc
  have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.lit (.u32 0#32)))
        (mkSumEnv l nv k acc) = .error .OOB := by
    simp only [evalExpr, litVal, ha, hii, hkk, hget]
  cases F <;>
    simp [sumBreakBody, evalStmtFuel, evalStmtZero, evalStmtWith, hcond]

/-! ### Loop correctness (fuel induction) -/

/-- Loop correctness, in-range: exits at some index `k'` (the
    break point or the bound) with the truncated prefix folded. -/
theorem sumBreakWhile_correct (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ nv.toNat) (hlen : nv.toNat ≤ l.length)
    (hF : nv.toNat - k ≤ F) :
    ∃ k', k ≤ k' ∧ k' ≤ nv.toNat ∧
      evalStmtFuel F sumBreakWhile (mkSumEnv l nv k acc) =
        .ok (mkSumEnv l nv k'
          (acc + sumBreakList (l.drop k) (nv.toNat - k)), .fellThrough) := by
  induction F generalizing k acc with
  | zero =>
    have hkn : k = nv.toNat := by omega
    subst hkn
    have hk32 : nv.toNat < 2 ^ 32 := by omega
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkSumEnv l nv nv.toNat acc) = .ok (.b false) := by
      rw [sumBreakCond_eval l nv nv.toNat acc hk32]
      simp
    have hpre : sumBreakList (l.drop nv.toNat) (nv.toNat - nv.toNat) = 0 := by
      simp [sumBreakList_zero]
    refine ⟨nv.toNat, Nat.le_refl _, Nat.le_refl _, ?_⟩
    simp [sumBreakWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler,
      evalStmtWith, hcond, sumBreakList_zero]
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hklen : k < l.length := by omega
      have hcond := sumBreakCond_eval l nv k acc hk32
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv k acc) = .ok (.b true) := by
        rw [hcond]
        simp [hkn]
      by_cases h0 : (l[k] == 0#32) = true
      · have hbody := sumBreakBody_break F l nv k acc hklen hk32 h0
        have hcount : sumBreakList (l.drop k) (nv.toNat - k) = 0 := by
          have hkd : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
          rw [drop_cons_getElem l k hklen, hkd, sumBreakList_cons, if_pos h0]
        refine ⟨k, Nat.le_refl _, by omega, ?_⟩
        simp [sumBreakWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          hcondT, hbody, hcount]
      · have h0f : (l[k] == 0#32) = false := by
          cases hb : (l[k] == 0#32) with
          | false => rfl
          | true => exact absurd hb h0
        have hbody := sumBreakBody_step F l nv k acc hklen hk32 h0f
        have hstep : evalStmtFuel (F + 1) sumBreakWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumBreakWhile
              (mkSumEnv l nv (k + 1) (acc + l[k])) := by
          cir_unfold_leaf (sumBreakWhile, hcondT, hbody)
        obtain ⟨k', hk1, hk2, hrec⟩ :=
          ih (k + 1) (acc + l[k]) (by omega) (by omega)
        refine ⟨k', by omega, hk2, ?_⟩
        rw [hstep, hrec]
        have hkd : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
        have hacc : (acc + l[k]) +
              sumBreakList (l.drop (k + 1)) (nv.toNat - (k + 1)) =
            acc + sumBreakList (l.drop k) (nv.toNat - k) := by
          rw [drop_cons_getElem l k hklen, hkd, sumBreakList_cons, if_neg h0]
          exact BitVec.add_assoc _ _ _
        rw [hacc]
    · have hkn' : k = nv.toNat := by omega
      subst hkn'
      have hk32 : nv.toNat < 2 ^ 32 := by omega
      have hcond := sumBreakCond_eval l nv nv.toNat acc hk32
      have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv nv.toNat acc) = .ok (.b false) := by
        simpa using hcond
      refine ⟨nv.toNat, Nat.le_refl _, Nat.le_refl _, ?_⟩
      simp [sumBreakWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        hcondF, sumBreakList_zero]

/-- Loop failure: with no zero in the buffer, an over-long bound
    walks off the end and the sentinel read errors. -/
theorem sumBreakWhile_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ nv.toNat)
    (hfail : ¬ nv.toNat ≤ l.length)
    (hz : ∀ j (hj : j < l.length), l[j] ≠ 0#32)
    (hvalid : ∀ j : Nat, j < k → j < l.length)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F sumBreakWhile (mkSumEnv l nv k acc) = .error .OOB := by
  induction F generalizing k acc with
  | zero =>
    have hkn : k = nv.toNat := by omega
    have hlt : l.length < nv.toNat := Nat.lt_of_not_ge hfail
    exact absurd (hvalid l.length (by omega)) (Nat.lt_irrefl _)
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hcond := sumBreakCond_eval l nv k acc hk32
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv k acc) = .ok (.b true) := by
        rw [hcond]
        simp [hkn]
      by_cases hko : k < l.length
      · have h0f : (l[k] == 0#32) = false := by
          have hne := hz k hko
          simp [hne]
        have hbody := sumBreakBody_step F l nv k acc hko hk32 h0f
        have hstep : evalStmtFuel (F + 1) sumBreakWhile (mkSumEnv l nv k acc)
            = evalStmtFuel F sumBreakWhile
              (mkSumEnv l nv (k + 1) (acc + l[k])) := by
          cir_unfold_leaf (sumBreakWhile, hcondT, hbody)
        rw [hstep]
        have hvalid' : ∀ j : Nat, j < k + 1 → j < l.length := by
          intro j hj
          by_cases hjk : j < k
          · exact hvalid j hjk
          · have hjk' : j = k := by omega
            rw [hjk']
            exact hko
        exact ih (k + 1) (acc + l[k]) (by omega) hvalid' (by omega)
      · have hbody := sumBreakBody_oob F l nv k acc hko hk32
        cir_unfold_leaf (sumBreakWhile, hcondT, hbody)
    · have hkn' : k = nv.toNat := by omega
      have hlt : l.length < nv.toNat := Nat.lt_of_not_ge hfail
      exact absurd (hvalid l.length (by omega)) (Nat.lt_irrefl _)

/-! ### Whole-function correctness -/

/-- `emit_correct` for `sum_break`, at any fuel covering `n`. -/
theorem evalFuncFuel_sumBreak (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : l.length < 2 ^ 32)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F sumBreakFunc [.arr32 l, .u32 nv] =
      sumBreakFwd l nv := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  cases F with
  | zero =>
    obtain ⟨k', _, _, hloop⟩ :=
      sumBreakWhile_correct l nv 0 0 0 (Nat.zero_le _) hle (by omega)
    have hloopH : evalStmtWith evalStmtZeroHandler
          sumBreakWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0))
        = .ok (mkSumEnv l nv k' ((BitVec.ofNat 32 0) +
            sumBreakList (l.drop 0) (nv.toNat - 0)), .fellThrough) :=
      hloop
    have hret := mkSumEnv_s l nv k' (sumBreakList l nv.toNat)
    simp [evalFuncFuel, sumBreakFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, sumBreakFwd, henv, hloopH,
      hret, hle]
  | succ F =>
    obtain ⟨k', _, _, hloop⟩ :=
      sumBreakWhile_correct l nv (F + 1) 0 0 (Nat.zero_le _) hle (by omega)
    have hloopH : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          sumBreakWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0))
        = .ok (mkSumEnv l nv k' ((BitVec.ofNat 32 0) +
            sumBreakList (l.drop 0) (nv.toNat - 0)), .fellThrough) :=
      hloop
    have hret := mkSumEnv_s l nv k' (sumBreakList l nv.toNat)
    simp [evalFuncFuel, sumBreakFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, sumBreakFwd, henv, hloopH, hret, hle]

/-- `emit_correct` for `sum_break` at the default fuel. -/
theorem emit_correct_sumBreak (l : List (BitVec 32)) (nv : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : l.length < 2 ^ 32)
    (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc sumBreakFunc [.arr32 l, .u32 nv] = sumBreakFwd l nv :=
  evalFuncFuel_sumBreak EVAL_FUEL l nv hle h32 hfuel

/-- OOB corollary: an over-long bound with no zero sentinel
    fails loudly at the first missing index. -/
theorem evalFuncFuel_sumBreak_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hfail : ¬ nv.toNat ≤ l.length)
    (hz : ∀ j (hj : j < l.length), l[j] ≠ 0#32)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F sumBreakFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  have hvalid0 : ∀ j : Nat, j < 0 → j < l.length := by
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  cases F with
  | zero =>
    have hloop : evalStmtWith evalStmtZeroHandler
          sumBreakWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) = .error .OOB :=
      sumBreakWhile_oob l nv 0 0 0 (Nat.zero_le _) hfail hz hvalid0
        (by omega)
    simp [evalFuncFuel, sumBreakFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloop]
  | succ F =>
    have hloop : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          sumBreakWhile (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) = .error .OOB :=
      sumBreakWhile_oob l nv (F + 1) 0 0 (Nat.zero_le _) hfail hz
        hvalid0 (by omega)
    simp [evalFuncFuel, sumBreakFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, henv, hloop]

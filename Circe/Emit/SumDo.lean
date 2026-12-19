/-
Circe.Emit.SumDo — `sum_do`: bounded prefix sum over a
do-while loop (Step 3.0b). The body runs once unconditionally
before the first condition check, so the forward contract is
honest about it: an empty buffer is loud `OOB` at any bound
(the first read already fails), and bound `0` still reads
`a[0]`. Corpus: `tests/c/sum_do.c` → `tests/cir/sum_do.cir`.
-/
import Circe.Emit.Fragment
import Circe.Emit.Sum

/-- The `sum_do` loop: `do { s += a[i]; i++; } while (i < n)`. -/
def sumDoWhile : CStmt :=
  .doWhile_ (.ult (.var "i") (.var "n")) sumBody

/-- Canonical CoreIR for `tests/c/sum_do.c`. -/
def sumDoFunc : Func :=
  ⟨"sum_do",
   [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 32, role := .owned }],
   .u 32,
   .seq (.let_ "s" (.u 32) (.lit (.u32 0#32)))
     (.seq (.let_ "i" (.u 32) (.lit (.u32 0#32)))
           (.seq sumDoWhile (.return_ (.var "s"))))⟩

/-- Verified forward function for `sum_do` (cf. rendered
    `sum_do_fwd`): the first read is unconditional, so the
    empty buffer is `OOB` at every bound and bound `0` sums
    exactly the head element. -/
def sumDoFwd (l : List (BitVec 32)) (nv : BitVec 32) : Result Value :=
  if l.isEmpty then .error .OOB
  else if nv.toNat ≤ l.length then
    .ok (.u32 (prefixSumU32 l (max nv.toNat 1)))
  else .error .OOB

/-- Body step at zero fuel (the do-while handler evaluates the
    body through `evalStmtZeroAux`): same step as `sumBody_eval`. -/
theorem sumDoBody_zeroAux (l : List (BitVec 32)) (nv : BitVec 32)
    (hklen : 0 < l.length) :
    evalStmtZeroAux sumBody (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) =
      .ok (mkSumEnv l nv 1 (l[0]), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 0).toNat = 0 := by simp
  have hget : l[0]? = some l[0] := List.getElem?_eq_getElem hklen
  have hs : evalExpr (.uadd (.var "s") (.idx "a" (.var "i")))
        (mkSumEnv l nv 0 (BitVec.ofNat 32 0)) = .ok (.u32 (l[0])) := by
    have h1 := mkSumEnv_s l nv 0 (BitVec.ofNat 32 0)
    have ha := mkSumEnv_a l nv 0 (BitVec.ofNat 32 0)
    have hii := mkSumEnv_i l nv 0 (BitVec.ofNat 32 0)
    simp only [evalExpr, h1, ha, hii, hkk, hget]
    simp
  have hi2 : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkSumEnv l nv 0 (l[0])) =
        .ok (.u32 (BitVec.ofNat 32 (0 + 1))) := by
    have h1 := mkSumEnv_i l nv 0 (l[0])
    simp only [evalExpr, litVal, h1, ofNat32_add_one]
  have up1 := sumEnv_update_s l nv 0 (BitVec.ofNat 32 0) (l[0])
  have up2 := sumEnv_update_i l nv 0 1 (l[0])
  simp [sumBody, evalStmtZeroAux, evalStmtWith, hs, hi2, up1, up2]

/-- The OOB step at zero fuel on the empty buffer (the
    unconditional first read fails). -/
theorem sumDoBody_zeroAux_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (acc : BitVec 32) (hl : l.length = 0) :
    evalStmtZeroAux sumBody (mkSumEnv l nv 0 acc) = .error .OOB := by
  have hkk : (BitVec.ofNat 32 0).toNat = 0 := by simp
  have hget : l[0]? = none := by
    rw [List.getElem?_eq_none_iff]
    omega
  have ha := mkSumEnv_a l nv 0 acc
  have hii := mkSumEnv_i l nv 0 acc
  have hs : evalExpr (.uadd (.var "s") (.idx "a" (.var "i")))
        (mkSumEnv l nv 0 acc) = .error .OOB := by
    have h1 := mkSumEnv_s l nv 0 acc
    simp only [evalExpr, h1, ha, hii, hkk, hget]
  simp [sumBody, evalStmtZeroAux, evalStmtWith, hs]

/-- Loop correctness, in-range, from index `k ≥ 1` (the recursion
    entry the condition-true arm reaches; `k = 0` is the whole
    function's unconditional first iteration, handled there). -/
theorem sumDoWhile_correct (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk1 : 1 ≤ k) (hk : k < nv.toNat)
    (hlen : nv.toNat ≤ l.length)
    (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
        (mkSumEnv l nv k acc) =
      .ok (mkSumEnv l nv nv.toNat
        (acc + prefixSumU32 (l.drop k) (nv.toNat - k)), .fellThrough) := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    have hklen : k < l.length := by omega
    have hk32 : k < 2 ^ 32 := by omega
    have hbody := sumBody_eval F l nv k acc hklen hk32
    have hk132 : k + 1 < 2 ^ 32 := by omega
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkSumEnv l nv (k + 1) (acc + l[k])) =
        .ok (.b (decide (k + 1 < nv.toNat))) :=
      sumCond_eval l nv (k + 1) (acc + l[k]) hk132
    by_cases hlt : k + 1 < nv.toNat
    · have hstep : evalStmtFuel (F + 1)
            (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
            (mkSumEnv l nv k acc)
          = evalStmtFuel F
            (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
            (mkSumEnv l nv (k + 1) (acc + l[k])) := by
        simp [evalStmtFuel, evalStmtWith, evalStmtSuccHandler,
          hbody, hcond, hlt]
      rw [hstep]
      have hrec := ih (k + 1) (acc + l[k]) (by omega) hlt (by omega)
      rw [hrec]
      have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) :=
        drop_cons_getElem l k hklen
      have hacc : (acc + l[k]) +
            prefixSumU32 (l.drop (k + 1)) (nv.toNat - (k + 1))
          = acc + prefixSumU32 (l.drop k) (nv.toNat - k) := by
        rw [hkk1, hdrop, prefixSumU32_cons]
        exact BitVec.add_assoc _ _ _
      rw [hacc]
    · have hkeq : k + 1 = nv.toNat := by omega
      have hcondf : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv (k + 1) (acc + l[k])) = .ok (.b false) := by
        rw [hcond]
        simp [hlt]
      have hpre : prefixSumU32 (l.drop k) (nv.toNat - k) = l[k] := by
        have h1 : nv.toNat - k = 1 := by omega
        rw [h1, drop_cons_getElem l k hklen, prefixSumU32_cons,
          prefixSumU32_zero]
        simp
      have hstep : evalStmtFuel (F + 1)
            (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
            (mkSumEnv l nv k acc)
          = .ok (mkSumEnv l nv (k + 1) (acc + l[k]), .fellThrough) := by
        simp [evalStmtFuel, evalStmtWith, evalStmtSuccHandler,
          hbody, hcondf]
      rw [hstep, hpre, hkeq]

/-- Loop correctness, out-of-range, from index `k` (the walk
    reaches the end and the next read fails loudly). -/
theorem sumDoWhile_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ l.length)
    (hlt : l.length < nv.toNat)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
        (mkSumEnv l nv k acc) = .error .OOB := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hklen : k < l.length
    · have hk32 : k < 2 ^ 32 := by omega
      have hbody := sumBody_eval F l nv k acc hklen hk32
      have hk132 : k + 1 < 2 ^ 32 := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv l nv (k + 1) (acc + l[k])) = .ok (.b true) := by
        rw [sumCond_eval l nv (k + 1) (acc + l[k]) hk132]
        simp [show k + 1 < nv.toNat by omega]
      have hstep : evalStmtFuel (F + 1)
            (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
            (mkSumEnv l nv k acc)
          = evalStmtFuel F
            (.doWhile_ (.ult (.var "i") (.var "n")) sumBody)
            (mkSumEnv l nv (k + 1) (acc + l[k])) := by
        simp [evalStmtFuel, evalStmtWith, evalStmtSuccHandler,
          hbody, hcond]
      rw [hstep]
      exact ih (k + 1) (acc + l[k]) (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hbody := sumBody_oob F l nv acc hlen32
      simp [evalStmtFuel, evalStmtWith, evalStmtSuccHandler, hbody]

/-- Whole-function correctness, in-range (fuel-generalized). The
    unconditional first iteration is split off (`sumBody_eval` at
    `k = 0`); the tail walk is `sumDoWhile_correct` from `k = 1`. -/
theorem evalFuncFuel_sumDo (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (hne : l ≠ []) (hle : nv.toNat ≤ l.length)
    (h32 : nv.toNat < 2 ^ 32) (hF : nv.toNat ≤ F) :
    evalFuncFuel F sumDoFunc [.arr32 l, .u32 nv] = sumDoFwd l nv := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  cases l with
  | nil => simp at hne
  | cons x xs =>
    have hklen0 : 0 < (x :: xs).length := by simp
    cases F with
    | zero =>
      have hnv0 : nv.toNat = 0 := by omega
      have haux := sumDoBody_zeroAux (x :: xs) nv hklen0
      have hcond1 : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv (x :: xs) nv 1 x) = .ok (.b false) := by
        rw [sumCond_eval _ _ 1 _ (by decide)]
        simp [hnv0]
      have hloopH0 : evalStmtWith evalStmtZeroHandler sumDoWhile
            (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
          = .ok (mkSumEnv (x :: xs) nv 1 x, .fellThrough) := by
        simp [sumDoWhile, evalStmtWith, evalStmtZeroHandler, haux, hcond1,
          List.getElem_cons_zero]
      have hret := mkSumEnv_s (x :: xs) nv 1 x
      have hmax : max nv.toNat 1 = 1 := by omega
      simp [evalFuncFuel, sumDoFunc, bindArgs, evalStmtFuel, evalStmtZero,
        evalStmtWith, evalExpr, litVal, envExtend, sumDoFwd, henv,
        hloopH0, hret, hnv0, hmax, prefixSumU32_cons, prefixSumU32_zero]
    | succ F =>
      have hbody := sumBody_eval F (x :: xs) nv 0 (BitVec.ofNat 32 0)
        hklen0 (by decide)
      have hcond1 : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv (x :: xs) nv 1 x) =
          .ok (.b (decide (1 < nv.toNat))) :=
        sumCond_eval _ _ 1 _ (by decide)
      by_cases hnv1 : nv.toNat ≤ 1
      · have hcondf : evalExpr (.ult (.var "i") (.var "n"))
            (mkSumEnv (x :: xs) nv 1 x) = .ok (.b false) := by
          rw [hcond1]
          simp [show ¬ 1 < nv.toNat by omega]
        have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
              sumDoWhile (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
            = .ok (mkSumEnv (x::xs) nv 1 x, .fellThrough) := by
          simp [sumDoWhile, evalStmtWith, evalStmtSuccHandler,
            hbody, hcondf, List.getElem_cons_zero]
        have hret := mkSumEnv_s (x :: xs) nv 1 x
        have hmax : max nv.toNat 1 = 1 := Nat.max_eq_right hnv1
        simp [evalFuncFuel, sumDoFunc, bindArgs, evalStmtFuel, evalStmtWith,
          evalExpr, litVal, envExtend, sumDoFwd, henv, hloopS, hret, hmax,
          prefixSumU32_cons, prefixSumU32_zero,
          show nv.toNat ≤ xs.length + 1 from hle]
      · have hlt : 1 < nv.toNat := by omega
        have hcondt : evalExpr (.ult (.var "i") (.var "n"))
            (mkSumEnv (x :: xs) nv 1 x) = .ok (.b true) := by
          rw [hcond1]
          simp [hlt]
        have hstep : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
              sumDoWhile (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
            = evalStmtFuel F sumDoWhile (mkSumEnv (x :: xs) nv 1 x) := by
          simp [sumDoWhile, evalStmtWith, evalStmtSuccHandler,
            hbody, hcondt]
        have hloop : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
              sumDoWhile (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
            = .ok (mkSumEnv (x :: xs) nv nv.toNat
                (x + prefixSumU32 xs (nv.toNat - 1)), .fellThrough) := by
          rw [hstep]
          have hrec := sumDoWhile_correct (x :: xs) nv F 1 x
            (Nat.le_refl 1) hlt hle h32 (by omega)
          simpa [sumDoWhile, List.getElem_cons_zero] using hrec
        have hret := mkSumEnv_s (x :: xs) nv nv.toNat
          (x + prefixSumU32 xs (nv.toNat - 1))
        have hmax : max nv.toNat 1 = nv.toNat :=
          Nat.max_eq_left (by omega)
        have hpre2 : prefixSumU32 (x :: xs) nv.toNat
            = x + prefixSumU32 xs (nv.toNat - 1) := by
          cases h : nv.toNat with
          | zero => omega
          | succ m => simp [prefixSumU32_cons]
        simp [evalFuncFuel, sumDoFunc, bindArgs, evalStmtFuel, evalStmtWith,
          evalExpr, litVal, envExtend, sumDoFwd, henv, hloop, hret, hmax,
          hpre2, show nv.toNat ≤ xs.length + 1 from hle]

/-- `emit_correct` for `sum_do` at the default fuel. -/
theorem emit_correct_sumDo (l : List (BitVec 32)) (nv : BitVec 32)
    (hne : l ≠ []) (hle : nv.toNat ≤ l.length)
    (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc sumDoFunc [.arr32 l, .u32 nv] = sumDoFwd l nv := by
  have h32 : nv.toNat < 2 ^ 32 := word32_lt_two32_of_fuel _ hfuel
  exact evalFuncFuel_sumDo EVAL_FUEL l nv hne hle h32 hfuel

/-- OOB whole-function correctness (fuel-generalized): the
    unconditional first read fails on the empty buffer at any
    bound, and an over-long bound walks off the end. -/
theorem evalFuncFuel_sumDo_oob (F : Nat) (l : List (BitVec 32))
    (nv : BitVec 32)
    (h : l = [] ∨ l.length < nv.toNat)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length + 1 ≤ F) :
    evalFuncFuel F sumDoFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv)]
      = mkSumEnv l nv 0 (BitVec.ofNat 32 0) := rfl
  cases F with
  | zero => omega
  | succ F =>
    cases l with
    | nil =>
      have hbody : evalStmtFuel F sumBody
            (mkSumEnv [] nv 0 (BitVec.ofNat 32 0)) = .error .OOB :=
        sumBody_oob F [] nv (BitVec.ofNat 32 0) hlen32
      have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            sumDoWhile (mkSumEnv [] nv 0 (BitVec.ofNat 32 0))
          = .error .OOB := by
        simp [sumDoWhile, evalStmtWith, evalStmtSuccHandler, hbody]
      simp [evalFuncFuel, sumDoFunc, bindArgs, evalStmtFuel, evalStmtWith,
        evalExpr, litVal, envExtend, henv, hloopS]
    | cons x xs =>
      have hlt : (x :: xs).length < nv.toNat := by
        cases h with
        | inl hh => simp at hh
        | inr hh => exact hh
      have hklen0 : 0 < (x :: xs).length := by simp
      have hbody := sumBody_eval F (x :: xs) nv 0 (BitVec.ofNat 32 0)
        hklen0 (by decide)
      have hcond1 : evalExpr (.ult (.var "i") (.var "n"))
          (mkSumEnv (x :: xs) nv 1 x) = .ok (.b true) := by
        rw [sumCond_eval _ _ 1 _ (by decide)]
        simp [show (1:Nat) < nv.toNat by omega]
      have hstep : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            sumDoWhile (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
          = evalStmtFuel F sumDoWhile (mkSumEnv (x :: xs) nv 1 x) := by
        simp [sumDoWhile, evalStmtWith, evalStmtSuccHandler,
          hbody, hcond1]
      have hloop : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            sumDoWhile (mkSumEnv (x :: xs) nv 0 (BitVec.ofNat 32 0))
          = .error .OOB := by
        rw [hstep]
        exact sumDoWhile_oob (x :: xs) nv F 1 x (by simp) hlt hlen32
          (by simp at hF ⊢; omega)
      simp [evalFuncFuel, sumDoFunc, bindArgs, evalStmtFuel, evalStmtWith,
        evalExpr, litVal, envExtend, henv, hloop]

/-- OOB corollary at the default fuel. -/
theorem emit_correct_sumDo_oob (l : List (BitVec 32)) (nv : BitVec 32)
    (h : l = [] ∨ l.length < nv.toNat)
    (hfuel : l.length + 1 ≤ EVAL_FUEL) :
    evalFunc sumDoFunc [.arr32 l, .u32 nv] = .error .OOB := by
  have hlen32 : l.length < 2 ^ 32 := by cir_fuel
  exact evalFuncFuel_sumDo_oob EVAL_FUEL l nv h hlen32 hfuel

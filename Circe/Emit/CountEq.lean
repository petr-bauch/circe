/-
Circe.Emit.CountEq — `count_eq`: bounded counting loop over a
length-paired array (Phase 2.2; canonical `Func`, forward, loop
invariant, fuel-generalized correctness, mirroring `Sum`).
-/
import Circe.Emit.Fragment

/-! ## `sum_array`: bounded loop over a length-paired array -/


/-- Splitting a drop at a valid index exposes head and tail. -/
theorem drop_cons_getElem (l : List (BitVec 32)) (k : Nat)
    (h : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk : k < xs.length := by
        simp only [List.length_cons] at h
        omega
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih k hk


/-- One counting step: 1 when the element equals the needle. -/
def countStep (x nd : BitVec 32) : BitVec 32 :=
  if x == nd then 1 else 0

/-- Wrapping count of `nd` among the first `k` elements. -/
def countEqList : List (BitVec 32) → BitVec 32 → Nat → BitVec 32
  | [], _, _ => 0
  | _, _, 0 => 0
  | x :: xs, nd, k + 1 => countStep x nd + countEqList xs nd k

theorem countEqList_nil (nd : BitVec 32) (k : Nat) :
    countEqList [] nd k = 0 := by
  cases k <;> rfl

theorem countEqList_zero (l : List (BitVec 32)) (nd : BitVec 32) :
    countEqList l nd 0 = 0 := by
  cases l <;> rfl

theorem countEqList_cons (x nd : BitVec 32) (xs : List (BitVec 32)) (k : Nat) :
    countEqList (x :: xs) nd (k + 1) =
      countStep x nd + countEqList xs nd k := rfl

/-! ### Canonical CoreIR + verified forward function -/

/-- Loop body: `s = s + a[i]; i = i + 1` (wrapping `u32`, plain `cir.add`;
    `cir.for` step region). The `1` is written `1#32` (`ofNat`-headed):
    simp's simprocs normalize `1` to `1#32`, so rewrite rules must use the
    normal form to match. -/
def countEqBody : CStmt :=
  .seq (.assign "c" (.tif (.ueq (.idx "a" (.var "i")) (.var "needle"))
        (.uadd (.var "c") (.lit (.u32 1#32))) (.var "c")))
       (.assign "i" (.uadd (.var "i") (.lit (.u32 1#32))))

/-- Loop: `while (i < n) { ... }` (`cir.for` cond region). -/
def countEqWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) countEqBody

/-- Canonical CoreIR for `tests/c/sum_array.c`. `a` is a `sharedBorrow`
    (pure list value, copy semantics); `n` is the 32-bit length
    (C `size_t` lengths must fit 32 bits — `validate` narrows
    them, runtime excess is `OOB`). The static array bound (4096) equals
    `EVAL_FUEL`: capacity and fuel coincide by construction. -/
def countEqFunc : Func :=
  ⟨"count_eq",
   [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 32, role := .owned },
    { name := "needle", ty := .u 32, role := .owned }],
   .u 32,
   .seq (.let_ "c" (.u 32) (.lit (.u32 0)))
   (.seq (.let_ "i" (.u 32) (.lit (.u32 0)))
   (.seq countEqWhile
         (.return_ (.var "c"))))⟩

/-- Value-level forward function for `sum_array` (cf. rendered `sum_fwd`):
    wrapping prefix sum of the first `n` elements; `OOB` when `n` exceeds
    the array (C would read out of bounds there — UB made loud). -/
def countEqFwd (l : List (BitVec 32)) (n nd : BitVec 32) : Result Value :=
  if n.toNat ≤ l.length then .ok (.u32 (countEqList l nd n.toNat))
  else .error .OOB

/-- OOB corollary helper: `countEqFwd` reports `OOB` exactly off-range. -/
theorem countEqFwd_oob (l : List (BitVec 32)) (n nd : BitVec 32)
    (h : ¬ n.toNat ≤ l.length) : countEqFwd l n nd = .error .OOB := by
  simp [countEqFwd, h]

theorem countEqFwd_ok (l : List (BitVec 32)) (n nd : BitVec 32)
    (h : n.toNat ≤ l.length) :
    countEqFwd l n nd = .ok (.u32 (countEqList l nd n.toNat)) := by
  simp [countEqFwd, h]


/-! ### Loop invariant -/

/-- Loop environments: index `k` and accumulator, array and bound fixed. -/
def mkCountEqEnv (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) : Env :=
  [("i", .u32 (BitVec.ofNat 32 k)), ("c", .u32 acc),
   ("a", .arr32 l), ("n", .u32 nv), ("needle", .u32 nd)]

theorem mkCountEqEnv_i (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCountEqEnv l nv nd k acc) "i" =
      some (.u32 (BitVec.ofNat 32 k)) := by
  simp [mkCountEqEnv, envLookup]

theorem mkCountEqEnv_c (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCountEqEnv l nv nd k acc) "c" = some (.u32 acc) := by
  simp [mkCountEqEnv, envLookup, show ("c" : String) ≠ "i" by decide]

theorem mkCountEqEnv_a (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCountEqEnv l nv nd k acc) "a" = some (.arr32 l) := by
  simp [mkCountEqEnv, envLookup, show ("a" : String) ≠ "i" by decide,
    show ("a" : String) ≠ "c" by decide]

theorem mkCountEqEnv_n (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCountEqEnv l nv nd k acc) "n" = some (.u32 nv) := by
  simp [mkCountEqEnv, envLookup, show ("n" : String) ≠ "i" by decide,
    show ("n" : String) ≠ "c" by decide,
    show ("n" : String) ≠ "a" by decide]


theorem mkCountEqEnv_needle (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCountEqEnv l nv nd k acc) "needle" =
      some (.u32 nd) := by
  simp [mkCountEqEnv, envLookup, show ("needle" : String) ≠ "i" by decide,
    show ("needle" : String) ≠ "c" by decide,
    show ("needle" : String) ≠ "a" by decide,
    show ("needle" : String) ≠ "n" by decide]

/-- Updating `s` in a loop env stays a loop env. -/
theorem countEqEnv_update_c (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc v : BitVec 32) :
    envUpdate (mkCountEqEnv l nv nd k acc) "c" (.u32 v) =
      some (mkCountEqEnv l nv nd k v) := by
  simp [mkCountEqEnv, envUpdate, show ("c" : String) ≠ "i" by decide]

/-- Updating `i` in a loop env stays a loop env. -/
theorem countEqEnv_update_i (l : List (BitVec 32)) (nv nd : BitVec 32) (k k' : Nat)
    (acc : BitVec 32) :
    envUpdate (mkCountEqEnv l nv nd k acc) "i" (.u32 (BitVec.ofNat 32 k')) =
      some (mkCountEqEnv l nv nd k' acc) := by
  simp [mkCountEqEnv, envUpdate]

/-- The loop condition reads the index against the bound. -/
theorem countEqCond_eval (l : List (BitVec 32)) (nv nd : BitVec 32) (k : Nat)
    (acc : BitVec 32) (h : k < 2 ^ 32) :
    evalExpr (.ult (.var "i") (.var "n")) (mkCountEqEnv l nv nd k acc) =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkCountEqEnv_i l nv nd k acc
  have hn := mkCountEqEnv_n l nv nd k acc
  simp [evalExpr, hi, hn, ofNat32_ult k nv h]

/-- One body step advances index and accumulator (any fuel: loop-free). -/
theorem countEqBody_eval (F : Nat) (l : List (BitVec 32)) (nv nd : BitVec 32)
    (k : Nat) (acc : BitVec 32)
    (hklen : k < l.length) (hk32 : k < 2 ^ 32) :
    evalStmtFuel F countEqBody (mkCountEqEnv l nv nd k acc) =
      .ok (mkCountEqEnv l nv nd (k + 1) (acc + countStep l[k] nd), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 k).toNat = k := ofNat32_toNat k hk32
  have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hklen
  have hs : evalExpr (.tif (.ueq (.idx "a" (.var "i")) (.var "needle"))
        (.uadd (.var "c") (.lit (.u32 1#32))) (.var "c"))
        (mkCountEqEnv l nv nd k acc) =
      .ok (.u32 (acc + countStep l[k] nd)) := by
    have h1 := mkCountEqEnv_c l nv nd k acc
    have ha := mkCountEqEnv_a l nv nd k acc
    have hii := mkCountEqEnv_i l nv nd k acc
    have hnd := mkCountEqEnv_needle l nv nd k acc
    have hcond : evalExpr (.ueq (.idx "a" (.var "i")) (.var "needle"))
        (mkCountEqEnv l nv nd k acc) = .ok (.b (l[k] == nd)) := by
      simp only [evalExpr, ha, hii, hnd, hkk, hget]
    cases hb : (l[k] == nd) with
    | true =>
      rw [evalExpr_tif_true _ _ _ _
        (show evalExpr (.ueq (.idx "a" (.var "i")) (.var "needle"))
          (mkCountEqEnv l nv nd k acc) = .ok (.b true) by rw [hcond, hb])]
      simp [evalExpr, litVal, h1, countStep, hb]
    | false =>
      rw [evalExpr_tif_false _ _ _ _
        (show evalExpr (.ueq (.idx "a" (.var "i")) (.var "needle"))
          (mkCountEqEnv l nv nd k acc) = .ok (.b false) by rw [hcond, hb])]
      simp [evalExpr, h1, countStep, hb]
  have hi2 : evalExpr (.uadd (.var "i") (.lit (.u32 1#32)))
        (mkCountEqEnv l nv nd k (acc + countStep l[k] nd)) =
        .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    have h1 := mkCountEqEnv_i l nv nd k (acc + countStep l[k] nd)
    simp only [evalExpr, litVal, h1, ofNat32_add_one]
  have up1 := countEqEnv_update_c l nv nd k acc (acc + countStep l[k] nd)
  have up2 := countEqEnv_update_i l nv nd k (k + 1) (acc + countStep l[k] nd)
  cases F <;>
    simp [countEqBody, evalStmtFuel, evalStmtZero, evalStmtWith, hs, hi2, up1, up2]

/-- The OOB step: at `k = length` the index read fails loudly
    (independent of the bound `n`). -/
theorem countEqBody_oob (F : Nat) (l : List (BitVec 32)) (nv nd : BitVec 32)
    (acc : BitVec 32) (h32 : l.length < 2 ^ 32) :
    evalStmtFuel F countEqBody
        (mkCountEqEnv l nv nd l.length acc) = .error .OOB := by
  have hkk : (BitVec.ofNat 32 l.length).toNat = l.length :=
    ofNat32_toNat _ h32
  have hget : l[l.length]? = none :=
    List.getElem?_eq_none (Nat.le_refl _)
  have ha := mkCountEqEnv_a l nv nd l.length acc
  have hii := mkCountEqEnv_i l nv nd l.length acc
  have hs : evalExpr (.tif (.ueq (.idx "a" (.var "i")) (.var "needle"))
        (.uadd (.var "c") (.lit (.u32 1#32))) (.var "c"))
        (mkCountEqEnv l nv nd l.length acc) = .error .OOB := by
    have hnd := mkCountEqEnv_needle l nv nd l.length acc
    simp [evalExpr, ha, hii, hnd, hkk, hget]
  cases F <;>
    simp [countEqBody, evalStmtFuel, evalStmtZero, evalStmtWith, hs]

/-- Loop correctness, in-range: the loop folds the remaining suffix. -/
theorem countEqWhile_correct (l : List (BitVec 32)) (nv nd : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ nv.toNat)
    (hlen : nv.toNat ≤ l.length)
    (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F countEqWhile (mkCountEqEnv l nv nd k acc) =
      .ok (mkCountEqEnv l nv nd nv.toNat
        (acc + countEqList (l.drop k) nd (nv.toNat - k)), .fellThrough) := by
  induction F generalizing k acc with
  | zero =>
    have hkk : k = nv.toNat := by omega
    subst hkk
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkCountEqEnv l nv nd nv.toNat acc) = .ok (.b false) := by
      simpa using (countEqCond_eval l nv nd nv.toNat acc h32)
    have hsub : nv.toNat - nv.toNat = 0 := Nat.sub_self _
    have hpre : countEqList (l.drop nv.toNat) nd 0 = 0 := countEqList_zero _ nd
    simp [countEqWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler, evalStmtWith,
      hcond, hsub, hpre]
  | succ F ih =>
    by_cases hlt : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hklen : k < l.length := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkCountEqEnv l nv nd k acc) = .ok (.b true) := by
        simpa [hlt] using (countEqCond_eval l nv nd k acc hk32)
      have hbody := countEqBody_eval F l nv nd k acc hklen hk32
      have hstep : evalStmtFuel (F + 1) countEqWhile (mkCountEqEnv l nv nd k acc)
          = evalStmtFuel F countEqWhile (mkCountEqEnv l nv nd (k + 1) (acc + countStep l[k] nd)) := by
        simp [countEqWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith, hcond,
          hbody]
      rw [hstep]
      have hrec := ih (k + 1) (acc + countStep l[k] nd) (by omega) (by omega)
      rw [hrec]
      have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) :=
        drop_cons_getElem l k hklen
      have hacc : (acc + countStep l[k] nd) +
            countEqList (l.drop (k + 1)) nd (nv.toNat - (k + 1))
          = acc + countEqList (l.drop k) nd (nv.toNat - k) := by
        rw [hkk1, hdrop, countEqList_cons]
        exact BitVec.add_assoc _ _ _
      rw [hacc]
    · have hkk : k = nv.toNat := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkCountEqEnv l nv nd nv.toNat acc) = .ok (.b false) := by
        simpa using (countEqCond_eval l nv nd nv.toNat acc h32)
      have hsub : nv.toNat - nv.toNat = 0 := Nat.sub_self _
      have hpre : countEqList (l.drop nv.toNat) nd 0 = 0 := countEqList_zero _ nd
      simp [countEqWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith, hcond,
        hsub, hpre]

/-- Loop correctness, out-of-range: the loop reports `OOB` at the end.
    Note the bound is on the *length* (`hlen32`): `n` itself may exceed
    32 bits here (that is the OOB case); indices never pass `length`. -/
theorem countEqWhile_oob (l : List (BitVec 32)) (nv nd : BitVec 32)
    (F k : Nat) (acc : BitVec 32)
    (hk : k ≤ l.length)
    (hlt : l.length < nv.toNat)
    (hlen32 : l.length < 2 ^ 32)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F countEqWhile (mkCountEqEnv l nv nd k acc) = .error .OOB := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt2 : k < l.length
    · have hk32 : k < 2 ^ 32 := by omega
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkCountEqEnv l nv nd k acc) = .ok (.b true) := by
        have hkn : k < nv.toNat := by omega
        simpa [hkn] using (countEqCond_eval l nv nd k acc hk32)
      have hbody := countEqBody_eval F l nv nd k acc hlt2 hk32
      have hstep : evalStmtFuel (F + 1) countEqWhile (mkCountEqEnv l nv nd k acc)
          = evalStmtFuel F countEqWhile (mkCountEqEnv l nv nd (k + 1) (acc + countStep l[k] nd)) := by
        simp [countEqWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith, hcond,
          hbody]
      rw [hstep]
      exact ih (k + 1) (acc + countStep l[k] nd) (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
          (mkCountEqEnv l nv nd l.length acc) = .ok (.b true) := by
        simpa [hlt] using
          (countEqCond_eval l nv nd l.length acc hlen32)
      have hbody := countEqBody_oob F l nv nd acc hlen32
      simp [countEqWhile, evalStmtFuel, evalStmtSuccHandler, evalStmtWith, hcond,
        hbody]

/-! ### Whole-function correctness (fuel-generalized, then instantiated) -/

/-- `emit_correct` for `sum`, at any fuel covering `n`. -/
theorem evalFuncFuel_countEq (F : Nat) (l : List (BitVec 32)) (nv nd : BitVec 32)
    (hle : nv.toNat ≤ l.length) (h32 : nv.toNat < 2 ^ 32)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F countEqFunc [.arr32 l, .u32 nv, .u32 nd] = countEqFwd l nv nd := by
  -- Stated with `ofNat`-headed zeros (simp's simprocs normalize `0` to
  -- `0#32`, so `OfNat`-headed forms would not match after normalization).
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("c", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv), ("needle", .u32 nd)]
      = mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0) := rfl
  have hret := mkCountEqEnv_c l nv nd nv.toNat (countEqList l nd nv.toNat)
  -- The loop `have`s match simp's *unfolded* handler forms (the fuel
  -- equations necessarily unfold the loop while evaluating the lets, so a
  -- folded `evalStmtFuel` statement could never match). Handlers are named
  -- definitions (`evalStmtZeroHandler` / `evalStmtSuccHandler`), so the
  -- rules match syntactically; each is proved from the corresponding loop
  -- theorem by definitional unfolding (`exact` checks up to defeq).
  cases F with
  | zero =>
    -- Inside the zero branch `hF` forces `nv.toNat = 0`.
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          countEqWhile (mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0))
        = .ok (mkCountEqEnv l nv nd nv.toNat
            (BitVec.ofNat 32 0 + countEqList (l.drop 0) nd (nv.toNat - 0)),
            .fellThrough) :=
      countEqWhile_correct l nv nd 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hle h32
        (by cir_fuel)
    simp [evalFuncFuel, countEqFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, countEqFwd, henv, hloopH0, hret,
      hle]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          countEqWhile (mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0))
        = .ok (mkCountEqEnv l nv nd nv.toNat
            (BitVec.ofNat 32 0 + countEqList (l.drop 0) nd (nv.toNat - 0)),
            .fellThrough) :=
      countEqWhile_correct l nv nd (F + 1) 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hle
        h32 (by cir_fuel)
    simp [evalFuncFuel, countEqFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, countEqFwd, henv, hloopS, hret, hle]

/-- `emit_correct` for `sum` at the default fuel. -/
theorem emit_correct_countEq (l : List (BitVec 32)) (nv nd : BitVec 32)
    (hle : nv.toNat ≤ l.length) (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc countEqFunc [.arr32 l, .u32 nv, .u32 nd] = countEqFwd l nv nd := by
  have h32 : nv.toNat < 2 ^ 32 := word32_lt_two32_of_fuel _ hfuel
  exact evalFuncFuel_countEq EVAL_FUEL l nv nd hle h32 hfuel

/-- OOB corollary: over-long lengths fail loudly on both sides. -/
theorem evalFuncFuel_countEq_oob (F : Nat) (l : List (BitVec 32))
    (nv nd : BitVec 32)
    (hlt : l.length < nv.toNat) (hlen32 : l.length < 2 ^ 32)
    (hF : l.length + 1 ≤ F) :
    evalFuncFuel F countEqFunc [.arr32 l, .u32 nv, .u32 nd] = .error .OOB := by
  -- `ofNat`-headed zeros (see `evalFuncFuel_countEq`).
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("c", .u32 (BitVec.ofNat 32 0)),
        ("a", .arr32 l), ("n", .u32 nv), ("needle", .u32 nd)]
      = mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0) := rfl
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          countEqWhile (mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0)) = .error .OOB :=
      countEqWhile_oob l nv nd 0 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hlt hlen32
        (by cir_fuel)
    simp [evalFuncFuel, countEqFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloopH0]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          countEqWhile (mkCountEqEnv l nv nd 0 (BitVec.ofNat 32 0)) = .error .OOB :=
      countEqWhile_oob l nv nd (F + 1) 0 (BitVec.ofNat 32 0) (Nat.zero_le _) hlt
        hlen32 (by cir_fuel)
    simp [evalFuncFuel, countEqFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, henv, hloopS]

/-- OOB corollary at the default fuel. -/
theorem emit_correct_countEq_oob (l : List (BitVec 32)) (nv nd : BitVec 32)
    (hlt : l.length < nv.toNat) (hfuel : l.length + 1 ≤ EVAL_FUEL) :
    evalFunc countEqFunc [.arr32 l, .u32 nv, .u32 nd] = .error .OOB := by
  have hlen32 : l.length < 2 ^ 32 := by cir_fuel
  exact evalFuncFuel_countEq_oob EVAL_FUEL l nv nd hlt hlen32 hfuel

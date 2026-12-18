/-
Circe.Emit.Scale — the bounded in-place scaling kernel `scale`
(`a[i] = a[i] * f`, `i in [0, n)`): a writer-loop fragment mirroring
`xor_n` (K2 precedent: `u64` indices faithful to CIRGen, implicit
array return through the `mutBorrow` param), with forward and
`emit_correct` proofs.
-/
import Circe.Emit.Fragment
import Circe.LeafTactics

/-- Loop body: `out[i] = a[i] ^ b[i]; i++` (one `cir.xor` + one
    word-store, the `cir.for` step region). -/
def scaleBody : CStmt :=
  .seq (.arrSet "a" (.var "i")
           (.umul (.idxu "a" (.var "i")) (.var "f")))
       (.assign "i" (.uadd (.var "i")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < n) { ... }` (`cir.for` cond region). -/
def scaleWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) scaleBody

/-- Canonical CoreIR for `tests/c/scale.c`: single bounded `for`
    (`i in [0, n)`), one `cir.mul` + one word-store per iteration,
    in place on `a`. -/
def scaleFunc : Func :=
  ⟨"scale",
   [{ name := "a", ty := .array (.u 32) 4096, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "f", ty := .u 32, role := .owned }],
   .array (.u 32) 4096,
   .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq scaleWhile (.return_ (.var "a")))⟩

/-- Prefix scale: first `n` words of `o` multiplied by `f` in place
    (out-of-bounds indices keep the old word via `getD`; unreachable
    under the length hypotheses the forward checks). -/
def scaleList (o : List (BitVec 32)) (fv : BitVec 32) : Nat → List (BitVec 32)
  | 0 => o
  | n+1 =>
    ((scaleList o fv n).set n (((scaleList o fv n)[n]?.getD 0) * fv))

/-- Unfolding the last step (definitional). -/
theorem scaleList_succ (o : List (BitVec 32)) (fv : BitVec 32) (n : Nat) :
    scaleList o fv (n + 1) =
      ((scaleList o fv n).set n
        (((scaleList o fv n)[n]?.getD 0) * fv)) := rfl

/-- The prefix keeps its length. -/
theorem scaleList_length (o : List (BitVec 32)) (fv : BitVec 32) (n : Nat) :
    (scaleList o fv n).length = o.length := by
  induction n generalizing o with
  | zero => rfl
  | succ k ih => simp [scaleList, ih, List.length_set]

/-- Value-level forward for `scale`: the scaled prefix, `OOB` when
    `n` exceeds the buffer (C would read/write out of bounds — UB
    made loud, reads before the write). -/
def scaleFwd (o : List (BitVec 32)) (fv : BitVec 32) (n : BitVec 64) :
    Result Value :=
  if n.toNat ≤ o.length then
    .ok (.arr32 (scaleList o fv n.toNat))
  else .error .OOB

/-! ### Loop-env lemmas -/

/-- Loop env: index `k`, current list `cur` (`n`/`f` fixed). -/
def mkScaleEnv (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) : Env :=
  [("i", .u64 (BitVec.ofNat 64 k)), ("a", .arr32 cur),
   ("n", .u64 nv), ("f", .u32 fv)]

theorem mkScaleEnv_i (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkScaleEnv nv fv k cur) "i" =
      some (.u64 (BitVec.ofNat 64 k)) := by
  simp [mkScaleEnv, envLookup]

theorem mkScaleEnv_a (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkScaleEnv nv fv k cur) "a" = some (.arr32 cur) := by
  simp [mkScaleEnv, envLookup, show ("a" : String) ≠ "i" by decide]

theorem mkScaleEnv_n (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkScaleEnv nv fv k cur) "n" = some (.u64 nv) := by
  simp [mkScaleEnv, envLookup, show ("n" : String) ≠ "i" by decide,
    show ("n" : String) ≠ "a" by decide]

theorem mkScaleEnv_f (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkScaleEnv nv fv k cur) "f" = some (.u32 fv) := by
  simp [mkScaleEnv, envLookup, show ("f" : String) ≠ "i" by decide,
    show ("f" : String) ≠ "a" by decide,
    show ("f" : String) ≠ "n" by decide]

/-- Updating `a` in a loop env stays a loop env. -/
theorem scaleEnv_update_a (nv : BitVec 64) (fv : BitVec 32)
    (k : Nat) (cur v : List (BitVec 32)) :
    envUpdate (mkScaleEnv nv fv k cur) "a" (.arr32 v) =
      some (mkScaleEnv nv fv k v) := by
  simp [mkScaleEnv, envUpdate, show ("a" : String) ≠ "i" by decide]

/-- Updating `i` in a loop env stays a loop env. -/
theorem scaleEnv_update_i (nv : BitVec 64) (fv : BitVec 32)
    (k k' : Nat) (cur : List (BitVec 32)) :
    envUpdate (mkScaleEnv nv fv k cur) "i"
        (.u64 (BitVec.ofNat 64 k')) =
      some (mkScaleEnv nv fv k' cur) := by
  simp [mkScaleEnv, envUpdate]

/-- The loop condition reads the index against the bound. -/
theorem scaleCond_eval (nv : BitVec 64) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) (h : k < 2 ^ 64) :
    evalExpr (.ult (.var "i") (.var "n")) (mkScaleEnv nv fv k cur) =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkScaleEnv_i nv fv k cur
  have hn := mkScaleEnv_n nv fv k cur
  simp [evalExpr, hi, hn, ofNat64_ult k nv h]

/-- The prefix-update commutes with the spec tail (invariant
    maintenance, shared by the ok and `OOB` inductions). -/
theorem scaleCur_step (o : List (BitVec 32)) (fv : BitVec 32) (k : Nat)
    (cur : List (BitVec 32))
    (hcur : cur = scaleList o fv k)
    (hko : k < cur.length) :
    cur.set k (cur[k] * fv) = scaleList o fv (k + 1) := by
  have hgeto : cur[k]? = some cur[k] := List.getElem?_eq_getElem hko
  subst hcur
  rw [scaleList_succ]
  have e1 : ((scaleList o fv k)[k]?.getD 0) = (scaleList o fv k)[k] := by
    simp [hgeto]
  rw [e1]

/-- One body step scales the `k`-th word and advances the index
    (any fuel: loop-free). -/
theorem scaleBody_eval (F : Nat) (nv : BitVec 64) (fv : BitVec 32)
    (k : Nat) (cur : List (BitVec 32))
    (hko : k < cur.length) (hk64 : k < 2 ^ 64) :
    evalStmtFuel F scaleBody (mkScaleEnv nv fv k cur) =
      .ok (mkScaleEnv nv fv (k + 1) (cur.set k (cur[k] * fv)),
        .fellThrough) := by
  have hkk : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hgeto : cur[k]? = some cur[k] := List.getElem?_eq_getElem hko
  have hmul : evalExpr
        (.umul (.idxu "a" (.var "i")) (.var "f"))
        (mkScaleEnv nv fv k cur) = .ok (.u32 (cur[k] * fv)) := by
    have ha := mkScaleEnv_a nv fv k cur
    have hf := mkScaleEnv_f nv fv k cur
    have hi := mkScaleEnv_i nv fv k cur
    simp only [evalExpr, ha, hf, hi, hkk, hgeto]
  have hi2 : evalExpr (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
        (mkScaleEnv nv fv k (cur.set k (cur[k] * fv))) =
        .ok (.u64 (BitVec.ofNat 64 (k + 1))) := by
    have h1 := mkScaleEnv_i nv fv k (cur.set k (cur[k] * fv))
    simp only [evalExpr, litVal, h1, ofNat64_add_one]
  have up1 := scaleEnv_update_a nv fv k cur (cur.set k (cur[k] * fv))
  have up2 := scaleEnv_update_i nv fv k (k + 1) (cur.set k (cur[k] * fv))
  have hi0 := mkScaleEnv_i nv fv k cur
  have hie : evalExpr (.var "i") (mkScaleEnv nv fv k cur) =
      .ok (.u64 (BitVec.ofNat 64 k)) := by
    simp [evalExpr, hi0]
  have harr0 := mkScaleEnv_a nv fv k cur
  -- `simp only` (no `BitVec` mod-normalization): `hkk` aligns the
  -- `i.toNat` index the evaluator produces with `k` (N9 precedent).
  cases F <;>
    simp only [scaleBody, evalStmtFuel, evalStmtZero, evalStmtWith, hie, hmul, harr0, hkk, hgeto, up1, hi2, up2]

/-- The out-of-range step: the read (and write) at `k` fails loudly;
    `OOB` propagates through the body. -/
theorem scaleBody_oob (F : Nat) (nv : BitVec 64) (fv : BitVec 32)
    (k : Nat) (cur : List (BitVec 32))
    (hko : ¬ k < cur.length) (hk64 : k < 2 ^ 64) :
    evalStmtFuel F scaleBody (mkScaleEnv nv fv k cur) = .error .OOB := by
  have hkk : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hi0 := mkScaleEnv_i nv fv k cur
  have hgeto : cur[k]? = none :=
    List.getElem?_eq_none (Nat.le_of_not_gt hko)
  have hmulerr : evalExpr
        (.umul (.idxu "a" (.var "i")) (.var "f"))
        (mkScaleEnv nv fv k cur) = .error .OOB := by
    have ha := mkScaleEnv_a nv fv k cur
    have hf := mkScaleEnv_f nv fv k cur
    have hi := mkScaleEnv_i nv fv k cur
    simp only [evalExpr, ha, hf, hi, hkk, hgeto]
  have hie : evalExpr (.var "i") (mkScaleEnv nv fv k cur) =
      .ok (.u64 (BitVec.ofNat 64 k)) := by
    simp [evalExpr, hi0]
  cases F <;>
    simp only [scaleBody, evalStmtFuel, evalStmtZero, evalStmtWith, hie, hmulerr]

/-! ### Loop correctness (fuel induction) -/

/-- Loop correctness, in-range: the loop scales the remaining suffix. -/
theorem scaleWhile_correct (o : List (BitVec 32)) (fv : BitVec 32)
    (nv : BitVec 64) (F k : Nat) (cur : List (BitVec 32))
    (hk : k ≤ nv.toNat)
    (hlen : nv.toNat ≤ o.length)
    (hcur : cur = scaleList o fv k)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F scaleWhile (mkScaleEnv nv fv k cur) =
      .ok (mkScaleEnv nv fv nv.toNat (scaleList o fv nv.toNat),
        .fellThrough) := by
  induction F generalizing k cur with
  | zero =>
    have hkn : k = nv.toNat := by omega
    subst hkn
    have hk64 : nv.toNat < 2 ^ 64 := nv.isLt
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkScaleEnv nv fv nv.toNat cur) = .ok (.b false) := by
      simpa using (scaleCond_eval nv fv nv.toNat cur hk64)
    -- `hcur` rewrites `cur` inside the goal scrutinee, so align
    -- `hcond` with it first (else the rule cannot fire).
    rw [hcur] at hcond
    simp [scaleWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler,
      evalStmtWith, hcond, hcur]
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk64 : k < 2 ^ 64 := by omega
      have hcond := scaleCond_eval nv fv k cur hk64
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkScaleEnv nv fv k cur) = .ok (.b true) := by
        simpa [hkn] using hcond
      have hko : k < cur.length := by rw [hcur, scaleList_length]; omega
      have hbody := scaleBody_eval F nv fv k cur hko hk64
      have hstep : evalStmtFuel (F + 1) scaleWhile (mkScaleEnv nv fv k cur)
          = evalStmtFuel F scaleWhile
            (mkScaleEnv nv fv (k + 1) (cur.set k (cur[k] * fv))) := by
        cir_unfold_leaf (scaleWhile, hcondT, hbody)
      rw [hstep]
      exact ih (k + 1) (cur.set k (cur[k] * fv)) (by omega)
        (scaleCur_step o fv k cur hcur hko) (by omega)
    · have hkn' : k = nv.toNat := by omega
      have hk64 : k < 2 ^ 64 := by omega
      have hcond := scaleCond_eval nv fv k cur hk64
      have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkScaleEnv nv fv k cur) = .ok (.b false) := by
        simpa [hkn'] using hcond
      rw [hkn'] at hcondF hcur ⊢
      rw [hcur] at hcondF
      cir_unfold_leaf (scaleWhile, hcondF, hcur)

/-- Loop failure: past the buffer end the read/write errors. -/
theorem scaleWhile_oob (o : List (BitVec 32)) (fv : BitVec 32)
    (nv : BitVec 64) (F k : Nat) (cur : List (BitVec 32))
    (hk : k ≤ nv.toNat)
    (hfail : ¬ nv.toNat ≤ o.length)
    (hcur : cur = scaleList o fv k)
    (hvalid : ∀ j : Nat, j < k → j < o.length)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F scaleWhile (mkScaleEnv nv fv k cur) = .error .OOB := by
  induction F generalizing k cur with
  | zero =>
    have hkn : k = nv.toNat := by omega
    have hlt : o.length < nv.toNat := Nat.lt_of_not_ge hfail
    exact absurd (hvalid o.length (by omega)) (Nat.lt_irrefl _)
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk64 : k < 2 ^ 64 := by omega
      have hcond := scaleCond_eval nv fv k cur hk64
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkScaleEnv nv fv k cur) = .ok (.b true) := by
        simpa [hkn] using hcond
      by_cases hko : k < cur.length
      · have hbody := scaleBody_eval F nv fv k cur hko hk64
        have hstep : evalStmtFuel (F + 1) scaleWhile (mkScaleEnv nv fv k cur)
            = evalStmtFuel F scaleWhile
              (mkScaleEnv nv fv (k + 1) (cur.set k (cur[k] * fv))) := by
          cir_unfold_leaf (scaleWhile, hcondT, hbody)
        rw [hstep]
        -- The step keeps every index `< k + 1` valid (`k` itself
        -- lands in `o` via the just-written prefix).
        have hvalid' : ∀ j : Nat, j < k + 1 → j < o.length := by
          intro j hj
          by_cases hjk : j < k
          · exact hvalid j hjk
          · have hjk' : j = k := by omega
            have hko' : k < o.length := by
              rw [hcur, scaleList_length] at hko
              exact hko
            rw [hjk']
            exact hko'
        exact ih (k + 1) (cur.set k (cur[k] * fv)) (by omega)
          (scaleCur_step o fv k cur hcur hko) hvalid' (by omega)
      · have hbody := scaleBody_oob F nv fv k cur hko hk64
        cir_unfold_leaf (scaleWhile, hcondT, hbody)
    · have hkn' : k = nv.toNat := by omega
      have hlt : o.length < nv.toNat := Nat.lt_of_not_ge hfail
      exact absurd (hvalid o.length (by omega)) (Nat.lt_irrefl _)

/-! ### Whole-function correctness -/

/-- `emit_correct` for `scale`, at any fuel covering `n`. -/
theorem evalFuncFuel_scale (F : Nat) (o : List (BitVec 32))
    (fv : BitVec 32) (nv : BitVec 64)
    (hle : nv.toNat ≤ o.length)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F scaleFunc [.arr32 o, .u64 nv, .u32 fv] =
      scaleFwd o fv nv := by
  have henv : [("i", .u64 (BitVec.ofNat 64 0)), ("a", .arr32 o),
        ("n", .u64 nv), ("f", .u32 fv)]
      = mkScaleEnv nv fv 0 o := rfl
  have hret : envLookup
        (mkScaleEnv nv fv nv.toNat (scaleList o fv nv.toNat)) "a" =
        some (.arr32 (scaleList o fv nv.toNat)) :=
    mkScaleEnv_a nv fv nv.toNat (scaleList o fv nv.toNat)
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          scaleWhile (mkScaleEnv nv fv 0 o)
        = .ok (mkScaleEnv nv fv nv.toNat (scaleList o fv nv.toNat),
            .fellThrough) :=
      scaleWhile_correct o fv nv 0 0 o (Nat.zero_le _) hle rfl (by omega)
    simp [evalFuncFuel, scaleFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, scaleFwd, henv, hloopH0,
      hret, hle]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          scaleWhile (mkScaleEnv nv fv 0 o)
        = .ok (mkScaleEnv nv fv nv.toNat (scaleList o fv nv.toNat),
            .fellThrough) :=
      scaleWhile_correct o fv nv (F + 1) 0 o (Nat.zero_le _) hle rfl
        (by omega)
    simp [evalFuncFuel, scaleFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, scaleFwd, henv, hloopS, hret, hle]

/-- `emit_correct` for `scale` at the default fuel. -/
theorem emit_correct_scale (o : List (BitVec 32)) (fv : BitVec 32)
    (nv : BitVec 64)
    (hle : nv.toNat ≤ o.length)
    (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc scaleFunc [.arr32 o, .u64 nv, .u32 fv] =
      scaleFwd o fv nv :=
  evalFuncFuel_scale EVAL_FUEL o fv nv hle hfuel

/-- OOB corollary: over-long lengths fail loudly. -/
theorem evalFuncFuel_scale_oob (F : Nat) (o : List (BitVec 32))
    (fv : BitVec 32) (nv : BitVec 64)
    (hfail : ¬ nv.toNat ≤ o.length)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F scaleFunc [.arr32 o, .u64 nv, .u32 fv] =
      .error .OOB := by
  have henv : [("i", .u64 (BitVec.ofNat 64 0)), ("a", .arr32 o),
        ("n", .u64 nv), ("f", .u32 fv)]
      = mkScaleEnv nv fv 0 o := rfl
  have hvalid0 : ∀ j : Nat, j < 0 → j < o.length := by
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          scaleWhile (mkScaleEnv nv fv 0 o) = .error .OOB :=
      scaleWhile_oob o fv nv 0 0 o (Nat.zero_le _) hfail rfl hvalid0
        (by omega)
    simp [evalFuncFuel, scaleFunc, bindArgs, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloopH0]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          scaleWhile (mkScaleEnv nv fv 0 o) = .error .OOB :=
      scaleWhile_oob o fv nv (F + 1) 0 o (Nat.zero_le _) hfail rfl
        hvalid0 (by omega)
    simp [evalFuncFuel, scaleFunc, bindArgs, evalStmtFuel, evalStmtWith,
      evalExpr, litVal, envExtend, henv, hloopS]

/-
Circe.Emit.CursorFill — Step 4.4: mutating pointer-cursor
loop fill over a bare `i32*` + length + fill word
(`for (q = p; q < p + n; ++q) *q = v;`). The carried
cursor slot functionalizes to the checked index-write
fold over the reified array (the `scale` writer-loop
precedent): in-bounds prefixes are overwritten with the
fill word; running past the end fails `OOB` loudly at
the offending write. The canonical is word-level
(`u32` tags, the `arrSet` value discipline) — source
`i32` words are bit-identical `BitVec 32`s. No new
pointer value is forced (Step 4.0a spike revisited in
`docs/PHASE4-INVENTORY.md`).
-/
import Circe.Emit.Fragment
import Circe.LeafTactics

/-- Mangled name in `tests/cpp/cursor_fill.cpp`. -/
def cursorFillName : String := "_Z11cursor_fillPimi"

/-- Loop body: `p[i] = v; i = i + 1`. -/
def cursorFillBody : CStmt :=
  .seq (.arrSet "p" (.var "i") (.var "v"))
       (.assign "i" (.uadd (.var "i")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < n) { ... }` over the cursor offset. -/
def cursorFillWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) cursorFillBody

/-- Canonical CoreIR for `_Z11cursor_fillPimi`: void
    source returns the array implicitly through the
    `mutBorrow` param (the `scale` precedent). -/
def cursorFillFunc : Func :=
  ⟨cursorFillName,
   [{ name := "p", ty := .array (.u 32) 4096, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "v", ty := .u 32, role := .owned }],
   .array (.u 32) 4096,
   .seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq cursorFillWhile (.return_ (.var "p")))⟩

/-- Prefix fill: first `n` words of `o` overwritten by `v`. -/
def fillList (o : List (BitVec 32)) (v : BitVec 32) : Nat → List (BitVec 32)
  | 0 => o
  | n + 1 => (fillList o v n).set n v

/-- Unfolding the last step (definitional). -/
theorem fillList_succ (o : List (BitVec 32)) (v : BitVec 32) (n : Nat) :
    fillList o v (n + 1) = (fillList o v n).set n v := rfl

/-- The prefix keeps its length. -/
theorem fillList_length (o : List (BitVec 32)) (v : BitVec 32) :
    ∀ n, (fillList o v n).length = o.length := by
  intro n
  induction n generalizing o with
  | zero => rfl
  | succ k ih => simp [fillList, ih, List.length_set]

/-- Value-level forward for `cursor_fill`: the filled
    prefix, `OOB` when `n` exceeds the buffer (C would
    write out of bounds — UB made loud at the write). -/
def cursorFillFwd (o : List (BitVec 32)) (nv : BitVec 64)
    (v : BitVec 32) : Result Value :=
  if nv.toNat ≤ o.length then
    .ok (.arr32 (fillList o v nv.toNat))
  else .error .OOB

/-! ### Loop-env lemmas -/

/-- Loop env: offset `k`, current list `cur` (`n`/`v` fixed). -/
def mkFillEnv (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) : Env :=
  [("i", .u64 (BitVec.ofNat 64 k)), ("p", .arr32 cur),
   ("n", .u64 nv), ("v", .u32 v)]

theorem mkFillEnv_i (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkFillEnv nv v k cur) "i" =
      some (.u64 (BitVec.ofNat 64 k)) := by
  simp [mkFillEnv, envLookup]

theorem mkFillEnv_p (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkFillEnv nv v k cur) "p" = some (.arr32 cur) := by
  simp [mkFillEnv, envLookup, show ("p" : String) ≠ "i" by decide]

theorem mkFillEnv_n (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkFillEnv nv v k cur) "n" = some (.u64 nv) := by
  simp [mkFillEnv, envLookup, show ("n" : String) ≠ "i" by decide,
    show ("n" : String) ≠ "p" by decide]

theorem mkFillEnv_v (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) :
    envLookup (mkFillEnv nv v k cur) "v" = some (.u32 v) := by
  simp [mkFillEnv, envLookup, show ("v" : String) ≠ "i" by decide,
    show ("v" : String) ≠ "p" by decide,
    show ("v" : String) ≠ "n" by decide]

/-- Updating `p` in a loop env stays a loop env. -/
theorem fillEnv_update_p (nv : BitVec 64) (v : BitVec 32)
    (k : Nat) (cur nv' : List (BitVec 32)) :
    envUpdate (mkFillEnv nv v k cur) "p" (.arr32 nv') =
      some (mkFillEnv nv v k nv') := by
  simp [mkFillEnv, envUpdate, show ("p" : String) ≠ "i" by decide]

/-- Updating `i` in a loop env stays a loop env. -/
theorem fillEnv_update_i (nv : BitVec 64) (v : BitVec 32)
    (k k' : Nat) (cur : List (BitVec 32)) :
    envUpdate (mkFillEnv nv v k cur) "i"
        (.u64 (BitVec.ofNat 64 k')) =
      some (mkFillEnv nv v k' cur) := by
  simp [mkFillEnv, envUpdate]

/-- The loop condition reads the offset against the bound. -/
theorem fillCond_eval (nv : BitVec 64) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32)) (h : k < 2 ^ 64) :
    evalExpr (.ult (.var "i") (.var "n")) (mkFillEnv nv v k cur) =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkFillEnv_i nv v k cur
  have hn := mkFillEnv_n nv v k cur
  simp [evalExpr, hi, hn, ofNat64_ult k nv h]

/-- The prefix-update commutes with the spec tail. -/
theorem fillCur_step (o : List (BitVec 32)) (v : BitVec 32) (k : Nat)
    (cur : List (BitVec 32))
    (hcur : cur = fillList o v k) :
    cur.set k v = fillList o v (k + 1) := by
  subst hcur
  rw [fillList_succ]

/-- One body step writes the fill word at `k` and advances
    the index (any fuel: loop-free). -/
theorem cursorFillBody_eval (F : Nat) (nv : BitVec 64) (v : BitVec 32)
    (k : Nat) (cur : List (BitVec 32))
    (hko : k < cur.length) (hk64 : k < 2 ^ 64) :
    evalStmtFuel F cursorFillBody (mkFillEnv nv v k cur) =
      .ok (mkFillEnv nv v (k + 1) (cur.set k v), .fellThrough) := by
  have hkk : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hgeto : cur[k]? = some cur[k] := List.getElem?_eq_getElem hko
  have hi : evalExpr (.var "i") (mkFillEnv nv v k cur) =
      .ok (.u64 (BitVec.ofNat 64 k)) := by
    simp [evalExpr, mkFillEnv_i nv v k cur]
  have hv : evalExpr (.var "v") (mkFillEnv nv v k cur) =
      .ok (.u32 v) := by
    simp [evalExpr, mkFillEnv_v nv v k cur]
  have hp := mkFillEnv_p nv v k cur
  have up1 := fillEnv_update_p nv v k cur (cur.set k v)
  have hi2 : evalExpr (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
        (mkFillEnv nv v k (cur.set k v)) =
        .ok (.u64 (BitVec.ofNat 64 (k + 1))) := by
    have h1 := mkFillEnv_i nv v k (cur.set k v)
    simp only [evalExpr, litVal, h1, ofNat64_add_one]
  have up2 := fillEnv_update_i nv v k (k + 1) (cur.set k v)
  cases F <;>
    simp only [cursorFillBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hi, hv, hp, hkk, hgeto, up1, hi2, up2]

/-- The out-of-range step: the write at `k` fails loudly. -/
theorem cursorFillBody_oob (F : Nat) (nv : BitVec 64) (v : BitVec 32)
    (k : Nat) (cur : List (BitVec 32))
    (hko : ¬ k < cur.length) (hk64 : k < 2 ^ 64) :
    evalStmtFuel F cursorFillBody (mkFillEnv nv v k cur) = .error .OOB := by
  have hkk : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hi : evalExpr (.var "i") (mkFillEnv nv v k cur) =
      .ok (.u64 (BitVec.ofNat 64 k)) := by
    simp [evalExpr, mkFillEnv_i nv v k cur]
  have hv : evalExpr (.var "v") (mkFillEnv nv v k cur) =
      .ok (.u32 v) := by
    simp [evalExpr, mkFillEnv_v nv v k cur]
  have hp := mkFillEnv_p nv v k cur
  have hgeto : cur[k]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hko)
  cases F <;>
    simp only [cursorFillBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hi, hv, hp, hkk, hgeto]

/-! ### Loop correctness (fuel induction) -/

/-- Loop correctness, in-range: the loop fills the suffix. -/
theorem cursorFillWhile_correct (o : List (BitVec 32)) (v : BitVec 32)
    (nv : BitVec 64) (F k : Nat) (cur : List (BitVec 32))
    (hk : k ≤ nv.toNat)
    (hlen : nv.toNat ≤ o.length)
    (hcur : cur = fillList o v k)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F cursorFillWhile (mkFillEnv nv v k cur) =
      .ok (mkFillEnv nv v nv.toNat (fillList o v nv.toNat),
        .fellThrough) := by
  induction F generalizing k cur with
  | zero =>
    have hkn : k = nv.toNat := by omega
    subst hkn
    have hk64 : nv.toNat < 2 ^ 64 := nv.isLt
    have hcond : evalExpr (.ult (.var "i") (.var "n"))
        (mkFillEnv nv v nv.toNat cur) = .ok (.b false) := by
      simpa using (fillCond_eval nv v nv.toNat cur hk64)
    rw [hcur] at hcond
    simp [cursorFillWhile, evalStmtFuel, evalStmtZero, evalStmtZeroHandler,
      evalStmtWith, hcond, hcur]
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk64 : k < 2 ^ 64 := by omega
      have hcond := fillCond_eval nv v k cur hk64
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkFillEnv nv v k cur) = .ok (.b true) := by
        simpa [hkn] using hcond
      have hko : k < cur.length := by
        rw [hcur, fillList_length]; omega
      have hbody := cursorFillBody_eval F nv v k cur hko hk64
      have hstep : evalStmtFuel (F + 1) cursorFillWhile
            (mkFillEnv nv v k cur)
          = evalStmtFuel F cursorFillWhile
            (mkFillEnv nv v (k + 1) (cur.set k v)) := by
        cir_unfold_leaf (cursorFillWhile, hcondT, hbody)
      rw [hstep]
      exact ih (k + 1) (cur.set k v) (by omega)
        (fillCur_step o v k cur hcur) (by omega)
    · have hkn' : k = nv.toNat := by omega
      have hk64 : k < 2 ^ 64 := by omega
      have hcond := fillCond_eval nv v k cur hk64
      have hcondF : evalExpr (.ult (.var "i") (.var "n"))
          (mkFillEnv nv v k cur) = .ok (.b false) := by
        simpa [hkn'] using hcond
      rw [hkn'] at hcondF hcur ⊢
      rw [hcur] at hcondF
      cir_unfold_leaf (cursorFillWhile, hcondF, hcur)

/-- Loop failure: past the buffer end the write errors. -/
theorem cursorFillWhile_oob (o : List (BitVec 32)) (v : BitVec 32)
    (nv : BitVec 64) (F k : Nat) (cur : List (BitVec 32))
    (hk : k ≤ nv.toNat)
    (hfail : ¬ nv.toNat ≤ o.length)
    (hcur : cur = fillList o v k)
    (hvalid : ∀ j : Nat, j < k → j < o.length)
    (hF : nv.toNat - k ≤ F) :
    evalStmtFuel F cursorFillWhile (mkFillEnv nv v k cur) =
      .error .OOB := by
  induction F generalizing k cur with
  | zero =>
    have hkn : k = nv.toNat := by omega
    have hlt : o.length < nv.toNat := Nat.lt_of_not_ge hfail
    exact absurd (hvalid o.length (by omega)) (Nat.lt_irrefl _)
  | succ F ih =>
    by_cases hkn : k < nv.toNat
    · have hk64 : k < 2 ^ 64 := by omega
      have hcond := fillCond_eval nv v k cur hk64
      have hcondT : evalExpr (.ult (.var "i") (.var "n"))
          (mkFillEnv nv v k cur) = .ok (.b true) := by
        simpa [hkn] using hcond
      by_cases hko : k < cur.length
      · have hbody := cursorFillBody_eval F nv v k cur hko hk64
        have hstep : evalStmtFuel (F + 1) cursorFillWhile
              (mkFillEnv nv v k cur)
            = evalStmtFuel F cursorFillWhile
              (mkFillEnv nv v (k + 1) (cur.set k v)) := by
          cir_unfold_leaf (cursorFillWhile, hcondT, hbody)
        rw [hstep]
        have hvalid' : ∀ j : Nat, j < k + 1 → j < o.length := by
          intro j hj
          by_cases hjk : j < k
          · exact hvalid j hjk
          · have hjk' : j = k := by omega
            have hko' : k < o.length := by
              rw [hcur, fillList_length] at hko
              exact hko
            rw [hjk']
            exact hko'
        exact ih (k + 1) (cur.set k v) (by omega)
          (fillCur_step o v k cur hcur) hvalid' (by omega)
      · have hbody := cursorFillBody_oob F nv v k cur hko hk64
        cir_unfold_leaf (cursorFillWhile, hcondT, hbody)
    · have hkn' : k = nv.toNat := by omega
      have hlt : o.length < nv.toNat := Nat.lt_of_not_ge hfail
      exact absurd (hvalid o.length (by omega)) (Nat.lt_irrefl _)

/-! ### Whole-function correctness -/

/-- `emit_correct` for `cursor_fill`, in-range at any fuel. -/
theorem evalFuncFuel_cursorFill (F : Nat) (o : List (BitVec 32))
    (v : BitVec 32) (nv : BitVec 64)
    (hle : nv.toNat ≤ o.length)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F cursorFillFunc [.arr32 o, .u64 nv, .u32 v] =
      cursorFillFwd o nv v := by
  have henv : [("i", .u64 (BitVec.ofNat 64 0)), ("p", .arr32 o),
        ("n", .u64 nv), ("v", .u32 v)]
      = mkFillEnv nv v 0 o := rfl
  have hret : envLookup
        (mkFillEnv nv v nv.toNat (fillList o v nv.toNat)) "p" =
        some (.arr32 (fillList o v nv.toNat)) :=
    mkFillEnv_p nv v nv.toNat (fillList o v nv.toNat)
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          cursorFillWhile (mkFillEnv nv v 0 o)
        = .ok (mkFillEnv nv v nv.toNat (fillList o v nv.toNat),
            .fellThrough) :=
      cursorFillWhile_correct o v nv 0 0 o (Nat.zero_le _) hle rfl (by omega)
    simp [evalFuncFuel, cursorFillFunc, bindArgs, evalStmtFuel,
      evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
      cursorFillFwd, henv, hloopH0, hret, hle]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          cursorFillWhile (mkFillEnv nv v 0 o)
        = .ok (mkFillEnv nv v nv.toNat (fillList o v nv.toNat),
            .fellThrough) :=
      cursorFillWhile_correct o v nv (F + 1) 0 o (Nat.zero_le _) hle rfl
        (by omega)
    simp [evalFuncFuel, cursorFillFunc, bindArgs, evalStmtFuel,
      evalStmtWith, evalExpr, litVal, envExtend, cursorFillFwd, henv,
      hloopS, hret, hle]

/-- `emit_correct` for `cursor_fill` at the default fuel. -/
theorem emit_correct_cursorFill (o : List (BitVec 32)) (v : BitVec 32)
    (nv : BitVec 64)
    (hle : nv.toNat ≤ o.length)
    (hfuel : nv.toNat ≤ EVAL_FUEL) :
    evalFunc cursorFillFunc [.arr32 o, .u64 nv, .u32 v] =
      cursorFillFwd o nv v :=
  evalFuncFuel_cursorFill EVAL_FUEL o v nv hle hfuel

/-- OOB corollary: over-long lengths fail loudly. -/
theorem evalFuncFuel_cursorFill_oob (F : Nat) (o : List (BitVec 32))
    (v : BitVec 32) (nv : BitVec 64)
    (hfail : ¬ nv.toNat ≤ o.length)
    (hF : nv.toNat ≤ F) :
    evalFuncFuel F cursorFillFunc [.arr32 o, .u64 nv, .u32 v] =
      .error .OOB := by
  have henv : [("i", .u64 (BitVec.ofNat 64 0)), ("p", .arr32 o),
        ("n", .u64 nv), ("v", .u32 v)]
      = mkFillEnv nv v 0 o := rfl
  have hvalid0 : ∀ j : Nat, j < 0 → j < o.length := by
    intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  cases F with
  | zero =>
    have hloopH0 : evalStmtWith evalStmtZeroHandler
          cursorFillWhile (mkFillEnv nv v 0 o)
        = .error .OOB :=
      cursorFillWhile_oob o v nv 0 0 o (Nat.zero_le _) hfail rfl
        hvalid0 (by omega)
    simp [evalFuncFuel, cursorFillFunc, bindArgs, evalStmtFuel,
      evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend, henv,
      hloopH0]
  | succ F =>
    have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
          cursorFillWhile (mkFillEnv nv v 0 o)
        = .error .OOB :=
      cursorFillWhile_oob o v nv (F + 1) 0 o (Nat.zero_le _) hfail rfl
        hvalid0 (by omega)
    simp [evalFuncFuel, cursorFillFunc, bindArgs, evalStmtFuel,
      evalStmtWith, evalExpr, litVal, envExtend, henv, hloopS]

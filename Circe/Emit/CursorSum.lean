/-
Circe.Emit.CursorSum — Step 4.3a: pointer-cursor loop
sum over a bare `const i32*` + length. The generic
machine cannot functionalize the carried cursor slot
(`lowerBodyNames` fails), so the entry fuses to the
index loop over the reified array (the `stdVecWhile`
proof shape, bounded by the length parameter):
in-bounds prefixes fold with checked adds; running
past the end fails `OOB` loudly at the offending read.
-/
import Circe.Emit.Fragment
import Circe.Emit.VecRead
import Circe.LeafTactics

/-- Mangled name in `tests/cpp/cursor_sum.cpp`. -/
def cursorSumName : String := "_Z10cursor_sumPKim"

/-- Loop body: `t = t+p[i]; i = i+1`. -/
def cursorBody : CStmt :=
  .seq (.assign "t" (.add (.var "t") (.idxi "p" (.var "i"))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < n) { ... }` over the cursor offset. -/
def cursorWhile : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) cursorBody

/-- Canonical CoreIR for `_Z10cursor_sumPKim`. -/
def cursorSumFunc : Func :=
  ⟨cursorSumName,
   [{ name := "p", ty := .array (.i 32) 4096, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq cursorWhile
         (.return_ (.var "t"))))⟩

/-- Value-level forward for `cursor_sum`: the checked-add
    fold over the taken prefix; `OOB` when the length
    exceeds the array (the offending read fails loudly,
    never modeled). -/
def cursorSumFwd (l : List (BitVec 32)) (n : BitVec 64) :
    Result Value :=
  match stdVecFold (l.take n.toNat) (BitVec.ofNat 32 0) with
  | .error e => .error e
  | .ok acc =>
    if n.toNat ≤ l.length then .ok (.i32 acc) else .error .OOB

/-- Loop environments: offset `k`, accumulator, bound `m`. -/
def mkCursorEnv (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) : Env :=
  [("i", .u64 (BitVec.ofNat 64 k)), ("t", .i32 acc),
   ("p", .arr32 l), ("n", .u64 (BitVec.ofNat 64 m))]

theorem mkCursorEnv_i (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCursorEnv l m k acc) "i" =
      some (.u64 (BitVec.ofNat 64 k)) := by
  simp [mkCursorEnv, envLookup]

theorem mkCursorEnv_t (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCursorEnv l m k acc) "t" = some (.i32 acc) := by
  simp [mkCursorEnv, envLookup, show ("t" : String) ≠ "i" by decide]

theorem mkCursorEnv_n (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCursorEnv l m k acc) "n" =
      some (.u64 (BitVec.ofNat 64 m)) := by
  simp [mkCursorEnv, envLookup, show ("n" : String) ≠ "i" by decide,
    show ("n" : String) ≠ "t" by decide,
    show ("n" : String) ≠ "p" by decide]

theorem mkCursorEnv_p (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) :
    envLookup (mkCursorEnv l m k acc) "p" = some (.arr32 l) := by
  simp [mkCursorEnv, envLookup, show ("p" : String) ≠ "i" by decide,
    show ("p" : String) ≠ "t" by decide]

/-- Updating `t` stays in the env family. -/
theorem cursorEnv_update_t (l : List (BitVec 32)) (m k : Nat)
    (acc v : BitVec 32) :
    envUpdate (mkCursorEnv l m k acc) "t" (.i32 v) =
      some (mkCursorEnv l m k v) := by
  simp [mkCursorEnv, envUpdate, show ("t" : String) ≠ "i" by decide]

/-- Updating `i` stays in the env family. -/
theorem cursorEnv_update_i (l : List (BitVec 32)) (m k k' : Nat)
    (acc : BitVec 32) :
    envUpdate (mkCursorEnv l m k acc) "i" (.u64 (BitVec.ofNat 64 k')) =
      some (mkCursorEnv l m k' acc) := by
  simp [mkCursorEnv, envUpdate]

/-- The loop condition reads the offset against the bound. -/
theorem cursorCond_eval (l : List (BitVec 32)) (m k : Nat)
    (acc : BitVec 32) (hm64 : m < 2 ^ 64) (hk64 : k < 2 ^ 64) :
    evalExpr (.ult (.var "i") (.var "n")) (mkCursorEnv l m k acc) =
      .ok (.b (decide (k < m))) := by
  have hi := mkCursorEnv_i l m k acc
  have hn := mkCursorEnv_n l m k acc
  have hm : (BitVec.ofNat 64 m).toNat = m := ofNat64_toNat _ hm64
  have hk : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat _ hk64
  simp [evalExpr, hi, hn, BitVec.ult_eq_decide, hm, hk]

/-- Body with a successful add: accumulate and step. -/
theorem cursorBody_step_ok (F : Nat) (l : List (BitVec 32))
    (m k : Nat) (acc x a : BitVec 32)
    (hk64 : k < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .ok a) :
    evalStmtFuel F cursorBody (mkCursorEnv l m k acc) =
      .ok (mkCursorEnv l m (k + 1) a, .fellThrough) := by
  have hi := mkCursorEnv_i l m k acc
  have ht := mkCursorEnv_t l m k acc
  have hp := mkCursorEnv_p l m k acc
  have htn : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hadd : evalExpr (.add (.var "t") (.idxi "p" (.var "i")))
        (mkCursorEnv l m k acc) = .ok (.i32 a) := by
    cir_step evalExpr [ht, hi, hp, htn, hget, hc]
  have hincr : evalExpr (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))
        (mkCursorEnv l m k a) =
        .ok (.u64 (BitVec.ofNat 64 (k + 1))) := by
    have h1 := mkCursorEnv_i l m k a
    simp only [evalExpr, litVal, h1, ofNat64_add_one]
  have up1 := cursorEnv_update_t l m k acc a
  have up2 := cursorEnv_update_i l m k (k + 1) a
  cases F <;>
    simp [cursorBody, evalStmtFuel, evalStmtZero, evalStmtWith,
      hadd, hincr, up1, up2]

/-- Body with an overflowing add: loud, never modeled. -/
theorem cursorBody_step_err (F : Nat) (l : List (BitVec 32))
    (m k : Nat) (acc x : BitVec 32) (e : Panic)
    (hk64 : k < 2 ^ 64)
    (hget : l[k]? = some x)
    (hc : checkedAddI32 acc x = .error e) :
    evalStmtFuel F cursorBody (mkCursorEnv l m k acc) = .error e := by
  have hi := mkCursorEnv_i l m k acc
  have ht := mkCursorEnv_t l m k acc
  have hp := mkCursorEnv_p l m k acc
  have htn : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hadd : evalExpr (.add (.var "t") (.idxi "p" (.var "i")))
        (mkCursorEnv l m k acc) = .error e := by
    cir_step evalExpr [ht, hi, hp, htn, hget, hc]
  cases F <;>
    simp [cursorBody, evalStmtFuel, evalStmtZero, evalStmtWith, hadd]

/-- Body read past the end: `OOB` loud. -/
theorem cursorBody_step_oob (F : Nat) (l : List (BitVec 32))
    (m k : Nat) (acc : BitVec 32)
    (hk64 : k < 2 ^ 64)
    (hget : l[k]? = none) :
    evalStmtFuel F cursorBody (mkCursorEnv l m k acc) = .error .OOB := by
  have hi := mkCursorEnv_i l m k acc
  have ht := mkCursorEnv_t l m k acc
  have hp := mkCursorEnv_p l m k acc
  have htn : (BitVec.ofNat 64 k).toNat = k := ofNat64_toNat k hk64
  have hadd : evalExpr (.add (.var "t") (.idxi "p" (.var "i")))
        (mkCursorEnv l m k acc) = .error .OOB := by
    cir_step evalExpr [ht, hi, hp, htn, hget]
  cases F <;>
    simp [cursorBody, evalStmtFuel, evalStmtZero, evalStmtWith, hadd]


/-- Bounded loop correctness (`m ≤ l.length`): folds the
    taken prefix, exits at `i = m`. -/
theorem cursorWhile_correct_le (l : List (BitVec 32)) (m : Nat)
    (F k : Nat) (acc : BitVec 32)
    (hm : m ≤ l.length) (hk : k ≤ m) (hl64 : l.length < 2 ^ 64)
    (hF : m - k + 1 ≤ F) :
    evalStmtFuel F cursorWhile (mkCursorEnv l m k acc) =
      match stdVecFold ((l.take m).drop k) acc with
      | .error e => .error e
      | .ok acc' => .ok (mkCursorEnv l m m acc', .fellThrough) := by
  have hm64 : m < 2 ^ 64 := by omega
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt : k < m
    · have hk64 : k < 2 ^ 64 := by omega
      have hget : l[k]? = some l[k] :=
        List.getElem?_eq_getElem (by omega)
      have hgetT : (l.take m)[k]? = some l[k] := by
        rw [List.getElem?_take, if_pos hlt]
        exact hget
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
            (mkCursorEnv l m k acc) = .ok (.b true) := by
        simpa [hlt] using (cursorCond_eval l m k acc hm64 hk64)
      have hunfold := stdVecFold_step (l.take m) k acc l[k] hgetT
      cases hc : checkedAddI32 acc l[k] with
      | error e =>
        have hbody := cursorBody_step_err F l m k acc l[k] e hk64 hget hc
        have hstep : evalStmtFuel (F + 1) cursorWhile (mkCursorEnv l m k acc)
            = .error e := by
          cir_unfold_leaf (cursorWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
      | ok a =>
        have hbody := cursorBody_step_ok F l m k acc l[k] a hk64 hget hc
        have hstep : evalStmtFuel (F + 1) cursorWhile (mkCursorEnv l m k acc)
            = evalStmtFuel F cursorWhile (mkCursorEnv l m (k + 1) a) := by
          cir_unfold_leaf (cursorWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
        exact ih (k + 1) a (by omega) (by omega)
    · have hkk : k = m := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
            (mkCursorEnv l k k acc) = .ok (.b false) := by
        have hfalse : (decide (k < k)) = false := by simp
        have h := cursorCond_eval l k k acc hm64 hm64
        rwa [hfalse] at h
      have hnil : stdVecFold ((l.take k).drop k) acc = .ok acc := by
        have hd : (l.take k).drop k = [] := by simp
        rw [hd]
        rfl
      have hstep : evalStmtFuel (F + 1) cursorWhile
            (mkCursorEnv l k k acc) =
          .ok (mkCursorEnv l k k acc, .fellThrough) := by
        cir_unfold_leaf (cursorWhile, hcond, hnil)
      rw [hstep, hnil]

/-- Overflowing loop correctness (`l.length < m`): folds
    to the end, then the offending read fails `OOB`. -/
theorem cursorWhile_correct_oob (l : List (BitVec 32)) (m : Nat)
    (F k : Nat) (acc : BitVec 32)
    (hm : l.length < m) (hk : k ≤ l.length) (hl64 : l.length < 2 ^ 64)
    (hm64 : m < 2 ^ 64)
    (hF : l.length - k + 1 ≤ F) :
    evalStmtFuel F cursorWhile (mkCursorEnv l m k acc) =
      match stdVecFold (l.drop k) acc with
      | .error e => .error e
      | .ok _ => .error .OOB := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt : k < l.length
    · have hk64 : k < 2 ^ 64 := by omega
      have hget : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
            (mkCursorEnv l m k acc) = .ok (.b true) := by
        have hkm : k < m := by omega
        simpa [hkm] using (cursorCond_eval l m k acc hm64 hk64)
      have hunfold := stdVecFold_step l k acc l[k] hget
      cases hc : checkedAddI32 acc l[k] with
      | error e =>
        have hbody := cursorBody_step_err F l m k acc l[k] e hk64 hget hc
        have hstep : evalStmtFuel (F + 1) cursorWhile (mkCursorEnv l m k acc)
            = .error e := by
          cir_unfold_leaf (cursorWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
      | ok a =>
        have hbody := cursorBody_step_ok F l m k acc l[k] a hk64 hget hc
        have hstep : evalStmtFuel (F + 1) cursorWhile (mkCursorEnv l m k acc)
            = evalStmtFuel F cursorWhile (mkCursorEnv l m (k + 1) a) := by
          cir_unfold_leaf (cursorWhile, hcond, hbody)
        rw [hstep, hunfold, hc]
        exact ih (k + 1) a (by omega) (by omega)
    · have hkk : k = l.length := by omega
      subst hkk
      have hcond : evalExpr (.ult (.var "i") (.var "n"))
            (mkCursorEnv l m l.length acc) = .ok (.b true) := by
        have hk64 : l.length < 2 ^ 64 := hl64
        simpa [hm] using (cursorCond_eval l m l.length acc hm64 hk64)
      have hget : l[l.length]? = none :=
        List.getElem?_eq_none (Nat.le_refl _)
      have hbody := cursorBody_step_oob F l m l.length acc hl64 hget
      have hstep : evalStmtFuel (F + 1) cursorWhile
            (mkCursorEnv l m l.length acc) = .error .OOB := by
        cir_unfold_leaf (cursorWhile, hcond, hbody)
      have hnil : stdVecFold (l.drop l.length) acc = .ok acc := by
        rw [List.drop_length]
        rfl
      rw [hstep, hnil]

/-- `emit_correct` for `cursor_sum`, fuel-generalized (the
    `vec_read_sum` shape; `hF` is the dynamic-length side
    condition). The bound hypothesis is the real-vector
    `2^64` side condition on the array length. -/
theorem evalFuncFuel_cursorSum (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) (hl64 : l.length < 2 ^ 64)
    (hF : n.toNat + 1 ≤ F) :
    evalFuncFuel F cursorSumFunc [.arr32 l, .u64 n] =
      cursorSumFwd l n := by
  have hbind : bindArgs cursorSumFunc.args [.arr32 l, .u64 n] =
      some [("p", .arr32 l), ("n", .u64 n)] := rfl
  have hbody : cursorSumFunc.body =
      .seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq cursorWhile
            (.return_ (.var "t")))) := rfl
  have henv : [("i", .u64 (BitVec.ofNat 64 0)),
        ("t", .i32 (BitVec.ofNat 32 0)),
        ("p", .arr32 l), ("n", .u64 n)]
      = mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0) := by
    simp [mkCursorEnv, BitVec.ofNat_toNat]
  have hn64 : n.toNat < 2 ^ 64 := n.isLt
  by_cases hle : n.toNat ≤ l.length
  · have hfwd : cursorSumFwd l n =
        (match stdVecFold (l.take n.toNat) (BitVec.ofNat 32 0) with
         | .error e => .error e
         | .ok acc => if n.toNat ≤ l.length then .ok (.i32 acc)
                      else .error .OOB) := rfl
    cases hfold : stdVecFold (l.take n.toNat) (BitVec.ofNat 32 0) with
    | error e =>
      have hsum0 : cursorSumFwd l n = .error e := by
        rw [hfwd, hfold]
      cases F with
      | zero =>
        have hloop0 : evalStmtWith evalStmtZeroHandler
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error e := by
          have h := cursorWhile_correct_le l n.toNat 0 0
            (BitVec.ofNat 32 0) hle (Nat.zero_le _) hl64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloop0, hsum0]
      | succ F =>
        have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error e := by
          have h := cursorWhile_correct_le l n.toNat (F + 1) 0
            (BitVec.ofNat 32 0) hle (Nat.zero_le _) hl64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloopS, hsum0]
    | ok acc' =>
      have hsret : envLookup
          (mkCursorEnv l n.toNat n.toNat acc') "t" =
          some (.i32 acc') :=
        mkCursorEnv_t l n.toNat n.toNat acc'
      have hsum : cursorSumFwd l n = .ok (.i32 acc') := by
        rw [hfwd, hfold]
        simp [hle]
      cases F with
      | zero =>
        have hloop0 : evalStmtWith evalStmtZeroHandler
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .ok (mkCursorEnv l n.toNat n.toNat acc', .fellThrough) := by
          have h := cursorWhile_correct_le l n.toNat 0 0
            (BitVec.ofNat 32 0) hle (Nat.zero_le _) hl64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloop0, hsret, hsum]
      | succ F =>
        have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .ok (mkCursorEnv l n.toNat n.toNat acc', .fellThrough) := by
          have h := cursorWhile_correct_le l n.toNat (F + 1) 0
            (BitVec.ofNat 32 0) hle (Nat.zero_le _) hl64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloopS, hsret, hsum]
  · have hlt : l.length < n.toNat := by omega
    have htake : l.take n.toNat = l :=
      List.take_of_length_le (by omega)
    cases hfold : stdVecFold l (BitVec.ofNat 32 0) with
    | error e =>
      have hfwd : cursorSumFwd l n = .error e := by
        simp [cursorSumFwd, htake, hfold]
      cases F with
      | zero =>
        have hloop0 : evalStmtWith evalStmtZeroHandler
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error e := by
          have h := cursorWhile_correct_oob l n.toNat 0 0
            (BitVec.ofNat 32 0) hlt (Nat.zero_le _) hl64 hn64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloop0, hfwd]
      | succ F =>
        have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error e := by
          have h := cursorWhile_correct_oob l n.toNat (F + 1) 0
            (BitVec.ofNat 32 0) hlt (Nat.zero_le _) hl64 hn64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloopS, hfwd]
    | ok _ =>
      have hfwd : cursorSumFwd l n = .error .OOB := by
        simp [cursorSumFwd, htake, hfold, hle]
      cases F with
      | zero =>
        have hloop0 : evalStmtWith evalStmtZeroHandler
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error .OOB := by
          have h := cursorWhile_correct_oob l n.toNat 0 0
            (BitVec.ofNat 32 0) hlt (Nat.zero_le _) hl64 hn64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtZero, evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloop0, hfwd]
      | succ F =>
        have hloopS : evalStmtWith (evalStmtSuccHandler (evalStmtFuel F))
            cursorWhile (mkCursorEnv l n.toNat 0 (BitVec.ofNat 32 0)) =
            .error .OOB := by
          have h := cursorWhile_correct_oob l n.toNat (F + 1) 0
            (BitVec.ofNat 32 0) hlt (Nat.zero_le _) hl64 hn64 (by omega)
          rw [List.drop_zero] at h
          rwa [hfold] at h
        simp [evalFuncFuel, cursorSumFunc, bindArgs, evalStmtFuel,
          evalStmtWith, evalExpr, litVal, envExtend,
          henv, hloopS, hfwd]

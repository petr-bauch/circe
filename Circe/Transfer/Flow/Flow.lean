/-
Circe.Transfer.Flow — M3c loop-free/flow/caller transfers plus N4a/N4c program transfers.
Over `Circe.Transfer.VecHeap`.
-/
/- Part: flow/find transfers (split from `Circe.Transfer.Flow`, line budget;
`Circe.Transfer.Flow` re-exports this part). -/
import Circe.Transfer.VecHeap
import Circe.Transfer.Flow.Core

/-! ## M3c flow transfers: `nested_sum`, `skip_sum` (scalar loops) -/

/-- Inner condition on memory reads `j` against `m` (pure, memory
    untouched — mirrors `nestedCondInner_eval`). -/
theorem memNestedCondInner_eval (nv mv : BitVec 32) (k t : Nat)
    (acc : BitVec 32) (m : Mem) (π : Layout) (h : t < 2 ^ 32) :
    memEvalExpr (.ult (.var "j") (.var "m")) (mkNestedEnv nv mv k acc t)
      m π =
      .ok (.b (decide (t < mv.toNat))) := by
  have hj := mkNestedEnv_j nv mv k acc t
  have hm := mkNestedEnv_m nv mv k acc t
  simp only [memEvalExpr, hj, hm, ofNat32_ult t mv h]

/-- Outer condition on memory reads `i` against `n` (pure — mirrors
    `nestedCondOuter_eval`). -/
theorem memNestedCondOuter_eval (nv mv : BitVec 32) (k t : Nat)
    (acc : BitVec 32) (m : Mem) (π : Layout) (h : k < 2 ^ 32) :
    memEvalExpr (.ult (.var "i") (.var "n")) (mkNestedEnv nv mv k acc t)
      m π =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkNestedEnv_i nv mv k acc t
  have hn := mkNestedEnv_n nv mv k acc t
  simp only [memEvalExpr, hi, hn, ofNat32_ult k nv h]

/-- One memory inner step advances `j` and accumulates `ofNat (k*t)`
    (any fuel: loop-free), with `Mem`/`Layout` untouched — mirrors
    `nestedBodyInner_eval`. -/
theorem memNestedBodyInner_eval (F : Nat) (nv mv : BitVec 32)
    (k t : Nat) (acc : BitVec 32) (m : Mem) (π : Layout) :
    memEvalStmtFuel F nestedBodyInner (mkNestedEnv nv mv k acc t) m π =
      .ok ((mkNestedEnv nv mv k
        (acc + BitVec.ofNat 32 (k * t)) (t + 1), m, π), .fellThrough) := by
  have hs : memEvalExpr (.uadd (.var "s") (.umul (.var "i") (.var "j")))
        (mkNestedEnv nv mv k acc t) m π =
        .ok (.u32 (acc + BitVec.ofNat 32 (k * t))) := by
    have h1 := mkNestedEnv_s nv mv k acc t
    have hii := mkNestedEnv_i nv mv k acc t
    have hj := mkNestedEnv_j nv mv k acc t
    simp only [memEvalExpr, h1, hii, hj, ofNat32_mul]
  have hj2 : memEvalExpr (.uadd (.var "j") (.lit (.u32 (BitVec.ofNat 32 1))))
        (mkNestedEnv nv mv k (acc + BitVec.ofNat 32 (k * t)) t) m π =
        .ok (.u32 (BitVec.ofNat 32 (t + 1))) := by
    have hj := mkNestedEnv_j nv mv k (acc + BitVec.ofNat 32 (k * t)) t
    simp only [memEvalExpr, litVal, hj, ofNat32_add_one]
  have up1 := nestedEnv_update_s nv mv k t acc
    (acc + BitVec.ofNat 32 (k * t))
  have up2 := nestedEnv_update_j nv mv k t (t + 1)
    (acc + BitVec.ofNat 32 (k * t))
  cases F <;>
    simp only [nestedBodyInner, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, hs, hj2, up1, up2]

/-- Memory inner loop correctness: folds the row suffix, leaving
    `Mem`/`Layout` untouched — mirrors `nestedInner_correct`. -/
theorem memNestedInner_correct (nv mv : BitVec 32)
    (F k t : Nat) (acc : BitVec 32) (m : Mem) (π : Layout)
    (ht32 : t ≤ mv.toNat) (ht2 : t < 2 ^ 32) (hm : mv.toNat < 2 ^ 32)
    (hF : mv.toNat - t ≤ F) :
    memEvalStmtFuel F nestedInner (mkNestedEnv nv mv k acc t) m π =
      .ok (((mkNestedEnv nv mv k
        (acc + rowSuffixU32 k t mv.toNat) mv.toNat, m, π)),
        .fellThrough) := by
  induction F generalizing t acc with
  | zero =>
    have htt : t = mv.toNat := by omega
    subst htt
    have hcond : memEvalExpr (.ult (.var "j") (.var "m"))
          (mkNestedEnv nv mv k acc mv.toNat) m π = .ok (.b false) := by
      simpa using
        (memNestedCondInner_eval nv mv k mv.toNat acc m π
          (by omega : mv.toNat < 2 ^ 32))
    have hnil := rowSuffix_nil k mv.toNat
    simp [nestedInner, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtZeroHandler, memEvalStmtWith, hcond, hnil,
      BitVec.add_zero]
  | succ F ih =>
    by_cases hlt : t < mv.toNat
    · have hcond : memEvalExpr (.ult (.var "j") (.var "m"))
          (mkNestedEnv nv mv k acc t) m π = .ok (.b true) := by
        simpa [hlt] using (memNestedCondInner_eval nv mv k t acc m π ht2)
      have hbody := memNestedBodyInner_eval F nv mv k t acc m π
      have hstep : memEvalStmtFuel (F + 1) nestedInner
            (mkNestedEnv nv mv k acc t) m π
          = memEvalStmtFuel F nestedInner
            (mkNestedEnv nv mv k (acc + BitVec.ofNat 32 (k * t)) (t + 1))
            m π := by
        simp [nestedInner, memEvalStmtFuel, memEvalSuccHandler,
          memEvalStmtWith, hcond, hbody]
      rw [hstep]
      have hrec := ih (t + 1) (acc + BitVec.ofNat 32 (k * t))
        (by omega) (by omega) (by omega)
      rw [hrec]
      have hrow := rowSuffix_step k t mv.toNat hlt
      have hacc : (acc + BitVec.ofNat 32 (k * t)) +
            rowSuffixU32 k (t + 1) mv.toNat
          = acc + rowSuffixU32 k t mv.toNat := by
        rw [hrow]; exact BitVec.add_assoc _ _ _
      rw [hacc]
    · have htt : t = mv.toNat := by omega
      subst htt
      have hcond : memEvalExpr (.ult (.var "j") (.var "m"))
            (mkNestedEnv nv mv k acc mv.toNat) m π = .ok (.b false) := by
        simpa using
          (memNestedCondInner_eval nv mv k mv.toNat acc m π
            (by omega : mv.toNat < 2 ^ 32))
      have hnil := rowSuffix_nil k mv.toNat
      simp [nestedInner, memEvalStmtFuel, memEvalSuccHandler,
        memEvalStmtWith, hcond, hnil, BitVec.add_zero]

/-- Memory outer body: run the inner loop, step `i`, reset `j` —
    mirrors `nestedBodyOuter_eval` (one inner fact covers all fuels). -/
theorem memNestedBodyOuter_eval (F : Nat) (nv mv : BitVec 32)
    (k : Nat) (acc : BitVec 32) (m : Mem) (π : Layout)
    (hmF : mv.toNat ≤ F)
    (hm32 : mv.toNat < 2 ^ 32) :
    memEvalStmtFuel F nestedBodyOuter (mkNestedEnv nv mv k acc 0) m π =
      .ok (((mkNestedEnv nv mv (k + 1) (acc + rowU32 k mv.toNat) 0,
        m, π)), .fellThrough) := by
  have hinner : memEvalStmtFuel F nestedInner (mkNestedEnv nv mv k acc 0)
        m π =
        .ok (((mkNestedEnv nv mv k (acc + rowU32 k mv.toNat) mv.toNat,
          m, π)), .fellThrough) := by
    have h := memNestedInner_correct nv mv F k 0 acc m π
      (Nat.zero_le _) (by omega) hm32 (by omega)
    rwa [rowSuffix_full] at h
  have hincr : memEvalExpr (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))
        (mkNestedEnv nv mv k (acc + rowU32 k mv.toNat) mv.toNat) m π =
        .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    have hii := mkNestedEnv_i nv mv k (acc + rowU32 k mv.toNat) mv.toNat
    simp only [memEvalExpr, litVal, hii, ofNat32_add_one]
  have up1 := nestedEnv_update_i nv mv k (k + 1) mv.toNat
    (acc + rowU32 k mv.toNat)
  have hreset : memEvalExpr (.lit (.u32 (BitVec.ofNat 32 0)))
        (mkNestedEnv nv mv (k + 1) (acc + rowU32 k mv.toNat) mv.toNat)
        m π =
        .ok (.u32 (BitVec.ofNat 32 0)) := rfl
  have up0 := nestedEnv_update_j nv mv (k + 1) mv.toNat 0
    (acc + rowU32 k mv.toNat)
  cases F with
  | zero =>
    have hinner0 : memEvalStmtWith memEvalStmtZeroHandler
          nestedInner (mkNestedEnv nv mv k acc 0) m π =
          .ok (((mkNestedEnv nv mv k (acc + rowU32 k mv.toNat) mv.toNat,
            m, π)), .fellThrough) := hinner
    simp [nestedBodyOuter, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, hinner0, hincr, up1, hreset, up0]
  | succ F =>
    have hinnerS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
          nestedInner (mkNestedEnv nv mv k acc 0) m π =
          .ok (((mkNestedEnv nv mv k (acc + rowU32 k mv.toNat) mv.toNat,
            m, π)), .fellThrough) := hinner
    simp [nestedBodyOuter, memEvalStmtFuel, memEvalStmtWith,
      hinnerS, hincr, up1, hreset, up0]

/-- Memory outer loop correctness: folds the nest suffix — mirrors
    `nestedOuter_correct` (one outer iteration costs `m+1` fuel). -/
theorem memNestedOuter_correct (nv mv : BitVec 32)
    (F k : Nat) (acc : BitVec 32) (m : Mem) (π : Layout)
    (hk : k ≤ nv.toNat) (hn : nv.toNat < 2 ^ 32) (hm : mv.toNat < 2 ^ 32)
    (hF : (nv.toNat - k) * (mv.toNat + 1) ≤ F) :
    memEvalStmtFuel F nestedOuter (mkNestedEnv nv mv k acc 0) m π =
      .ok (((mkNestedEnv nv mv nv.toNat
        (acc + nestSuffixU32 k nv.toNat mv.toNat) 0, m, π)),
        .fellThrough) := by
  induction F generalizing k acc with
  | zero =>
    have hkk : k = nv.toNat := by
      have hpos : 0 < nv.toNat - k ∨ k = nv.toNat := by omega
      rcases hpos with hpos | hkk
      · have hge := Nat.le_mul_of_pos_left (mv.toNat + 1) hpos
        omega
      · exact hkk
    subst hkk
    have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
          (mkNestedEnv nv mv nv.toNat acc 0) m π = .ok (.b false) := by
      simpa using (memNestedCondOuter_eval nv mv nv.toNat 0 acc m π hn)
    have hnil := nestSuffix_nil nv.toNat nv.toNat mv.toNat (Nat.le_refl _)
    simp [nestedOuter, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtZeroHandler, memEvalStmtWith, hcond, hnil,
      BitVec.add_zero]
  | succ F ih =>
    by_cases hlt : k < nv.toNat
    · have hk32 : k < 2 ^ 32 := by omega
      have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
            (mkNestedEnv nv mv k acc 0) m π = .ok (.b true) := by
        simpa [hlt] using (memNestedCondOuter_eval nv mv k 0 acc m π hk32)
      have hbody := memNestedBodyOuter_eval F nv mv k acc m π
        (by have hge := Nat.le_mul_of_pos_left (mv.toNat + 1)
              (show 0 < nv.toNat - k by omega)
            omega)
        hm
      have hstep : memEvalStmtFuel (F + 1) nestedOuter
            (mkNestedEnv nv mv k acc 0) m π
          = memEvalStmtFuel F nestedOuter
            (mkNestedEnv nv mv (k + 1) (acc + rowU32 k mv.toNat) 0) m π := by
        simp [nestedOuter, memEvalStmtFuel, memEvalSuccHandler,
          memEvalStmtWith, hcond, hbody]
      rw [hstep]
      have hsplit : (nv.toNat - k) * (mv.toNat + 1)
          = (nv.toNat - (k + 1)) * (mv.toNat + 1) + (mv.toNat + 1) := by
        have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
        rw [hkk1, Nat.add_mul, Nat.one_mul]
      have hrec := ih (k + 1) (acc + rowU32 k mv.toNat)
        (by omega)
        (show (nv.toNat - (k + 1)) * (mv.toNat + 1) ≤ F by omega)
      rw [hrec]
      have hkk1 : nv.toNat - k = (nv.toNat - (k + 1)) + 1 := by omega
      have hnest := nestSuffix_step k nv.toNat mv.toNat hlt
      have hacc : (acc + rowU32 k mv.toNat) +
            nestSuffixU32 (k + 1) nv.toNat mv.toNat
          = acc + nestSuffixU32 k nv.toNat mv.toNat := by
        rw [hnest]; exact BitVec.add_assoc _ _ _
      rw [hacc]
    · have hkk : k = nv.toNat := by omega
      subst hkk
      have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
            (mkNestedEnv nv mv nv.toNat acc 0) m π = .ok (.b false) := by
        simpa using (memNestedCondOuter_eval nv mv nv.toNat 0 acc m π hn)
      have hnil := nestSuffix_nil nv.toNat nv.toNat mv.toNat (Nat.le_refl _)
      simp [nestedOuter, memEvalStmtFuel, memEvalSuccHandler,
        memEvalStmtWith, hcond, hnil, BitVec.add_zero]

/-- `memEval` for `nested_sum`, fuel-generalized — mirrors
    `evalFuncFuel_nested` (memory rides alongside, untouched). -/
theorem memEvalFuncFuel_nested (F : Nat) (nv mv : BitVec 32)
    (hn : nv.toNat < 2 ^ 32) (hm : mv.toNat < 2 ^ 32)
    (hF : nv.toNat * (mv.toNat + 1) ≤ F) :
    memEvalFuncFuel F nestedFunc [.u32 nv, .u32 mv] = nestedFwd nv mv := by
  have hbf : nestedFunc.args =
      [{ name := "n", ty := .u 32, role := .owned },
       { name := "m", ty := .u 32, role := .owned }] := rfl
  have hbody : nestedFunc.body =
      .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "j" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq nestedOuter
            (.return_ (.var "s"))))) := rfl
  have hb : bindMemArgs
      [{ name := "n", ty := .u 32, role := .owned },
       { name := "m", ty := .u 32, role := .owned }]
      [.u32 nv, .u32 mv] emptyMem =
      some ([("n", .u32 nv), ("m", .u32 mv)], emptyMem, []) := rfl
  have henv : [("j", .u32 (BitVec.ofNat 32 0)),
        ("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("n", .u32 nv), ("m", .u32 mv)]
      = mkNestedEnv nv mv 0 (BitVec.ofNat 32 0) 0 := rfl
  have hfull := nestSuffix_full nv.toNat mv.toNat
  have hsret : envLookup
        (mkNestedEnv nv mv nv.toNat (nestedSumU32 nv.toNat mv.toNat) 0)
        "s" = some (.u32 (nestedSumU32 nv.toNat mv.toNat)) :=
    mkNestedEnv_s nv mv nv.toNat (nestedSumU32 nv.toNat mv.toNat) 0
  have hret : memEvalExpr (.var "s")
      (mkNestedEnv nv mv nv.toNat (nestedSumU32 nv.toNat mv.toNat) 0)
      emptyMem [] = .ok (.u32 (nestedSumU32 nv.toNat mv.toNat)) := by
    simp [memEvalExpr, hsret]
  cases F with
  | zero =>
    have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
          nestedOuter (mkNestedEnv nv mv 0 (BitVec.ofNat 32 0) 0)
          emptyMem [] =
        .ok (((mkNestedEnv nv mv nv.toNat
            (BitVec.ofNat 32 0 + nestSuffixU32 0 nv.toNat mv.toNat) 0,
            emptyMem, [])), .fellThrough) :=
      memNestedOuter_correct nv mv 0 0 (BitVec.ofNat 32 0) emptyMem []
        (Nat.zero_le _) hn hm (by omega)
    simp only [memEvalFuncFuel, hbf, hbody, hb]
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, memEvalExpr,
      litVal, nestedFwd, henv, hloopH0, hsret, hfull, BitVec.zero_add]
  | succ F =>
    have hloopS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
          nestedOuter (mkNestedEnv nv mv 0 (BitVec.ofNat 32 0) 0)
          emptyMem [] =
        .ok (((mkNestedEnv nv mv nv.toNat
            (BitVec.ofNat 32 0 + nestSuffixU32 0 nv.toNat mv.toNat) 0,
            emptyMem, [])), .fellThrough) :=
      memNestedOuter_correct nv mv (F + 1) 0 (BitVec.ofNat 32 0) emptyMem []
        (Nat.zero_le _) hn hm (by omega)
    simp only [memEvalFuncFuel, hbf, hbody, hb]
    simp [memEvalStmtFuel, memEvalStmtWith, memEvalExpr, litVal, nestedFwd,
      henv, hloopS, hsret, hfull, BitVec.zero_add]

/-- Transfer for `nested_sum`: both sides equal `nestedFwd`. -/
theorem memTransfer_nested (F : Nat) (nv mv : BitVec 32)
    (hn : nv.toNat < 2 ^ 32) (hm : mv.toNat < 2 ^ 32)
    (hF : nv.toNat * (mv.toNat + 1) ≤ F)
    (_h : oracleNoalias nestedFunc [.u32 nv, .u32 mv]) :
    memEvalFuncFuel F nestedFunc [.u32 nv, .u32 mv] =
      evalFuncFuel F nestedFunc [.u32 nv, .u32 mv] := by
  rw [memEvalFuncFuel_nested F nv mv hn hm hF,
    evalFuncFuel_nested F nv mv hn hm hF]

/-- Memory loop condition reads the index against the bound — mirrors
    `skipCond_eval` (pure). -/
theorem memSkipCond_eval (nv : BitVec 32) (k : Nat) (acc : BitVec 32)
    (m : Mem) (π : Layout) (h : k < 2 ^ 32) :
    memEvalExpr (.ult (.var "i") (.var "n")) (mkSkipEnv nv k acc) m π =
      .ok (.b (decide (k < nv.toNat))) := by
  have hi := mkSkipEnv_i nv k acc
  have hn := mkSkipEnv_n nv k acc
  simp only [memEvalExpr, hi, hn, ofNat32_ult k nv h]

/-- Memory `ueq` against a const decides `Nat` equality — mirrors
    `skipCond_eq` (pure). -/
theorem memSkipCond_eq (nv : BitVec 32) (k c : Nat) (acc : BitVec 32)
    (m : Mem) (π : Layout) (hk : k < 2 ^ 32) (hc : c < 2 ^ 32) :
    memEvalExpr (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 c))))
      (mkSkipEnv nv k acc) m π = .ok (.b (decide (k = c))) := by
  have hi := mkSkipEnv_i nv k acc
  simp only [memEvalExpr, hi, litVal, ofNat32_beq k c hk hc]

/-- Memory body at `k = 2`: increment, signal `continued` (any fuel) —
    mirrors `skipBody_continue`. -/
theorem memSkipBody_continue (F : Nat) (nv : BitVec 32) (acc : BitVec 32)
    (m : Mem) (π : Layout) :
    memEvalStmtFuel F skipBody (mkSkipEnv nv 2 acc) m π =
      .ok (((mkSkipEnv nv 3 acc, m, π)), .continued) := by
  have hcond1 : memEvalExpr
        (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 2))))
        (mkSkipEnv nv 2 acc) m π = .ok (.b true) := by
    simpa using (memSkipCond_eq nv 2 2 acc m π (by decide) (by decide))
  have hincr : memEvalExpr (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))
        (mkSkipEnv nv 2 acc) m π = .ok (.u32 (BitVec.ofNat 32 3)) := by
    have hi := mkSkipEnv_i nv 2 acc
    have h3 : BitVec.ofNat 32 2 + BitVec.ofNat 32 1
        = BitVec.ofNat 32 3 :=
      ofNat32_add_one 2
    simp only [memEvalExpr, litVal, hi, h3]
  have upi := skipEnv_update_i nv 2 3 acc
  cases F <;>
    simp [skipBody, skipContBranch, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, hcond1, hincr, upi]

/-- Memory body at `k = 8`: signal `broke`, env untouched (any fuel) —
    mirrors `skipBody_break`. -/
theorem memSkipBody_break (F : Nat) (nv : BitVec 32) (acc : BitVec 32)
    (m : Mem) (π : Layout) :
    memEvalStmtFuel F skipBody (mkSkipEnv nv 8 acc) m π =
      .ok (((mkSkipEnv nv 8 acc, m, π)), .broke) := by
  have hcond1 : memEvalExpr
        (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 2))))
        (mkSkipEnv nv 8 acc) m π = .ok (.b false) := by
    have h := memSkipCond_eq nv 8 2 acc m π (by decide) (by decide)
    simpa using h
  have hcond2 : memEvalExpr
        (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 8))))
        (mkSkipEnv nv 8 acc) m π = .ok (.b true) := by
    simpa using (memSkipCond_eq nv 8 8 acc m π (by decide) (by decide))
  cases F <;>
    simp [skipBody, memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hcond1, hcond2]

/-- Memory body elsewhere: accumulate and step (any fuel) — mirrors
    `skipBody_step`. -/
theorem memSkipBody_step (F : Nat) (nv : BitVec 32) (k : Nat)
    (acc : BitVec 32) (m : Mem) (π : Layout)
    (hne2 : k ≠ 2) (hne8 : k ≠ 8) (hk32 : k < 2 ^ 32) :
    memEvalStmtFuel F skipBody (mkSkipEnv nv k acc) m π =
      .ok (((mkSkipEnv nv (k + 1) (acc + BitVec.ofNat 32 k), m, π)),
        .fellThrough) := by
  have hcond1 : memEvalExpr
        (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 2))))
        (mkSkipEnv nv k acc) m π = .ok (.b false) := by
    have h := memSkipCond_eq nv k 2 acc m π hk32 (by decide)
    simpa [hne2] using h
  have hcond2 : memEvalExpr
        (.ueq (.var "i") (.lit (.u32 (BitVec.ofNat 32 8))))
        (mkSkipEnv nv k acc) m π = .ok (.b false) := by
    have h := memSkipCond_eq nv k 8 acc m π hk32 (by decide)
    simpa [hne8] using h
  have hs : memEvalExpr (.uadd (.var "s") (.var "i"))
        (mkSkipEnv nv k acc) m π = .ok (.u32 (acc + BitVec.ofNat 32 k)) := by
    have h1 := mkSkipEnv_s nv k acc
    have hii := mkSkipEnv_i nv k acc
    simp only [memEvalExpr, h1, hii]
  have hi2 : memEvalExpr (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))
        (mkSkipEnv nv k (acc + BitVec.ofNat 32 k)) m π =
        .ok (.u32 (BitVec.ofNat 32 (k + 1))) := by
    have h1 := mkSkipEnv_i nv k (acc + BitVec.ofNat 32 k)
    simp only [memEvalExpr, litVal, h1, ofNat32_add_one]
  have up1 := skipEnv_update_s nv k acc (acc + BitVec.ofNat 32 k)
  have up2 := skipEnv_update_i nv k (k + 1) (acc + BitVec.ofNat 32 k)
  cases F <;>
    simp [skipBody, skipTail, memEvalStmtFuel, memEvalStmtZero,
      memEvalStmtWith, hcond1, hcond2, hs, hi2, up1, up2]

/-- Memory loop correctness: folds the skip suffix, exits with
    `i = min n 8` — mirrors `skipWhile_correct`. -/
theorem memSkipWhile_correct (nv : BitVec 32)
    (F k : Nat) (acc : BitVec 32) (m : Mem) (π : Layout)
    (hk : k ≤ min nv.toNat 8)
    (hF : min nv.toNat 8 - k + 1 ≤ F) :
    memEvalStmtFuel F skipWhile (mkSkipEnv nv k acc) m π =
      .ok (((mkSkipEnv nv (min nv.toNat 8)
        (acc + skipSuffixU32 k (min nv.toNat 8)), m, π)),
        .fellThrough) := by
  induction F generalizing k acc with
  | zero => omega
  | succ F ih =>
    by_cases hlt : k < nv.toNat
    · by_cases h2 : k = 2
      · subst h2
        have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
              (mkSkipEnv nv 2 acc) m π = .ok (.b true) := by
          have hk32 : (2 : Nat) < 2 ^ 32 := by decide
          simpa [hlt] using (memSkipCond_eval nv 2 acc m π hk32)
        have hbody := memSkipBody_continue F nv acc m π
        have hstep : memEvalStmtFuel (F + 1) skipWhile (mkSkipEnv nv 2 acc)
              m π
            = memEvalStmtFuel F skipWhile (mkSkipEnv nv 3 acc) m π := by
          simp [skipWhile, memEvalStmtFuel, memEvalSuccHandler,
            memEvalStmtWith, hcond, hbody]
        rw [hstep]
        have hrec := ih 3 acc (by omega) (by omega)
        rw [hrec]
        have hskip := skipSuffix_skip2 (min nv.toNat 8) (by omega)
        have hacc : acc + skipSuffixU32 3 (min nv.toNat 8)
            = acc + skipSuffixU32 2 (min nv.toNat 8) := by
          rw [hskip]
        rw [hacc]
      · by_cases h8 : k = 8
        · subst h8
          have he : min nv.toNat 8 = 8 := by omega
          have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
                (mkSkipEnv nv 8 acc) m π = .ok (.b true) := by
            have hk32 : (8 : Nat) < 2 ^ 32 := by decide
            simpa [hlt] using (memSkipCond_eval nv 8 acc m π hk32)
          have hbody := memSkipBody_break F nv acc m π
          have hnil8 := skipSuffix_nil 8 8 (Nat.le_refl 8)
          simp [skipWhile, memEvalStmtFuel, memEvalSuccHandler,
            memEvalStmtWith, hcond, hbody, he, hnil8, BitVec.add_zero]
        · have hk32 : k < 2 ^ 32 := by omega
          have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
                (mkSkipEnv nv k acc) m π = .ok (.b true) := by
            simpa [hlt] using (memSkipCond_eval nv k acc m π hk32)
          have hbody := memSkipBody_step F nv k acc m π h2 h8 hk32
          have hstep : memEvalStmtFuel (F + 1) skipWhile (mkSkipEnv nv k acc)
                m π
              = memEvalStmtFuel F skipWhile
                (mkSkipEnv nv (k + 1) (acc + BitVec.ofNat 32 k)) m π := by
            simp [skipWhile, memEvalStmtFuel, memEvalSuccHandler,
              memEvalStmtWith, hcond, hbody]
          rw [hstep]
          have hrec := ih (k + 1) (acc + BitVec.ofNat 32 k)
            (by omega) (by omega)
          rw [hrec]
          have hlt' : k < min nv.toNat 8 := by omega
          have hstep' := skipSuffix_step k (min nv.toNat 8) hlt' h2
          have hacc : (acc + BitVec.ofNat 32 k) +
                skipSuffixU32 (k + 1) (min nv.toNat 8)
              = acc + skipSuffixU32 k (min nv.toNat 8) := by
            rw [hstep']; exact BitVec.add_assoc _ _ _
          rw [hacc]
    · have hkk : k = min nv.toNat 8 := by omega
      subst hkk
      have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
            (mkSkipEnv nv (min nv.toNat 8) acc) m π = .ok (.b false) := by
        have hfalse : (decide (min nv.toNat 8 < nv.toNat)) = false := by
          have : ¬ min nv.toNat 8 < nv.toNat := by omega
          simp [this]
        have hk32 : min nv.toNat 8 < 2 ^ 32 := by omega
        have h := memSkipCond_eval nv (min nv.toNat 8) acc m π hk32
        rwa [hfalse] at h
      have hnil := skipSuffix_nil (min nv.toNat 8) (min nv.toNat 8)
        (Nat.le_refl _)
      simp [skipWhile, memEvalStmtFuel, memEvalSuccHandler,
        memEvalStmtWith, hcond, hnil, BitVec.add_zero]

/-- `memEval` for `skip_sum`, fuel-generalized — mirrors
    `evalFuncFuel_skip`. -/
theorem memEvalFuncFuel_skip (F : Nat) (nv : BitVec 32)
    (hF : min nv.toNat 8 + 1 ≤ F) :
    memEvalFuncFuel F skipFunc [.u32 nv] = skipFwd nv := by
  have hbf : skipFunc.args =
      [{ name := "n", ty := .u 32, role := .owned }] := rfl
  have hbody : skipFunc.body =
      .seq (.let_ "s" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq skipWhile
            (.return_ (.var "s")))) := rfl
  have hb : bindMemArgs
      [{ name := "n", ty := .u 32, role := .owned }]
      [.u32 nv] emptyMem =
      some ([("n", .u32 nv)], emptyMem, []) := rfl
  have henv : [("i", .u32 (BitVec.ofNat 32 0)),
        ("s", .u32 (BitVec.ofNat 32 0)),
        ("n", .u32 nv)]
      = mkSkipEnv nv 0 (BitVec.ofNat 32 0) := rfl
  have hfull := skipSuffix_full nv.toNat
  have hsret : envLookup
        (mkSkipEnv nv (min nv.toNat 8) (skipSumU32 nv.toNat)) "s" =
        some (.u32 (skipSumU32 nv.toNat)) :=
    mkSkipEnv_s nv (min nv.toNat 8) (skipSumU32 nv.toNat)
  cases F with
  | zero =>
    have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
          skipWhile (mkSkipEnv nv 0 (BitVec.ofNat 32 0))
          emptyMem [] =
        .ok (((mkSkipEnv nv (min nv.toNat 8)
            (BitVec.ofNat 32 0 + skipSuffixU32 0 (min nv.toNat 8)),
            emptyMem, [])), .fellThrough) :=
      memSkipWhile_correct nv 0 0 (BitVec.ofNat 32 0) emptyMem []
        (Nat.zero_le _) (by omega)
    simp only [memEvalFuncFuel, hbf, hbody, hb]
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, memEvalExpr,
      litVal, skipFwd, henv, hloopH0, hsret, hfull, BitVec.zero_add]
  | succ F =>
    have hloopS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
          skipWhile (mkSkipEnv nv 0 (BitVec.ofNat 32 0))
          emptyMem [] =
        .ok (((mkSkipEnv nv (min nv.toNat 8)
            (BitVec.ofNat 32 0 + skipSuffixU32 0 (min nv.toNat 8)),
            emptyMem, [])), .fellThrough) :=
      memSkipWhile_correct nv (F + 1) 0 (BitVec.ofNat 32 0) emptyMem []
        (Nat.zero_le _) (by omega)
    simp only [memEvalFuncFuel, hbf, hbody, hb]
    simp [memEvalStmtFuel, memEvalStmtWith, memEvalExpr,
      litVal, skipFwd, henv, hloopS, hsret, hfull, BitVec.zero_add]

/-- Transfer for `skip_sum`: both sides equal `skipFwd`. -/
theorem memTransfer_skip (F : Nat) (nv : BitVec 32)
    (hF : min nv.toNat 8 + 1 ≤ F)
    (_h : oracleNoalias skipFunc [.u32 nv]) :
    memEvalFuncFuel F skipFunc [.u32 nv] =
      evalFuncFuel F skipFunc [.u32 nv] := by
  rw [memEvalFuncFuel_skip F nv hF, evalFuncFuel_skip F nv hF]

/-! ## M3c flow transfer: `find_eq` (single-block stride search) -/

/-- Memory loop condition reads the index against the bound (pure —
    mirrors `findCond_eval`). -/
theorem memFindCond_eval (l : List (BitVec 32)) (nv kv : BitVec 32)
    (t : Nat) (m : Mem) (π : Layout) (h : t < 2 ^ 32) :
    memEvalExpr (.ult (.var "i") (.var "n")) (mkFindEnv l nv kv t) m π =
      .ok (.b (decide (t < nv.toNat))) := by
  have hi := mkFindEnv_i l nv kv t
  have hn := mkFindEnv_n l nv kv t
  simp only [memEvalExpr, hi, hn, ofNat32_ult t nv h]

/-- Memory body on match: return the index (any fuel) — mirrors
    `findBody_hit` (the `idx` read cross-checks memory against the
    value list, as in `memSumBody_eval`). -/
theorem memFindBody_hit (F : Nat) (l : List (BitVec 32)) (nv kv : BitVec 32)
    (t : Nat) (x : BitVec 32) (m : Mem) (π : Layout)
    (hget : l[t]? = some x) (heq : x = kv) (ht32 : t < 2 ^ 32)
    (hlay : layoutLookup π "a" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, l⟩) :
    memEvalStmtFuel F findBody (mkFindEnv l nv kv t) m π =
      .ok (((mkFindEnv l nv kv t, m, π)),
        .returned (.u32 (BitVec.ofNat 32 t))) := by
  have hkk : (BitVec.ofNat 32 t).toNat = t := ofNat32_toNat t ht32
  have ha := mkFindEnv_a l nv kv t
  have hii := mkFindEnv_i l nv kv t
  have hload : memLoad m 0 0 (BitVec.ofNat 32 t).toNat = .ok x := by
    rw [hkk]
    exact memLoad_hit m 0 0 t ⟨0, true, l⟩ x hmem rfl rfl hget
  have hget' : l[(BitVec.ofNat 32 t).toNat]? = some x := by
    rw [hkk]; exact hget
  have hidx : memEvalExpr (.idx "a" (.var "i")) (mkFindEnv l nv kv t) m π =
        .ok (.u32 x) := by
    simp only [memEvalExpr, hlay, ha, hii, hload, hget',
      beq_self_eq_true, ↓reduceIte]
  have hk := mkFindEnv_k l nv kv t
  have hcond : memEvalExpr (.ueq (.idx "a" (.var "i")) (.var "k"))
        (mkFindEnv l nv kv t) m π = .ok (.b true) := by
    simp only [memEvalExpr, hlay, ha, hii, hload, hget', hk, heq,
      beq_self_eq_true, ↓reduceIte]
  have hret : memEvalExpr (.var "i") (mkFindEnv l nv kv t) m π =
        .ok (.u32 (BitVec.ofNat 32 t)) := by
    simp [memEvalExpr, hii]
  cases F <;>
    simp [findBody, memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hcond, hret]

/-- Memory body on miss: step the index (any fuel) — mirrors
    `findBody_miss`. -/
theorem memFindBody_miss (F : Nat) (l : List (BitVec 32)) (nv kv : BitVec 32)
    (t : Nat) (m : Mem) (π : Layout)
    (hmiss : ∀ x, l[t]? = some x → x ≠ kv)
    (htlen : t < l.length) (ht32 : t < 2 ^ 32)
    (hlay : layoutLookup π "a" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, l⟩) :
    memEvalStmtFuel F findBody (mkFindEnv l nv kv t) m π =
      .ok (((mkFindEnv l nv kv (t + 1), m, π)), .fellThrough) := by
  have hkk : (BitVec.ofNat 32 t).toNat = t := ofNat32_toNat t ht32
  have hget : l[t]? = some l[t] := List.getElem?_eq_getElem htlen
  have hne : l[t] ≠ kv := hmiss _ hget
  have ha := mkFindEnv_a l nv kv t
  have hii := mkFindEnv_i l nv kv t
  have hload : memLoad m 0 0 (BitVec.ofNat 32 t).toNat = .ok l[t] := by
    rw [hkk]
    exact memLoad_hit m 0 0 t ⟨0, true, l⟩ l[t] hmem rfl rfl hget
  have hget' : l[(BitVec.ofNat 32 t).toNat]? = some l[t] := by
    rw [hkk]; exact hget
  have hidx : memEvalExpr (.idx "a" (.var "i")) (mkFindEnv l nv kv t) m π =
        .ok (.u32 l[t]) := by
    simp only [memEvalExpr, hlay, ha, hii, hload, hget',
      beq_self_eq_true, ↓reduceIte]
  have hk := mkFindEnv_k l nv kv t
  have hcond : memEvalExpr (.ueq (.idx "a" (.var "i")) (.var "k"))
        (mkFindEnv l nv kv t) m π = .ok (.b false) := by
    simp only [memEvalExpr, hlay, ha, hii, hload, hget', hk,
      beq_self_eq_true, ↓reduceIte]
    simp [hne]
  have hi2 : memEvalExpr (.uadd (.var "i") (.lit (.u32 (BitVec.ofNat 32 1))))
        (mkFindEnv l nv kv t) m π =
        .ok (.u32 (BitVec.ofNat 32 (t + 1))) := by
    simp only [memEvalExpr, litVal, hii, ofNat32_add_one]
  have up := findEnv_update_i l nv kv t (t + 1)
  cases F <;>
    simp [findBody, memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hcond, hi2, up]

/-- Memory body past the end: the index read fails `OOB` (any fuel) —
    mirrors `findBody_oob` (memory bounds fail in lockstep: block data
    = value words). -/
theorem memFindBody_oob (F : Nat) (l : List (BitVec 32)) (nv kv : BitVec 32)
    (m : Mem) (π : Layout)
    (hlen32 : l.length < 2 ^ 32)
    (hlay : layoutLookup π "a" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, l⟩) :
    memEvalStmtFuel F findBody (mkFindEnv l nv kv l.length) m π =
      .error .OOB := by
  have hkk : (BitVec.ofNat 32 l.length).toNat = l.length :=
    ofNat32_toNat _ hlen32
  have hget : l[l.length]? = none :=
    List.getElem?_eq_none (Nat.le_refl _)
  have ha := mkFindEnv_a l nv kv l.length
  have hii := mkFindEnv_i l nv kv l.length
  have hload : memLoad m 0 0 (BitVec.ofNat 32 l.length).toNat =
      .error .OOB := by
    rw [hkk]
    simp [memLoad, hmem]
  have herr : memEvalExpr (.ueq (.idx "a" (.var "i")) (.var "k"))
        (mkFindEnv l nv kv l.length) m π = .error .OOB := by
    have hget' : l[(BitVec.ofNat 32 l.length).toNat]? = none := by
      rw [hkk]; exact hget
    simp only [memEvalExpr, hlay, ha, hii, hload, hget']
  cases F <;>
    simp [findBody, memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, herr]

/-- Memory loop correctness, hit — mirrors `findWhile_some`. -/
theorem memFindWhile_some (l : List (BitVec 32)) (nv kv : BitVec 32)
    (F t j : Nat) (m : Mem) (π : Layout)
    (htm : t ≤ min nv.toNat l.length)
    (h32n : nv.toNat < 2 ^ 32)
    (hF : min nv.toNat l.length - t + 1 ≤ F)
    (hlay : layoutLookup π "a" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, l⟩)
    (hfind : findSuffixU32 l t (min nv.toNat l.length) kv = some j) :
    memEvalStmtFuel F findWhile (mkFindEnv l nv kv t) m π =
      .ok (((mkFindEnv l nv kv j, m, π)),
        .returned (.u32 (BitVec.ofNat 32 j))) := by
  induction F generalizing t j with
  | zero => omega
  | succ F ih =>
    by_cases hlt : t < min nv.toNat l.length
    · have htn : t < nv.toNat := by omega
      have htl : t < l.length := by omega
      have ht32 : t < 2 ^ 32 := by omega
      have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
            (mkFindEnv l nv kv t) m π = .ok (.b true) := by
        simpa [htn] using (memFindCond_eval l nv kv t m π ht32)
      match hget : l[t]? with
      | some x =>
        by_cases heq : x = kv
        · have hbody := memFindBody_hit F l nv kv t x m π hget heq ht32
            hlay hmem
          have hfound := findSuffix_hit l t (min nv.toNat l.length) kv x
            hget heq hlt
          have hjt : t = j := by
            rw [hfound] at hfind
            exact Option.some_inj.mp hfind
          have hstep : memEvalStmtFuel (F + 1) findWhile
                (mkFindEnv l nv kv t) m π
              = .ok (((mkFindEnv l nv kv t, m, π)),
                .returned (.u32 (BitVec.ofNat 32 t))) := by
            simp [findWhile, memEvalStmtFuel, memEvalSuccHandler,
              memEvalStmtWith, hcond, hbody]
          rw [← hjt]
          exact hstep
        · have hmiss : ∀ y, l[t]? = some y → y ≠ kv := by
            intro y hy
            rw [hget] at hy
            cases hy
            exact heq
          have hbody := memFindBody_miss F l nv kv t m π hmiss htl ht32
            hlay hmem
          have htail := findSuffix_miss l t (min nv.toNat l.length) kv
            hmiss hlt
          have hstep : memEvalStmtFuel (F + 1) findWhile
                (mkFindEnv l nv kv t) m π
              = memEvalStmtFuel F findWhile (mkFindEnv l nv kv (t + 1))
                m π := by
            simp [findWhile, memEvalStmtFuel, memEvalSuccHandler,
              memEvalStmtWith, hcond, hbody]
          rw [hstep]
          rw [htail] at hfind
          exact ih (t + 1) j (by omega) (by omega) hfind
      | none =>
        have hsome : l[t]? = some l[t] := List.getElem?_eq_getElem htl
        rw [hsome] at hget
        simp at hget
    · have htt : t = min nv.toNat l.length := by omega
      subst htt
      have hnil := findSuffix_nil l (min nv.toNat l.length) kv
      rw [hnil] at hfind
      simp at hfind

/-- Memory loop correctness, miss — mirrors `findWhile_none`. -/
theorem memFindWhile_none (l : List (BitVec 32)) (nv kv : BitVec 32)
    (F t : Nat) (m : Mem) (π : Layout)
    (htm : t ≤ min nv.toNat l.length)
    (h32n : nv.toNat < 2 ^ 32) (h32l : l.length < 2 ^ 32)
    (hF : min nv.toNat l.length - t + 1 ≤ F)
    (hlay : layoutLookup π "a" = some (0, 0))
    (hmem : memFind m 0 = some ⟨0, true, l⟩)
    (hfind : findSuffixU32 l t (min nv.toNat l.length) kv = none) :
    memEvalStmtFuel F findWhile (mkFindEnv l nv kv t) m π =
      if decide (nv.toNat ≤ l.length) then
        .ok (((mkFindEnv l nv kv nv.toNat, m, π)), .fellThrough)
      else .error .OOB := by
  induction F generalizing t with
  | zero => omega
  | succ F ih =>
    by_cases hlt : t < min nv.toNat l.length
    · have htn : t < nv.toNat := by omega
      have htl : t < l.length := by omega
      have ht32 : t < 2 ^ 32 := by omega
      have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
            (mkFindEnv l nv kv t) m π = .ok (.b true) := by
        simpa [htn] using (memFindCond_eval l nv kv t m π ht32)
      have hget : l[t]? = some l[t] := List.getElem?_eq_getElem htl
      by_cases heq : l[t] = kv
      · exfalso
        have hfound := findSuffix_hit l t (min nv.toNat l.length) kv l[t]
          hget heq hlt
        rw [hfound] at hfind
        simp at hfind
      · have hmiss : ∀ y, l[t]? = some y → y ≠ kv := by
          intro y hy
          rw [hget] at hy
          cases hy
          exact heq
        have hbody := memFindBody_miss F l nv kv t m π hmiss htl ht32
          hlay hmem
        have htail := findSuffix_miss l t (min nv.toNat l.length) kv
          hmiss hlt
        have hstep : memEvalStmtFuel (F + 1) findWhile
              (mkFindEnv l nv kv t) m π
            = memEvalStmtFuel F findWhile (mkFindEnv l nv kv (t + 1))
              m π := by
          simp [findWhile, memEvalStmtFuel, memEvalSuccHandler,
            memEvalStmtWith, hcond, hbody]
        rw [hstep]
        rw [htail] at hfind
        exact ih (t + 1) (by omega) (by omega) hfind
    · have htt : t = min nv.toNat l.length := by omega
      by_cases hnlen : nv.toNat ≤ l.length
      · have htn : t = nv.toNat := by omega
        subst htn
        have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
              (mkFindEnv l nv kv nv.toNat) m π = .ok (.b false) := by
          simpa using (memFindCond_eval l nv kv nv.toNat m π h32n)
        have htrue : (decide (nv.toNat ≤ l.length)) = true := by
          simp [hnlen]
        simp [findWhile, memEvalStmtFuel, memEvalSuccHandler,
          memEvalStmtWith, hcond, htrue]
      · have htl2 : t = l.length := by omega
        subst htl2
        have hlt' : l.length < nv.toNat := by omega
        have hcond : memEvalExpr (.ult (.var "i") (.var "n"))
              (mkFindEnv l nv kv l.length) m π = .ok (.b true) := by
          simpa [hlt'] using (memFindCond_eval l nv kv l.length m π h32l)
        have hbody := memFindBody_oob F l nv kv m π h32l hlay hmem
        have hfalse : (decide (nv.toNat ≤ l.length)) = false := by
          simp [hnlen]
        simp [findWhile, memEvalStmtFuel, memEvalSuccHandler,
          memEvalStmtWith, hcond, hbody, hfalse]

/-- `memEval` for `find_eq`, fuel-generalized — mirrors
    `evalFuncFuel_find` (memory rides alongside the singleton block). -/
theorem memEvalFuncFuel_findEq (F : Nat) (l : List (BitVec 32))
    (nv kv : BitVec 32)
    (h32n : nv.toNat < 2 ^ 32) (h32l : l.length < 2 ^ 32)
    (hF : min nv.toNat l.length + 1 ≤ F) :
    memEvalFuncFuel F findEqFunc [.arr32 l, .u32 nv, .u32 kv] =
      findEqFwd l nv kv := by
  have hbf : findEqFunc.args =
      [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
       { name := "n", ty := .u 32, role := .owned },
       { name := "k", ty := .u 32, role := .owned }] := rfl
  have hbody : findEqFunc.body =
      .seq (.let_ "i" (.u 32) (.lit (.u32 (BitVec.ofNat 32 0))))
      (.seq findWhile
            (.return_ (.var "n"))) := rfl
  have hb := bindMemArgs_findEq l nv kv
  have hlay : layoutLookup [("a", 0, 0)] "a" = some (0, 0) := by
    simp [layoutLookup]
  have hmem : memFind ⟨1, [(0, ⟨0, true, l⟩)], []⟩ 0 =
      some ⟨0, true, l⟩ := by
    simp [memFind]
  have henv : [("i", .u32 (BitVec.ofNat 32 0)), ("a", .arr32 l),
        ("n", .u32 nv), ("k", .u32 kv)]
      = mkFindEnv l nv kv 0 := rfl
  have hbridge := findSuffix_zero_idx l nv.toNat kv
  match hfi : findIdxU32 l nv.toNat kv with
  | some j =>
    have hloop : ∀ (G : Nat),
        min nv.toNat l.length + 1 ≤ G →
        memEvalStmtFuel G findWhile (mkFindEnv l nv kv 0)
          ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
          .ok (((mkFindEnv l nv kv j, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
            [("a", 0, 0)])), .returned (.u32 (BitVec.ofNat 32 j))) := by
      intro G hG
      exact memFindWhile_some l nv kv G 0 j _ _
        (Nat.zero_le _) h32n (by omega) hlay hmem
        (by rw [hbridge, hfi])
    cases F with
    | zero =>
      have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
            findWhile (mkFindEnv l nv kv 0)
            ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
          .ok (((mkFindEnv l nv kv j, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
            [("a", 0, 0)])), .returned (.u32 (BitVec.ofNat 32 j))) :=
        hloop 0 (by omega)
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, memEvalExpr,
        litVal, findEqFwd, findEqOut, henv, hloopH0, hfi]
    | succ F =>
      have hloopS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
            findWhile (mkFindEnv l nv kv 0)
            ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
          .ok (((mkFindEnv l nv kv j, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
            [("a", 0, 0)])), .returned (.u32 (BitVec.ofNat 32 j))) :=
        hloop (F + 1) (by omega)
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      simp [memEvalStmtFuel, memEvalStmtWith, memEvalExpr,
        litVal, findEqFwd, findEqOut, henv, hloopS, hfi]
  | none =>
    have hloop : ∀ (G : Nat),
        min nv.toNat l.length + 1 ≤ G →
        memEvalStmtFuel G findWhile (mkFindEnv l nv kv 0)
          ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
          if decide (nv.toNat ≤ l.length) then
            .ok (((mkFindEnv l nv kv nv.toNat, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
              [("a", 0, 0)])), .fellThrough)
          else .error .OOB := by
      intro G hG
      exact memFindWhile_none l nv kv G 0 _ _
        (Nat.zero_le _) h32n h32l (by omega) hlay hmem
        (by rw [hbridge, hfi])
    by_cases hle : nv.toNat ≤ l.length
    · have htrue : (decide (nv.toNat ≤ l.length)) = true := by simp [hle]
      have hsnret : envLookup (mkFindEnv l nv kv nv.toNat) "n" =
            some (.u32 nv) :=
        mkFindEnv_n l nv kv nv.toNat
      have hinv : BitVec.ofNat 32 nv.toNat = nv := ofNat32_toNat_inv nv
      cases F with
      | zero =>
        have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
              findWhile (mkFindEnv l nv kv 0)
              ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
            .ok (((mkFindEnv l nv kv nv.toNat, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
              [("a", 0, 0)])), .fellThrough) := by
          have h := hloop 0 (by omega)
          rwa [htrue] at h
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, memEvalExpr,
          litVal, findEqFwd, findEqOut, henv, hloopH0, hsnret, hfi, htrue,
          hinv]
      | succ F =>
        have hloopS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
              findWhile (mkFindEnv l nv kv 0)
              ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] =
            .ok (((mkFindEnv l nv kv nv.toNat, ⟨1, [(0, ⟨0, true, l⟩)], []⟩,
              [("a", 0, 0)])), .fellThrough) := by
          have h := hloop (F + 1) (by omega)
          rwa [htrue] at h
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        simp [memEvalStmtFuel, memEvalStmtWith, memEvalExpr,
          litVal, findEqFwd, findEqOut, henv, hloopS, hsnret, hfi, htrue,
          hinv]
    · have hfalse : (decide (nv.toNat ≤ l.length)) = false := by
        simp [hle]
      cases F with
      | zero =>
        have hloopH0 : memEvalStmtWith memEvalStmtZeroHandler
              findWhile (mkFindEnv l nv kv 0)
              ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] = .error .OOB := by
          have h := hloop 0 (by omega)
          rwa [hfalse] at h
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, memEvalExpr,
          litVal, findEqFwd, findEqOut, henv, hloopH0, hfi, hfalse]
      | succ F =>
        have hloopS : memEvalStmtWith (memEvalSuccHandler (memEvalStmtFuel F))
              findWhile (mkFindEnv l nv kv 0)
              ⟨1, [(0, ⟨0, true, l⟩)], []⟩ [("a", 0, 0)] = .error .OOB := by
          have h := hloop (F + 1) (by omega)
          rwa [hfalse] at h
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        simp [memEvalStmtFuel, memEvalStmtWith, memEvalExpr,
          litVal, findEqFwd, findEqOut, henv, hloopS, hfi, hfalse]

/-- Transfer for `find_eq`: both sides equal `findEqFwd`. -/
theorem memTransfer_findEq (F : Nat) (l : List (BitVec 32))
    (nv kv : BitVec 32)
    (h32n : nv.toNat < 2 ^ 32) (h32l : l.length < 2 ^ 32)
    (hF : min nv.toNat l.length + 1 ≤ F)
    (_h : oracleNoalias findEqFunc [.arr32 l, .u32 nv, .u32 kv]) :
    memEvalFuncFuel F findEqFunc [.arr32 l, .u32 nv, .u32 kv] =
      evalFuncFuel F findEqFunc [.arr32 l, .u32 nv, .u32 kv] := by
  rw [memEvalFuncFuel_findEq F l nv kv h32n h32l hF,
    evalFuncFuel_find F l nv kv h32n h32l hF]


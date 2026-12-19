/-
Circe.Emit.TwiceSum — Step 3.3: two-call entry composition
(`p.sum() + p.sum()`): the entry binds both call results to
the same dst `s` (the generic callRet naming for this
spelling — the overwrite is harmless because both calls are
pure with identical arguments, and the matcher pins the
shape exactly), then checked-adds. Evaluation is program
evaluation over `[methodSumFunc]` (S1 DAG discipline), like
`pointSumRef` at two calls.
-/
import Circe.Emit.Fragment
import Circe.Emit.Method
import Circe.Emit.StructTriple

/-- Canonical CoreIR for `tests/cpp/twice_sum.cpp`: two
    `callRet`s into the `sum` leaf (same dst `s`, same arg)
    and a checked add of the bound var with itself. -/
def twiceSumFunc : Func :=
  ⟨"_Z9twice_sumRK5Point",
   [{ name := "p", ty := .struct "Point" [.i 32, .i 32], role := .owned }],
   .i 32,
   .seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
        (.seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
              (.return_ (.add (.var "s") (.var "s"))))⟩

/-- Value-level forward for `twice_sum`: the field sum
    checked-added to itself (cf. rendered `twice_sum_fwd`,
    which delegates to `twiceSumFwd`). -/
def twiceSumFwd (px py : BitVec 32) : Result Value :=
  match checkedAddI32 px py with
  | .error e => .error e
  | .ok a => .i32 <$> checkedAddI32 a a

/-- Bridge: forward first-sum error propagates. -/
theorem twiceSumFwd_err_x (px py : BitVec 32) (e : Panic)
    (h : checkedAddI32 px py = .error e) :
    twiceSumFwd px py = .error e := by
  simp [twiceSumFwd, h]

/-- Bridge: forward ok-path is the double checked add. -/
theorem twiceSumFwd_ok (px py a r : BitVec 32)
    (h1 : checkedAddI32 px py = .ok a) (h2 : checkedAddI32 a a = .ok r) :
    twiceSumFwd px py = .ok (.i32 r) := by
  simp [twiceSumFwd, h1, h2, i32_map_ok]

/-- Emitter correctness for `twice_sum`: program evaluation
    over `[methodSumFunc]` agrees with the forward on all
    inputs (ok and both error paths). -/
theorem evalProgFunc_twiceSum (F : Nat) (px py : BitVec 32) :
    evalProgFunc [methodSumFunc] F twiceSumFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      twiceSumFwd px py := by
  have hbind : bindArgs twiceSumFunc.args
      [.structVal "Point" [("x", px), ("y", py)]] =
      some [("p", .structVal "Point" [("x", px), ("y", py)])] := rfl
  have hbody : twiceSumFunc.body =
      .seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
           (.seq (.callRet "s" "_ZNK5Point3sumEv" ["p"])
                 (.return_ (.add (.var "s") (.var "s")))) := rfl
  have hp := envLookup_pointSumRef_p px py
  have hfind : findFunc [methodSumFunc] "_ZNK5Point3sumEv" =
      some methodSumFunc :=
    findFunc_hit methodSumFunc []
  have hargs : lookupArgs [("p", .structVal "Point" [("x", px), ("y", py)])]
      ["p"] = some [.structVal "Point" [("x", px), ("y", py)]] := by
    simp [lookupArgs, hp]
  have hcall := evalFuncFuel_methodSum F px py
  cases h1 : checkedAddI32 px py with
  | error e =>
    have hsum : methodSumFwd px py = .error e := by
      show Value.i32 <$> checkedAddI32 px py = .error e
      rw [h1]
      exact i32_map_error e
    have hcall' : evalFuncFuel F methodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .error e := by
      rw [hcall, hsum]
    have hstep := evalProgStmt_callRet_err [methodSumFunc] F "s"
      "_ZNK5Point3sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      [.structVal "Point" [("x", px), ("y", py)]] methodSumFunc e hargs
      hfind hcall'
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_err _ _ _ _ _ _ hstep]
    simp [twiceSumFwd, h1]
  | ok a =>
    have hsum : methodSumFwd px py = .ok (.i32 a) := by
      show Value.i32 <$> checkedAddI32 px py = .ok (.i32 a)
      rw [h1]
      exact i32_map_ok a
    have hcall' : evalFuncFuel F methodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .ok (.i32 a) := by
      rw [hcall, hsum]
    have hstep1 := evalProgStmt_callRet_ok [methodSumFunc] F "s"
      "_ZNK5Point3sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      [.structVal "Point" [("x", px), ("y", py)]] methodSumFunc (.i32 a)
      hargs hfind hcall'
    have hargs2 : lookupArgs
        (envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
          "s" (.i32 a)) ["p"] =
        some [.structVal "Point" [("x", px), ("y", py)]] := by
      simp [lookupArgs,
        envExtend_miss _ "p" "s" (.i32 a) (by decide), hp]
    have hstep2 := evalProgStmt_callRet_ok [methodSumFunc] F "s"
      "_ZNK5Point3sumEv" ["p"]
      (envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
        "s" (.i32 a))
      [.structVal "Point" [("x", px), ("y", py)]] methodSumFunc (.i32 a)
      hargs2 hfind hcall'
    have hvar : evalExpr (.var "s")
        (envExtend (envExtend
          [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
          "s" (.i32 a)) = .ok (.i32 a) :=
      evalExpr_var_hit _ _ _ (envExtend_hit _ _ _)
    have hadd : evalExpr (.add (.var "s") (.var "s"))
        (envExtend (envExtend
          [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
          "s" (.i32 a)) = (checkedAddI32 a a).map .i32 :=
      evalExpr_add_i32s _ _ _ _ _ hvar hvar
    cases h2 : checkedAddI32 a a with
    | error e =>
      have hadd' : evalExpr (.add (.var "s") (.var "s"))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .error e := by
        rw [hadd, h2]
        exact i32_map_error e
      have hret : evalProgStmt [methodSumFunc] F
          (.return_ (.add (.var "s") (.var "s")))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .error e := by
        simp only [evalProgStmt]
        exact evalStmtFuel_return_err _ _ _ _ hadd'
      simp only [evalProgFunc, hbind, hbody]
      rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep1,
        evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep2, hret]
      simp [twiceSumFwd, h1, h2, i32_map_error]
    | ok r =>
      have hadd' : evalExpr (.add (.var "s") (.var "s"))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .ok (.i32 r) := by
        rw [hadd, h2]
        exact i32_map_ok r
      have hret : evalProgStmt [methodSumFunc] F
          (.return_ (.add (.var "s") (.var "s")))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) =
          .ok (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a), .returned (.i32 r)) :=
        evalProgStmt_return [methodSumFunc] F _ _ _ hadd'
      simp only [evalProgFunc, hbind, hbody]
      rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep1,
        evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep2, hret]
      simp [twiceSumFwd, h1, h2, i32_map_ok]

/-- Canonical CoreIR for the Pair2 spelling of `twice_sum`
    (Step 3.8 twin): two calls into the twin leaf. -/
def pair2TwiceSumFunc : Func :=
  ⟨"_Z11pair2_twiceRK5Pair2",
   [{ name := "p", ty := .struct "Point" [.i 32, .i 32], role := .owned }],
   .i 32,
   .seq (.callRet "s" "_ZNK5Pair23sumEv" ["p"])
        (.seq (.callRet "s" "_ZNK5Pair23sumEv" ["p"])
              (.return_ (.add (.var "s") (.var "s"))))⟩

/-- `emit_correct` for the twin (Step 3.8): same proof with
    the twin callee name. -/
theorem evalProgFunc_pair2TwiceSum (F : Nat) (px py : BitVec 32) :
    evalProgFunc [pair2MethodSumFunc] F pair2TwiceSumFunc
      [.structVal "Point" [("x", px), ("y", py)]] =
      twiceSumFwd px py := by
  have hbind : bindArgs pair2TwiceSumFunc.args
      [.structVal "Point" [("x", px), ("y", py)]] =
      some [("p", .structVal "Point" [("x", px), ("y", py)])] := rfl
  have hbody : pair2TwiceSumFunc.body =
      .seq (.callRet "s" "_ZNK5Pair23sumEv" ["p"])
           (.seq (.callRet "s" "_ZNK5Pair23sumEv" ["p"])
                 (.return_ (.add (.var "s") (.var "s")))) := rfl
  have hp := envLookup_pointSumRef_p px py
  have hfind : findFunc [pair2MethodSumFunc] "_ZNK5Pair23sumEv" =
      some pair2MethodSumFunc :=
    findFunc_hit pair2MethodSumFunc []
  have hargs : lookupArgs [("p", .structVal "Point" [("x", px), ("y", py)])]
      ["p"] = some [.structVal "Point" [("x", px), ("y", py)]] := by
    simp [lookupArgs, hp]
  have hcall := evalFuncFuel_pair2MethodSum F px py
  cases h1 : checkedAddI32 px py with
  | error e =>
    have hsum : methodSumFwd px py = .error e := by
      show Value.i32 <$> checkedAddI32 px py = .error e
      rw [h1]
      exact i32_map_error e
    have hcall' : evalFuncFuel F pair2MethodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .error e := by
      rw [hcall, hsum]
    have hstep := evalProgStmt_callRet_err [pair2MethodSumFunc] F "s"
      "_ZNK5Pair23sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      [.structVal "Point" [("x", px), ("y", py)]] pair2MethodSumFunc e hargs
      hfind hcall'
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_err _ _ _ _ _ _ hstep]
    simp [twiceSumFwd, h1]
  | ok a =>
    have hsum : methodSumFwd px py = .ok (.i32 a) := by
      show Value.i32 <$> checkedAddI32 px py = .ok (.i32 a)
      rw [h1]
      exact i32_map_ok a
    have hcall' : evalFuncFuel F pair2MethodSumFunc
        [.structVal "Point" [("x", px), ("y", py)]] = .ok (.i32 a) := by
      rw [hcall, hsum]
    have hstep1 := evalProgStmt_callRet_ok [pair2MethodSumFunc] F "s"
      "_ZNK5Pair23sumEv" ["p"]
      [("p", .structVal "Point" [("x", px), ("y", py)])]
      [.structVal "Point" [("x", px), ("y", py)]] pair2MethodSumFunc (.i32 a)
      hargs hfind hcall'
    have hargs2 : lookupArgs
        (envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
          "s" (.i32 a)) ["p"] =
        some [.structVal "Point" [("x", px), ("y", py)]] := by
      simp [lookupArgs,
        envExtend_miss _ "p" "s" (.i32 a) (by decide), hp]
    have hstep2 := evalProgStmt_callRet_ok [pair2MethodSumFunc] F "s"
      "_ZNK5Pair23sumEv" ["p"]
      (envExtend [("p", .structVal "Point" [("x", px), ("y", py)])]
        "s" (.i32 a))
      [.structVal "Point" [("x", px), ("y", py)]] pair2MethodSumFunc (.i32 a)
      hargs2 hfind hcall'
    have hvar : evalExpr (.var "s")
        (envExtend (envExtend
          [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
          "s" (.i32 a)) = .ok (.i32 a) :=
      evalExpr_var_hit _ _ _ (envExtend_hit _ _ _)
    have hadd : evalExpr (.add (.var "s") (.var "s"))
        (envExtend (envExtend
          [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
          "s" (.i32 a)) = (checkedAddI32 a a).map .i32 :=
      evalExpr_add_i32s _ _ _ _ _ hvar hvar
    cases h2 : checkedAddI32 a a with
    | error e =>
      have hadd' : evalExpr (.add (.var "s") (.var "s"))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .error e := by
        rw [hadd, h2]
        exact i32_map_error e
      have hret : evalProgStmt [pair2MethodSumFunc] F
          (.return_ (.add (.var "s") (.var "s")))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .error e := by
        simp only [evalProgStmt]
        exact evalStmtFuel_return_err _ _ _ _ hadd'
      simp only [evalProgFunc, hbind, hbody]
      rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep1,
        evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep2, hret]
      simp [twiceSumFwd, h1, h2, i32_map_error]
    | ok r =>
      have hadd' : evalExpr (.add (.var "s") (.var "s"))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) = .ok (.i32 r) := by
        rw [hadd, h2]
        exact i32_map_ok r
      have hret : evalProgStmt [pair2MethodSumFunc] F
          (.return_ (.add (.var "s") (.var "s")))
          (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a)) =
          .ok (envExtend (envExtend
            [("p", .structVal "Point" [("x", px), ("y", py)])] "s" (.i32 a))
            "s" (.i32 a), .returned (.i32 r)) :=
        evalProgStmt_return [pair2MethodSumFunc] F _ _ _ hadd'
      simp only [evalProgFunc, hbind, hbody]
      rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep1,
        evalProgStmt_seq_fallthrough _ _ _ _ _ _ hstep2, hret]
      simp [twiceSumFwd, h1, h2, i32_map_ok]

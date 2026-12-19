/-
Circe.Emit.DelegateConst — Step 5.4: default-argument
delegation (`bump(a)` where `bump(a, d = 1)`): a
one-parameter caller delegating to an add leaf with one
parameter and one materialized constant. CIRGen spells
the default as a call-site `cir.const`, so this is the
delegation shape with a let-bound constant argument.
Admission is scheme-level (any callee name) gated by the
module add-leaf check in `Lower.lowerModuleOf`, exactly
like the two-operand delegation family.
-/
import Circe.Emit.Calls

/-- Canonical CoreIR for `tests/cpp/defarg.cpp:use_bump`
    (`bump(a)` with default `d = 1` materialized). -/
def delegateConstFunc : Func :=
  ⟨"_Z8use_bumpi",
   [{ name := "a", ty := .i 32, role := .owned }],
   .i 32,
   .seq (.let_ "t" (.i 32) (.lit (.i32 1)))
        (.seq (.callRet "s" "_Z4bumpii" ["a", "t"])
              (.return_ (.var "s")))⟩

/-- Value-level forward for the const delegation: add the
    materialized constant (pinned `1` by the matcher). -/
def delegateConstFwd (a : BitVec 32) : Result Value :=
  addFwd a 1

theorem delegateConstFwd_is_call (a : BitVec 32) :
    delegateConstFwd a = addFwd a 1 := rfl

/-- Env facts for the const-delegation caller env. -/
theorem envLookup_delegateConst_a (a : BitVec 32) :
    envLookup [("a", .i32 a)] "a" = some (.i32 a) := by
  simp [envLookup]

/-- `emit_correct` for the const delegation: program
    evaluation over the renamed `add` leaf agrees with the
    delegating forward (mirror of `evalProgFunc_useAdd`
    with the let-bound constant step). -/
theorem evalProgFunc_delegateConst (F : Nat) (a : BitVec 32) :
    evalProgFunc [{ addFunc with name := "_Z4bumpii" }] F
      delegateConstFunc [.i32 a] = delegateConstFwd a := by
  have hbind : bindArgs delegateConstFunc.args [.i32 a] =
      some [("a", .i32 a)] := rfl
  have hbody : delegateConstFunc.body =
      .seq (.let_ "t" (.i 32) (.lit (.i32 1)))
           (.seq (.callRet "s" "_Z4bumpii" ["a", "t"])
                 (.return_ (.var "s"))) := rfl
  have ha := envLookup_delegateConst_a a
  have hfind : findFunc [{ addFunc with name := "_Z4bumpii" }]
      "_Z4bumpii" =
      some { addFunc with name := "_Z4bumpii" } :=
    findFunc_hit { addFunc with name := "_Z4bumpii" } []
  have hlet : evalProgStmt [{ addFunc with name := "_Z4bumpii" }] F
      (.let_ "t" (.i 32) (.lit (.i32 1))) [("a", .i32 a)] =
      .ok (envExtend [("a", .i32 a)] "t" (.i32 1), .fellThrough) := by
    have h := evalStmtFuel_let_ F "t" (.i 32) (.lit (.i32 1))
      [("a", .i32 a)] (.i32 1) (by simp [evalExpr, litVal])
    simpa [evalProgStmt] using h
  have hargs : lookupArgs (envExtend [("a", .i32 a)] "t" (.i32 1))
      ["a", "t"] = some [.i32 a, .i32 1] := by
    simp [lookupArgs, envExtend, envLookup,
      show ("a" : String) ≠ "t" by decide,
      show ("t" : String) ≠ "a" by decide]
  have hcall := evalFuncFuel_addAt F "_Z4bumpii" a 1
  cases hadd : addFwd a 1 with
  | error e =>
    have hstep : evalProgStmt [{ addFunc with name := "_Z4bumpii" }]
        F (.seq (.callRet "s" "_Z4bumpii" ["a", "t"])
          (.return_ (.var "s")))
        (envExtend [("a", .i32 a)] "t" (.i32 1)) = .error e := by
      have hcall' : evalFuncFuel F
          { addFunc with name := "_Z4bumpii" }
          [.i32 a, .i32 1] = .error e := by
        rw [hcall, hadd]
      have hcallstep := evalProgStmt_callRet_err
        [{ addFunc with name := "_Z4bumpii" }] F "s" "_Z4bumpii"
        ["a", "t"] (envExtend [("a", .i32 a)] "t" (.i32 1))
        [.i32 a, .i32 1] { addFunc with name := "_Z4bumpii" } e
        hargs hfind hcall'
      exact evalProgStmt_seq_err _ _ _ _ _ _ hcallstep
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hlet, hstep]
    unfold delegateConstFwd
    rw [hadd]
  | ok v =>
    have hstep : evalProgStmt [{ addFunc with name := "_Z4bumpii" }]
        F (.seq (.callRet "s" "_Z4bumpii" ["a", "t"])
          (.return_ (.var "s")))
        (envExtend [("a", .i32 a)] "t" (.i32 1)) =
        .ok (envExtend (envExtend [("a", .i32 a)] "t" (.i32 1))
          "s" v, .returned v) := by
      have hcall' : evalFuncFuel F
          { addFunc with name := "_Z4bumpii" }
          [.i32 a, .i32 1] = .ok v := by
        rw [hcall, hadd]
      have hcallstep := evalProgStmt_callRet_ok
        [{ addFunc with name := "_Z4bumpii" }] F "s" "_Z4bumpii"
        ["a", "t"] (envExtend [("a", .i32 a)] "t" (.i32 1))
        [.i32 a, .i32 1] { addFunc with name := "_Z4bumpii" } v
        hargs hfind hcall'
      have hret : evalProgStmt [{ addFunc with name := "_Z4bumpii" }]
          F (.return_ (.var "s"))
          (envExtend (envExtend [("a", .i32 a)] "t" (.i32 1)) "s" v) =
          .ok (envExtend (envExtend [("a", .i32 a)] "t" (.i32 1))
            "s" v, .returned v) :=
        by
        cases F <;>
          simp [evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
            evalExpr, envExtend, envLookup,
            show ("s" : String) ≠ "t" by decide,
            show ("s" : String) ≠ "a" by decide]
      rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hcallstep, hret]
    simp only [evalProgFunc, hbind, hbody]
    rw [evalProgStmt_seq_fallthrough _ _ _ _ _ _ hlet, hstep]
    unfold delegateConstFwd
    rw [hadd]

/-
Circe.Emit.Gcd — `gcd`: tail-recursive signed gcd via `%`
(Phase 2.6b). The self-call is a `callProg` (fuel steps down at
each call — the `vec_quicksort` precedent), so correctness is
stated at program level against the fuel-recursive forward
`gcdFuel`. Corpus: `tests/c/gcd.c` → `tests/cir/gcd.cir`
(`b == 0 ? a : gcd(b, a % b)`).
-/
import Circe.Emit.Fragment

/-- Canonical CoreIR for `tests/c/gcd.c`. -/
def gcdFunc : Func :=
  ⟨"gcd",
   [{ name := "a", ty := .i 32, role := .owned },
    { name := "b", ty := .i 32, role := .owned }],
   .i 32,
   .if_ (.ueq (.var "b") (.lit (.i32 0#32))) (.return_ (.var "a"))
     (.seq (.let_ "t" (.i 32) (.srem (.var "a") (.var "b")))
           (.seq (.callProg "s" "gcd" ["b", "t"])
                 (.return_ (.var "s"))))⟩

/-- The one-function program the self-call dispatches against. -/
def gcdProg : Prog := [gcdFunc]

/-- Fuel-recursive forward function (cf. rendered `gcd_fwd`):
    mirrors `evalProgFunc` fuel accounting exactly — zero fuel
    still answers `b == 0` and still surfaces a remainder error
    before running out of call fuel. -/
def gcdFuel : Nat → BitVec 32 → BitVec 32 → Result Value
  | 0, a, b =>
    if b == 0#32 then .ok (.i32 a)
    else match checkedRemI32 a b with
      | .error e => .error e
      | .ok _ => .error .AssertFail
  | f + 1, a, b =>
    if b == 0#32 then .ok (.i32 a)
    else match checkedRemI32 a b with
      | .error e => .error e
      | .ok r => gcdFuel f b r

/-- Verified forward function for `gcd` (cf. rendered `gcd_fwd`):
    the fuel-recursive model at the default fuel, delivered as a
    bare word. -/
def gcdFwd (a b : BitVec 32) : Result (BitVec 32) :=
  match gcdFuel EVAL_FUEL a b with
  | .ok (.i32 r) => .ok r
  | .ok _ => .error .AssertFail
  | .error e => .error e

/-- Emitter correctness, `gcd` (program level, any fuel): the
    self-call steps fuel exactly like the forward recursion. -/
theorem evalProgFunc_gcd (F : Nat) (a b : BitVec 32) :
    evalProgFunc gcdProg F gcdFunc [.i32 a, .i32 b] = gcdFuel F a b := by
  induction F generalizing a b with
  | zero =>
    have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" =
        some (.i32 b) := by
      simp [envLookup, show ("b" : String) ≠ "a" by decide]
    have hba : envLookup [("a", .i32 a), ("b", .i32 b)] "a" =
        some (.i32 a) := by simp [envLookup]
    by_cases hb : b == 0#32
    · simp [evalProgFunc, gcdProg, gcdFunc, gcdFuel, bindArgs,
        evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
        evalExpr, litVal, hbb, hba, hb]
    · have hfind : findFunc gcdProg "gcd" = some gcdFunc := rfl
      cases hrem : checkedRemI32 a b with
      | error e =>
        simp [evalProgFunc, gcdProg, gcdFunc, gcdFuel, bindArgs,
          evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
          evalExpr, litVal, hbb, hba, hb, hrem, hfind, Except.map]
      | ok r =>
        have ht : envLookup
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r)) "t" =
            some (.i32 r) := by simp [envLookup, envExtend]
        have hb2 : envLookup
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r)) "b" =
            some (.i32 b) := by
          simp [envLookup, envExtend, show ("b" : String) ≠ "t" by decide,
            show ("b" : String) ≠ "a" by decide]
        have hargs : lookupArgs
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r))
            ["b", "t"] = some [.i32 b, .i32 r] := by
          simp [lookupArgs, ht, hb2]
        simp [evalProgFunc, gcdProg, gcdFunc, gcdFuel, bindArgs,
          evalProgStmt, evalStmtFuel, evalStmtZero, evalStmtWith,
          evalExpr, litVal, hbb, hba, hb, hrem, hfind, Except.map, hargs,
          findFunc]
  | succ F ih =>
    have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" =
        some (.i32 b) := by
      simp [envLookup, show ("b" : String) ≠ "a" by decide]
    have hba : envLookup [("a", .i32 a), ("b", .i32 b)] "a" =
        some (.i32 a) := by simp [envLookup]
    have hfind : findFunc gcdProg "gcd" = some gcdFunc := rfl
    by_cases hb : b == 0#32
    · simp [evalProgFunc, gcdProg, gcdFunc, gcdFuel, bindArgs,
        evalProgStmt, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
        evalExpr, litVal, hbb, hba, hb]
    · cases hrem : checkedRemI32 a b with
      | error e =>
        simp [evalProgFunc, gcdProg, gcdFunc, gcdFuel, bindArgs,
          evalProgStmt, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
          evalExpr, litVal, hbb, hba, hb, hrem, hfind, Except.map]
      | ok r =>
        have hIH := ih b r
        have ht : envLookup
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r)) "t" =
            some (.i32 r) := by simp [envLookup, envExtend]
        have hb2 : envLookup
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r)) "b" =
            some (.i32 b) := by
          simp [envLookup, envExtend, show ("b" : String) ≠ "t" by decide,
            show ("b" : String) ≠ "a" by decide]
        have hargs : lookupArgs
            (envExtend [("a", .i32 a), ("b", .i32 b)] "t" (.i32 r))
            ["b", "t"] = some [.i32 b, .i32 r] := by
          simp [lookupArgs, ht, hb2]
        have hbind : bindArgs gcdFunc.args [.i32 a, .i32 b] =
            some [("a", .i32 a), ("b", .i32 b)] := rfl
        have hbody : gcdFunc.body =
            .if_ (.ueq (.var "b") (.lit (.i32 0#32))) (.return_ (.var "a"))
              (.seq (.let_ "t" (.i 32) (.srem (.var "a") (.var "b")))
                    (.seq (.callProg "s" "gcd" ["b", "t"])
                          (.return_ (.var "s")))) := rfl
        cases hF : gcdFuel F b r with
        | ok ret =>
          have hs : envLookup
              (envExtend (envExtend [("a", .i32 a), ("b", .i32 b)] "t"
                (.i32 r)) "s" ret) "s" = some ret := by
            simp [envLookup, envExtend]
          simp [evalProgFunc, hbind, hbody, gcdFuel, hb, hrem, hF,
            evalProgStmt, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
            evalExpr, litVal, hbb, hba, ht, hb2, hargs, hfind, hIH,
            Except.map, hs]
        | error e =>
          simp [evalProgFunc, hbind, hbody, gcdFuel, hb, hrem, hF,
            evalProgStmt, evalStmtFuel, evalStmtSuccHandler, evalStmtWith,
            evalExpr, litVal, hbb, hba, ht, hb2, hargs, hfind, hIH,
            Except.map]

/-- Emitter correctness, `gcd`, at the default fuel. -/
theorem emit_correct_gcd (a b : BitVec 32) :
    evalProgFunc gcdProg EVAL_FUEL gcdFunc [.i32 a, .i32 b] =
      gcdFuel EVAL_FUEL a b :=
  evalProgFunc_gcd EVAL_FUEL a b

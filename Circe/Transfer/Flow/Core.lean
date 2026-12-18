/-
Circe.Transfer.Flow — M3c loop-free/flow/caller transfers plus N4a/N4c program transfers.
Over `Circe.Transfer.VecHeap`.
-/
/- Part: loop-free/bitwise transfers (split from `Circe.Transfer.Flow`, line budget;
`Circe.Transfer.Flow` re-exports this part). -/
import Circe.Transfer.VecHeap
import Circe.Emit.AddI8

/-! ## M3c loop-free transfers: `choose`, 64-bit widths, `cls`, `translate` -/

/-- Transfer for `choose` (any fuel): the body is a pure `if` over
    functionalized borrows, so memory is untouched and both sides
    select identically. -/
theorem memTransfer_choose (F : Nat) (b : Bool) (x y : BitVec 32)
    (_h : oracleNoalias chooseFunc [.b b, .i32 x, .i32 y]) :
    memEvalFuncFuel F chooseFunc [.b b, .i32 x, .i32 y] =
      evalFuncFuel F chooseFunc [.b b, .i32 x, .i32 y] := by
  have hbf : chooseFunc.args =
      [{ name := "b", ty := .bool, role := .owned },
       { name := "x", ty := .i 32, role := .mutBorrow 0 },
       { name := "y", ty := .i 32, role := .mutBorrow 0 }] := rfl
  have hbody : chooseFunc.body =
      .if_ (.var "b") (.return_ (.var "x")) (.return_ (.var "y")) := rfl
  have hb : bindMemArgs
      [{ name := "b", ty := .bool, role := .owned },
       { name := "x", ty := .i 32, role := .mutBorrow 0 },
       { name := "y", ty := .i 32, role := .mutBorrow 0 }]
      [.b b, .i32 x, .i32 y] emptyMem =
      some ([("b", .b b), ("x", .i32 x), ("y", .i32 y)], emptyMem, []) := rfl
  have hbb : envLookup [("b", .b b), ("x", .i32 x), ("y", .i32 y)] "b" =
      some (.b b) := by simp [envLookup]
  have hx : envLookup [("b", .b b), ("x", .i32 x), ("y", .i32 y)] "x" =
      some (.i32 x) := by
    simp [envLookup, show ("x" : String) ≠ "b" by decide]
  have hy : envLookup [("b", .b b), ("x", .i32 x), ("y", .i32 y)] "y" =
      some (.i32 y) := by
    simp [envLookup, show ("y" : String) ≠ "b" by decide,
      show ("y" : String) ≠ "x" by decide]
  cases b <;> cases F <;>
    simp [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb,
      memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith,
      memEvalExpr, evalExpr, hbb, hx, hy]

/-- Transfer for `add64` (any fuel): same pure shape as `add`, at width
    64 through `checkedAddI64`. -/
theorem memTransfer_add64 (F : Nat) (a b : BitVec 64)
    (_h : oracleNoalias add64Func [.i64 a, .i64 b]) :
    memEvalFuncFuel F add64Func [.i64 a, .i64 b] =
      evalFuncFuel F add64Func [.i64 a, .i64 b] := by
  have hbf : add64Func.args =
      [{ name := "a", ty := .i 64, role := .owned },
       { name := "b", ty := .i 64, role := .owned }] := rfl
  have hbody : add64Func.body =
      .return_ (.add (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 64, role := .owned },
       { name := "b", ty := .i 64, role := .owned }]
      [.i64 a, .i64 b] emptyMem =
      some ([("a", .i64 a), ("b", .i64 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .i64 a), ("b", .i64 b)] "a" =
      some (.i64 a) := by simp [envLookup]
  have hbb : envLookup [("a", .i64 a), ("b", .i64 b)] "b" =
      some (.i64 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedAddI64 a b <;> rfl)

/-- Transfer for `addu64` (any fuel): wrapping unsigned addition never
    fails, so both sides compute the sum directly. -/
theorem memTransfer_addu64 (F : Nat) (a b : BitVec 64)
    (_h : oracleNoalias addu64Func [.u64 a, .u64 b]) :
    memEvalFuncFuel F addu64Func [.u64 a, .u64 b] =
      evalFuncFuel F addu64Func [.u64 a, .u64 b] := by
  have hbf : addu64Func.args =
      [{ name := "a", ty := .u 64, role := .owned },
       { name := "b", ty := .u 64, role := .owned }] := rfl
  have hbody : addu64Func.body =
      .return_ (.uadd (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 64, role := .owned },
       { name := "b", ty := .u 64, role := .owned }]
      [.u64 a, .u64 b] emptyMem =
      some ([("a", .u64 a), ("b", .u64 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u64 a), ("b", .u64 b)] "a" =
      some (.u64 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u64 a), ("b", .u64 b)] "b" =
      some (.u64 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith,
      memEvalExpr, evalExpr, ha, hbb]

/-! ## N6a transfers: `neg`, `sdiv` -/

/-- Transfer for `neg` (any fuel): same pure shape as `add`, through
    `checkedNegI32`. -/
theorem memTransfer_neg (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias negFunc [.i32 x]) :
    memEvalFuncFuel F negFunc [.i32 x] =
      evalFuncFuel F negFunc [.i32 x] := by
  have hbf : negFunc.args =
      [{ name := "x", ty := .i 32, role := .owned }] := rfl
  have hbody : negFunc.body =
      .return_ (.neg (.var "x")) := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned }]
      [.i32 x] emptyMem =
      some ([("x", .i32 x)], emptyMem, []) := rfl
  have hx : envLookup [("x", .i32 x)] "x" =
      some (.i32 x) := by simp [envLookup]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      hx] <;>
    (cases h : checkedNegI32 x <;> rfl)

/-- Transfer for `sdiv` (any fuel): same pure shape as `add`, through
    `checkedDivI32` (zero divisor and `INT_MIN / -1` stay loud on both
    sides). -/
theorem memTransfer_sdiv (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias sdivFunc [.i32 a, .i32 b]) :
    memEvalFuncFuel F sdivFunc [.i32 a, .i32 b] =
      evalFuncFuel F sdivFunc [.i32 a, .i32 b] := by
  have hbf : sdivFunc.args =
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }] := rfl
  have hbody : sdivFunc.body =
      .return_ (.sdiv (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .i32 a), ("b", .i32 b)] "a" =
      some (.i32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" =
      some (.i32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedDivI32 a b <;> rfl)

/-- Transfer for `srem` (any fuel): same pure shape as `sdiv`,
    through `checkedRemI32`. -/
theorem memTransfer_srem (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias sremFunc [.i32 a, .i32 b]) :
    memEvalFuncFuel F sremFunc [.i32 a, .i32 b] =
      evalFuncFuel F sremFunc [.i32 a, .i32 b] := by
  have hbf : sremFunc.args =
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }] := rfl
  have hbody : sremFunc.body =
      .return_ (.srem (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .i32 a), ("b", .i32 b)] "a" =
      some (.i32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" =
      some (.i32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedRemI32 a b <;> rfl)

/-! ## K1 transfers: `xor_u32`, `and_u32`, `or_u32`, `shl_u32`, `shr_u32` -/


/-- Transfer for `add_i8` (any fuel): same pure shape as `sdiv`,
    through `checkedAddI32` + `wrapI8`. -/
theorem memTransfer_addI8 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias addI8Func [.i32 a, .i32 b]) :
    memEvalFuncFuel F addI8Func [.i32 a, .i32 b] =
      evalFuncFuel F addI8Func [.i32 a, .i32 b] := by
  have hbf : addI8Func.args =
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }] := rfl
  have hbody : addI8Func.body =
      .return_ (.i8wrap (.add (.var "a") (.var "b"))) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .i32 a), ("b", .i32 b)] "a" =
      some (.i32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" =
      some (.i32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedAddI32 a b <;> rfl)
/-- Transfer for `xor_u32` (any fuel): total pure shape. -/
theorem memTransfer_xorU32 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias xorU32Func [.u32 a, .u32 b]) :
    memEvalFuncFuel F xorU32Func [.u32 a, .u32 b] =
      evalFuncFuel F xorU32Func [.u32 a, .u32 b] := by
  have hbf : xorU32Func.args =
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }] := rfl
  have hbody : xorU32Func.body =
      .return_ (.bxor (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }]
      [.u32 a, .u32 b] emptyMem =
      some ([("a", .u32 a), ("b", .u32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u32 a), ("b", .u32 b)] "a" =
      some (.u32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u32 a), ("b", .u32 b)] "b" =
      some (.u32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb]

/-- Transfer for `and_u32` (any fuel): total pure shape. -/
theorem memTransfer_andU32 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias andU32Func [.u32 a, .u32 b]) :
    memEvalFuncFuel F andU32Func [.u32 a, .u32 b] =
      evalFuncFuel F andU32Func [.u32 a, .u32 b] := by
  have hbf : andU32Func.args =
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }] := rfl
  have hbody : andU32Func.body =
      .return_ (.band (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }]
      [.u32 a, .u32 b] emptyMem =
      some ([("a", .u32 a), ("b", .u32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u32 a), ("b", .u32 b)] "a" =
      some (.u32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u32 a), ("b", .u32 b)] "b" =
      some (.u32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb]

/-- Transfer for `or_u32` (any fuel): total pure shape. -/
theorem memTransfer_orU32 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias orU32Func [.u32 a, .u32 b]) :
    memEvalFuncFuel F orU32Func [.u32 a, .u32 b] =
      evalFuncFuel F orU32Func [.u32 a, .u32 b] := by
  have hbf : orU32Func.args =
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }] := rfl
  have hbody : orU32Func.body =
      .return_ (.bor (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }]
      [.u32 a, .u32 b] emptyMem =
      some ([("a", .u32 a), ("b", .u32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u32 a), ("b", .u32 b)] "a" =
      some (.u32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u32 a), ("b", .u32 b)] "b" =
      some (.u32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb]

/-- Transfer for `shl_u32` (any fuel): `OOB` amounts stay loud on both
    sides. -/
theorem memTransfer_shlU32 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias shlU32Func [.u32 a, .u32 b]) :
    memEvalFuncFuel F shlU32Func [.u32 a, .u32 b] =
      evalFuncFuel F shlU32Func [.u32 a, .u32 b] := by
  have hbf : shlU32Func.args =
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }] := rfl
  have hbody : shlU32Func.body =
      .return_ (.bshl (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }]
      [.u32 a, .u32 b] emptyMem =
      some ([("a", .u32 a), ("b", .u32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u32 a), ("b", .u32 b)] "a" =
      some (.u32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u32 a), ("b", .u32 b)] "b" =
      some (.u32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedShiftU32 a b (· <<< ·) <;> rfl)

/-- Transfer for `shr_u32` (any fuel): `OOB` amounts stay loud on both
    sides. -/
theorem memTransfer_shrU32 (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias shrU32Func [.u32 a, .u32 b]) :
    memEvalFuncFuel F shrU32Func [.u32 a, .u32 b] =
      evalFuncFuel F shrU32Func [.u32 a, .u32 b] := by
  have hbf : shrU32Func.args =
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }] := rfl
  have hbody : shrU32Func.body =
      .return_ (.bshr (.var "a") (.var "b")) := rfl
  have hb : bindMemArgs
      [{ name := "a", ty := .u 32, role := .owned },
       { name := "b", ty := .u 32, role := .owned }]
      [.u32 a, .u32 b] emptyMem =
      some ([("a", .u32 a), ("b", .u32 b)], emptyMem, []) := rfl
  have ha : envLookup [("a", .u32 a), ("b", .u32 b)] "a" =
      some (.u32 a) := by simp [envLookup]
  have hbb : envLookup [("a", .u32 a), ("b", .u32 b)] "b" =
      some (.u32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedShiftU32 a b (· >>> ·) <;> rfl)

/-- Transfer for `cls` (any fuel): the switch-as-if-chain is pure, so
    memory is untouched and both sides classify identically. -/
theorem memTransfer_cls (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias clsFunc [.u32 x]) :
    memEvalFuncFuel F clsFunc [.u32 x] =
      evalFuncFuel F clsFunc [.u32 x] := by
  have hbf : clsFunc.args =
      [{ name := "x", ty := .u 32, role := .owned }] := rfl
  have hbody : clsFunc.body =
      .if_ (.ueq (.var "x") (.lit (.u32 0)))
        (.return_ (.lit (.u32 10)))
        (.if_ (.ueq (.var "x") (.lit (.u32 1)))
          (.return_ (.lit (.u32 20)))
          (.return_ (.lit (.u32 30)))) := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .u 32, role := .owned }]
      [.u32 x] emptyMem =
      some ([("x", .u32 x)], emptyMem, []) := rfl
  have hx : envLookup [("x", .u32 x)] "x" = some (.u32 x) := by
    simp [envLookup]
  by_cases h0 : x = 0
  · subst h0
    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        evalStmtFuel, evalStmtZero, evalStmtWith,
        memEvalExpr, evalExpr, litVal, envLookup]
  · have h0' : x ≠ 0#32 := h0
    by_cases h1 : x = 1
    · subst h1
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup]
    · have h1' : x ≠ 1#32 := h1
      have e0 : (x == 0#32) = false := by simp [h0']
      have e1 : (x == 1#32) = false := by simp [h1']
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, e0, e1]

/-- Transfer for `cls_fall` (any fuel): the switch-as-if-chain is pure,
    so memory is untouched and both sides classify identically. -/
theorem memTransfer_clsFall (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias clsFallFunc [.u32 x]) :
    memEvalFuncFuel F clsFallFunc [.u32 x] =
      evalFuncFuel F clsFallFunc [.u32 x] := by
  have hbf : clsFallFunc.args =
      [{ name := "x", ty := .u 32, role := .owned }] := rfl
  have hbody : clsFallFunc.body =
      .if_ (.ueq (.var "x") (.lit (.u32 0)))
        (.return_ (.lit (.u32 10)))
        (.if_ (.ueq (.var "x") (.lit (.u32 1)))
          (.return_ (.lit (.u32 10)))
          (.return_ (.lit (.u32 30)))) := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .u 32, role := .owned }]
      [.u32 x] emptyMem =
      some ([("x", .u32 x)], emptyMem, []) := rfl
  have hx : envLookup [("x", .u32 x)] "x" = some (.u32 x) := by
    simp [envLookup]
  by_cases h0 : x = 0
  · subst h0
    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        evalStmtFuel, evalStmtZero, evalStmtWith,
        memEvalExpr, evalExpr, litVal, envLookup]
  · have h0' : x ≠ 0#32 := h0
    by_cases h1 : x = 1
    · subst h1
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup]
    · have h1' : x ≠ 1#32 := h1
      have e0 : (x == 0#32) = false := by simp [h0']
      have e1 : (x == 1#32) = false := by simp [h1']
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, e0, e1]

/-- Transfer for `cls_dense` (any fuel): the 8-deep if-chain is pure,
    so memory is untouched and both sides classify identically. -/
theorem memTransfer_clsDense (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias clsDenseFunc [.u32 x]) :
    memEvalFuncFuel F clsDenseFunc [.u32 x] =
      evalFuncFuel F clsDenseFunc [.u32 x] := by
  have hbf : clsDenseFunc.args =
      [{ name := "x", ty := .u 32, role := .owned }] := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .u 32, role := .owned }]
      [.u32 x] emptyMem =
      some ([("x", .u32 x)], emptyMem, []) := rfl
  have hx : envLookup [("x", .u32 x)] "x" = some (.u32 x) := by
    simp [envLookup]
  have U : ∀ (F : Nat),
      memEvalFuncFuel F clsDenseFunc [.u32 x] =
        evalFuncFuel F clsDenseFunc [.u32 x] := by
    intro F
    by_cases h0 : x = 0
    · subst h0
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
        clsDenseFunc]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup]
    · have h0' : x ≠ 0#32 := h0
      have e0 : (x == 0#32) = false := by simp [h0']
      by_cases h1 : x = 1
      · subst h1
        simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
          clsDenseFunc]
        cases F <;>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
            evalStmtFuel, evalStmtZero, evalStmtWith,
            memEvalExpr, evalExpr, litVal, envLookup, e0]
      · have h1' : x ≠ 1#32 := h1
        have e1 : (x == 1#32) = false := by simp [h1']
        by_cases h2 : x = 2
        · subst h2
          simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
            clsDenseFunc]
          cases F <;>
            simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
              evalStmtFuel, evalStmtZero, evalStmtWith,
              memEvalExpr, evalExpr, litVal, envLookup, e0, e1]
        · have h2' : x ≠ 2#32 := h2
          have e2 : (x == 2#32) = false := by simp [h2']
          by_cases h3 : x = 3
          · subst h3
            simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
              clsDenseFunc]
            cases F <;>
              simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                evalStmtFuel, evalStmtZero, evalStmtWith,
                memEvalExpr, evalExpr, litVal, envLookup, e0, e1, e2]
          · have h3' : x ≠ 3#32 := h3
            have e3 : (x == 3#32) = false := by simp [h3']
            by_cases h4 : x = 4
            · subst h4
              simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
                clsDenseFunc]
              cases F <;>
                simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                  evalStmtFuel, evalStmtZero, evalStmtWith,
                  memEvalExpr, evalExpr, litVal, envLookup, e0, e1, e2, e3]
            · have h4' : x ≠ 4#32 := h4
              have e4 : (x == 4#32) = false := by simp [h4']
              by_cases h5 : x = 5
              · subst h5
                simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
                  clsDenseFunc]
                cases F <;>
                  simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                    evalStmtFuel, evalStmtZero, evalStmtWith,
                    memEvalExpr, evalExpr, litVal, envLookup,
                    e0, e1, e2, e3, e4]
              · have h5' : x ≠ 5#32 := h5
                have e5 : (x == 5#32) = false := by simp [h5']
                by_cases h6 : x = 6
                · subst h6
                  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
                    clsDenseFunc]
                  cases F <;>
                    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                      evalStmtFuel, evalStmtZero, evalStmtWith,
                      memEvalExpr, evalExpr, litVal, envLookup,
                      e0, e1, e2, e3, e4, e5]
                · have h6' : x ≠ 6#32 := h6
                  have e6 : (x == 6#32) = false := by simp [h6']
                  by_cases h7 : x = 7
                  · subst h7
                    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
                      clsDenseFunc]
                    cases F <;>
                      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                        evalStmtFuel, evalStmtZero, evalStmtWith,
                        memEvalExpr, evalExpr, litVal, envLookup,
                        e0, e1, e2, e3, e4, e5, e6]
                  · have h7' : x ≠ 7#32 := h7
                    have e7 : (x == 7#32) = false := by simp [h7']
                    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hb,
                      clsDenseFunc]
                    cases F <;>
                      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
                        evalStmtFuel, evalStmtZero, evalStmtWith,
                        memEvalExpr, evalExpr, litVal, envLookup,
                        e0, e1, e2, e3, e4, e5, e6, e7]
  exact U F

/-- Transfer for `cls_break` (any fuel): guarded assigns over a local
    are pure, so memory is untouched and both sides classify
    identically. -/
theorem memTransfer_clsBreak (F : Nat) (x : BitVec 32)
    (_h : oracleNoalias clsBreakFunc [.u32 x]) :
    memEvalFuncFuel F clsBreakFunc [.u32 x] =
      evalFuncFuel F clsBreakFunc [.u32 x] := by
  have hbf : clsBreakFunc.args =
      [{ name := "x", ty := .u 32, role := .owned }] := rfl
  have hbody : clsBreakFunc.body =
      .seq (.let_ "r" (.u 32) (.lit (.u32 99)))
      (.seq (.if_ (.ueq (.var "x") (.lit (.u32 0)))
               (.assign "r" (.lit (.u32 10)))
               .skip)
      (.seq (.if_ (.ueq (.var "x") (.lit (.u32 1)))
               (.assign "r" (.lit (.u32 20)))
               .skip)
            (.return_ (.var "r")))) := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .u 32, role := .owned }]
      [.u32 x] emptyMem =
      some ([("x", .u32 x)], emptyMem, []) := rfl
  have hx : envLookup [("x", .u32 x)] "x" = some (.u32 x) := by
    simp [envLookup]
  have hxr : ("x" : String) ≠ "r" := by decide
  by_cases h0 : x = 0
  · subst h0
    have hupd : envUpdate [("r", .u32 99#32), ("x", .u32 0#32)]
        "r" (.u32 10#32) =
        some [(("r", .u32 10#32)), ("x", .u32 0#32)] :=
      envUpdate_hit _ _ _ _
    have hlk : envLookup [(("r", .u32 10#32)), ("x", .u32 0#32)] "x" =
        some (.u32 0#32) := by simp [envLookup, hxr]
    have g01 : (0#32 == 1#32) = false := by decide
    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        evalStmtFuel, evalStmtZero, evalStmtWith,
        memEvalExpr, evalExpr, litVal, envLookup, envExtend,
        hupd, hlk, g01]
  · have h0' : x ≠ 0#32 := h0
    have e0 : (x == 0#32) = false := by simp [h0']
    by_cases h1 : x = 1
    · subst h1
      have hupd : envUpdate [("r", .u32 99#32), ("x", .u32 1#32)]
          "r" (.u32 20#32) =
          some [(("r", .u32 20#32)), ("x", .u32 1#32)] :=
        envUpdate_hit _ _ _ _
      have hlk : envLookup [(("r", .u32 20#32)), ("x", .u32 1#32)] "x" =
          some (.u32 1#32) := by simp [envLookup, hxr]
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, envExtend, e0,
          hupd, hlk]
    · have h1' : x ≠ 1#32 := h1
      have e1 : (x == 1#32) = false := by simp [h1']
      have hlk : envLookup [(("r", .u32 99#32)), ("x", .u32 x)] "x" =
          some (.u32 x) := by simp [envLookup, hxr]
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, envExtend, e0, e1,
          hlk]

/-- Transfer for `cls_add` (any fuel): the `uadd` if-chain is pure,
    so memory is untouched and both sides classify identically. -/
theorem memTransfer_clsAdd (F : Nat) (x y : BitVec 32)
    (_h : oracleNoalias clsAddFunc [.u32 x, .u32 y]) :
    memEvalFuncFuel F clsAddFunc [.u32 x, .u32 y] =
      evalFuncFuel F clsAddFunc [.u32 x, .u32 y] := by
  have hbf : clsAddFunc.args =
      [{ name := "x", ty := .u 32, role := .owned },
       { name := "y", ty := .u 32, role := .owned }] := rfl
  have hbody : clsAddFunc.body =
      .if_ (.ueq (.var "x") (.lit (.u32 0)))
        (.return_ (.uadd (.var "y") (.lit (.u32 1))))
        (.if_ (.ueq (.var "x") (.lit (.u32 1)))
          (.return_ (.uadd (.var "y") (.lit (.u32 2))))
          (.return_ (.var "y"))) := rfl
  have hb : bindMemArgs
      [{ name := "x", ty := .u 32, role := .owned },
       { name := "y", ty := .u 32, role := .owned }]
      [.u32 x, .u32 y] emptyMem =
      some ([("x", .u32 x), ("y", .u32 y)], emptyMem, []) := rfl
  have hx : envLookup [("x", .u32 x), ("y", .u32 y)] "x" =
      some (.u32 x) := envExtend_hit _ _ _
  have hyx : ("y" : String) ≠ "x" := by decide
  have hy : envLookup [("x", .u32 x), ("y", .u32 y)] "y" =
      some (.u32 y) := by simp [envLookup, hyx]
  by_cases h0 : x = 0
  · subst h0
    simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
    cases F <;>
      simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
        evalStmtFuel, evalStmtZero, evalStmtWith,
        memEvalExpr, evalExpr, litVal, envLookup, hy]
  · have h0' : x ≠ 0#32 := h0
    have e0 : (x == 0#32) = false := by simp [h0']
    by_cases h1 : x = 1
    · subst h1
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, hy, e0]
    · have h1' : x ≠ 1#32 := h1
      have e1 : (x == 1#32) = false := by simp [h1']
      simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
          evalStmtFuel, evalStmtZero, evalStmtWith,
          memEvalExpr, evalExpr, litVal, envLookup, hy, e0, e1]

/-- Transfer for `translate` (any fuel): field projection + checked
    adds + struct construction are all pure (the struct crosses by
    value), so memory rides alongside untouched. The `Eval` side reuses
    `evalFuncFuel_translate` + the `translateFwd` bridges; the memory
    side computes directly. -/
theorem memTransfer_translate (F : Nat) (px py dx dy : BitVec 32)
    (_h : oracleNoalias translateFunc
      [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy]) :
    memEvalFuncFuel F translateFunc
      [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
      evalFuncFuel F translateFunc
        [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] := by
  have hbf : translateFunc.args =
      [{ name := "p", ty := .struct "Point" [.i 32, .i 32], role := .owned },
       { name := "dx", ty := .i 32, role := .owned },
       { name := "dy", ty := .i 32, role := .owned }] := rfl
  have hb : bindMemArgs
      [{ name := "p", ty := .struct "Point" [.i 32, .i 32], role := .owned },
       { name := "dx", ty := .i 32, role := .owned },
       { name := "dy", ty := .i 32, role := .owned }]
      [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy]
      emptyMem =
      some ([("p", .structVal "Point" [("x", px), ("y", py)]),
        ("dx", .i32 dx), ("dy", .i32 dy)], emptyMem, []) := rfl
  have hbody : translateFunc.body =
      .seq (.let_ "qx" (.i 32) (.add (.fget "p" "x") (.var "dx")))
      (.seq (.let_ "qy" (.i 32) (.add (.fget "p" "y") (.var "dy")))
            (.return_ (.pmk (.var "qx") (.var "qy")))) := rfl
  have hp : envLookup [("p", .structVal "Point" [("x", px), ("y", py)]),
      ("dx", .i32 dx), ("dy", .i32 dy)] "p" =
      some (.structVal "Point" [("x", px), ("y", py)]) := by
    simp [envLookup]
  have hdx : envLookup [("p", .structVal "Point" [("x", px), ("y", py)]),
      ("dx", .i32 dx), ("dy", .i32 dy)] "dx" = some (.i32 dx) := by
    simp [envLookup, show ("dx" : String) ≠ "p" by decide]
  have hdy : envLookup [("p", .structVal "Point" [("x", px), ("y", py)]),
      ("dx", .i32 dx), ("dy", .i32 dy)] "dy" = some (.i32 dy) := by
    simp [envLookup, show ("dy" : String) ≠ "p" by decide,
      show ("dy" : String) ≠ "dx" by decide]
  have hfx : fieldLookup [("x", px), ("y", py)] "x" = some px :=
    fieldLookup_translate_x px py
  have hfy : fieldLookup [("x", px), ("y", py)] "y" = some py :=
    fieldLookup_translate_y px py
  have haddx : memEvalExpr (.add (.fget "p" "x") (.var "dx"))
      [("p", .structVal "Point" [("x", px), ("y", py)]),
        ("dx", .i32 dx), ("dy", .i32 dy)] emptyMem [] =
      (checkedAddI32 px dx).map .i32 :=
    memEvalExpr_add_fget_var _ _ _ _ _ _ _ _ _ _ hp hfx hdx
  cases hx : checkedAddI32 px dx with
  | error e =>
    have haddx' : memEvalExpr (.add (.fget "p" "x") (.var "dx"))
        [("p", .structVal "Point" [("x", px), ("y", py)]),
          ("dx", .i32 dx), ("dy", .i32 dy)] emptyMem [] = .error e := by
      rw [haddx, hx]
      exact i32_map_error e
    have hmem : memEvalFuncFuel F translateFunc
        [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
        .error e := by
      simp only [memEvalFuncFuel, hbf, hbody, hb]
      cases F <;>
        simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, haddx']
    have heval : evalFuncFuel F translateFunc
        [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
        .error e := by
      rw [evalFuncFuel_translate]
      exact translateFwd_err_x _ _ _ _ _ hx
    rw [hmem, heval]
  | ok x' =>
    have haddx' : memEvalExpr (.add (.fget "p" "x") (.var "dx"))
        [("p", .structVal "Point" [("x", px), ("y", py)]),
          ("dx", .i32 dx), ("dy", .i32 dy)] emptyMem [] =
        .ok (.i32 x') := by
      rw [haddx, hx]
      exact i32_map_ok x'
    have hobj2 : envLookup (("qx", .i32 x') ::
        [("p", .structVal "Point" [("x", px), ("y", py)]),
          ("dx", .i32 dx), ("dy", .i32 dy)]) "p" =
        some (.structVal "Point" [("x", px), ("y", py)]) := by
      simp [envLookup, show ("p" : String) ≠ "qx" by decide]
    have hvar2 : envLookup (("qx", .i32 x') ::
        [("p", .structVal "Point" [("x", px), ("y", py)]),
          ("dx", .i32 dx), ("dy", .i32 dy)]) "dy" = some (.i32 dy) := by
      simp [envLookup, show ("dy" : String) ≠ "qx" by decide]
    have haddy : memEvalExpr (.add (.fget "p" "y") (.var "dy"))
        (("qx", .i32 x') ::
        [("p", .structVal "Point" [("x", px), ("y", py)]),
          ("dx", .i32 dx), ("dy", .i32 dy)]) emptyMem [] =
        (checkedAddI32 py dy).map .i32 :=
      memEvalExpr_add_fget_var _ _ _ _ _ _ _ _ _ _ hobj2 hfy hvar2
    cases hy : checkedAddI32 py dy with
    | error e =>
      have haddy' : memEvalExpr (.add (.fget "p" "y") (.var "dy"))
          (("qx", .i32 x') ::
          [("p", .structVal "Point" [("x", px), ("y", py)]),
            ("dx", .i32 dx), ("dy", .i32 dy)]) emptyMem [] =
          .error e := by
        rw [haddy, hy]
        exact i32_map_error e
      have hmem : memEvalFuncFuel F translateFunc
          [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
          .error e := by
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        cases F <;>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
            haddx', haddy']
      have heval : evalFuncFuel F translateFunc
          [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
          .error e := by
        rw [evalFuncFuel_translate]
        exact translateFwd_err_y _ _ _ _ _ _ hx hy
      rw [hmem, heval]
    | ok y' =>
      have haddy' : memEvalExpr (.add (.fget "p" "y") (.var "dy"))
          (("qx", .i32 x') ::
          [("p", .structVal "Point" [("x", px), ("y", py)]),
            ("dx", .i32 dx), ("dy", .i32 dy)]) emptyMem [] =
          .ok (.i32 y') := by
        rw [haddy, hy]
        exact i32_map_ok y'
      have hqx : evalExpr (.var "qx")
          (("qy", .i32 y') :: ("qx", .i32 x') ::
          [("p", .structVal "Point" [("x", px), ("y", py)]),
            ("dx", .i32 dx), ("dy", .i32 dy)]) = .ok (.i32 x') := by
        simp [evalExpr, envLookup, show ("qx" : String) ≠ "qy" by decide]
      have hqy : evalExpr (.var "qy")
          (("qy", .i32 y') :: ("qx", .i32 x') ::
          [("p", .structVal "Point" [("x", px), ("y", py)]),
            ("dx", .i32 dx), ("dy", .i32 dy)]) = .ok (.i32 y') := by
        simp [evalExpr, envLookup]
      have hpmk : memEvalExpr (.pmk (.var "qx") (.var "qy"))
          (("qy", .i32 y') :: ("qx", .i32 x') ::
          [("p", .structVal "Point" [("x", px), ("y", py)]),
            ("dx", .i32 dx), ("dy", .i32 dy)]) emptyMem [] =
          .ok (.structVal "Point" [("x", x'), ("y", y')]) := by
        have e1 : envLookup
            (("qy", .i32 y') :: ("qx", .i32 x') ::
            [("p", .structVal "Point" [("x", px), ("y", py)]),
              ("dx", .i32 dx), ("dy", .i32 dy)]) "qx" =
            some (.i32 x') := by
          simp [envLookup, show ("qx" : String) ≠ "qy" by decide]
        have e2 : envLookup
            (("qy", .i32 y') :: ("qx", .i32 x') ::
            [("p", .structVal "Point" [("x", px), ("y", py)]),
              ("dx", .i32 dx), ("dy", .i32 dy)]) "qy" =
            some (.i32 y') := by
          simp [envLookup]
        simp [memEvalExpr, e1, e2]
      have hmem : memEvalFuncFuel F translateFunc
          [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
          .ok (.structVal "Point" [("x", x'), ("y", y')]) := by
        simp only [memEvalFuncFuel, hbf, hbody, hb]
        cases F <;>
          simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
            haddx', haddy', hpmk]
      have heval : evalFuncFuel F translateFunc
          [.structVal "Point" [("x", px), ("y", py)], .i32 dx, .i32 dy] =
          .ok (.structVal "Point" [("x", x'), ("y", y')]) := by
        rw [evalFuncFuel_translate]
        exact translateFwd_ok_bridge _ _ _ _ _ _ hx hy
      rw [hmem, heval]


/-
Circe.Emit.ArrPt0 — Step 3.7: array-of-struct const-index
field read (`p[0].x` over `const Pt (&p)[4]`): the array of
structs erases to the flattened eight-word array (the
`bag_ref` sole-field precedent, at stride 2), so the
canonical body is the unchecked `idxi` read at word `0`
with the arrayRef-shaped forward by delegation.
-/
import Circe.Emit.Fragment
import Circe.Emit.Array

/-- Mangled name in `tests/cpp/arr_pt0_x.cpp`. -/
def arrPt0XName : String := "_Z9arr_pt0_xRA4_K2Pt"

/-- Canonical CoreIR for `_Z9arr_pt0_xRA4_K2Pt`: field `x`
    of element `0` is flattened word `0` (`OOB` off the
    end, like `_S_ref`). -/
def arrPt0XFunc : Func :=
  ⟨arrPt0XName,
   [{ name := "p", ty := .array (.i 32) 8, role := .sharedBorrow }],
   .i 32,
   .return_ (.idxi "p" (.lit (.u64 (BitVec.ofNat 64 0))))⟩

/-- Value-level forward for `arr_pt0_x`: the erased word-0
    read (the erasure is definitional, so the forward is
    the array read at `0` by definition). -/
def arrPt0XFwd (l : List (BitVec 32)) : Result Value :=
  arrayRefFwd l (BitVec.ofNat 64 0)

theorem arrPt0XFwd_is_call (l : List (BitVec 32)) :
    arrPt0XFwd l = arrayRefFwd l (BitVec.ofNat 64 0) := rfl

/-- Env fact for the `arr_pt0_x` shape. -/
theorem envLookup_arrPt0X_p (l : List (BitVec 32)) :
    envLookup [("p", .arr32 l)] "p" = some (.arr32 l) := by
  simp [envLookup]

/-- `emit_correct` for `arr_pt0_x` (all inputs, hit and
    `OOB` paths). Loop-free body, so every fuel agrees. -/
theorem evalFuncFuel_arrPt0X (F : Nat) (l : List (BitVec 32)) :
    evalFuncFuel F arrPt0XFunc [.arr32 l] = arrPt0XFwd l := by
  have hbind : bindArgs arrPt0XFunc.args [.arr32 l] =
      some [("p", .arr32 l)] := rfl
  have hbody : arrPt0XFunc.body =
      .return_ (.idxi "p" (.lit (.u64 (BitVec.ofNat 64 0)))) := rfl
  have hp := envLookup_arrPt0X_p l
  have h0 : (BitVec.ofNat 64 0).toNat = 0 := by decide
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, arrPt0XFwd, arrayRefFwd, hp, h0] <;>
    (cases h : l[0]? <;> simp [h])

/-- Emitter correctness, `arr_pt0_x`: evaluating the CoreIR
    function agrees with the forward function on all inputs. -/
theorem emit_correct_arrPt0X (l : List (BitVec 32)) :
    evalFunc arrPt0XFunc [.arr32 l] = arrPt0XFwd l :=
  evalFuncFuel_arrPt0X EVAL_FUEL l

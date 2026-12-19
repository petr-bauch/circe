/-
Circe.Emit.CursorDeref — Step 4.1 (the 4a exemplar):
interior-pointer dereference `*(p + k)` over a bare
`const i32*` + `i64` offset. The pointer functionalizes
to the checked array read at the sign-bit-preserving
offset (negative offsets wrap to huge `u64` indices and
fail `OOB` loudly — the UB region is never modeled), so
the canonical body is the `idxi` read with a `u64ofI64`
index conversion and the forward delegates to
`arrayRefFwd`. No new pointer value is forced by this
shape (Step 4.0a spike); loop-carried offsets are
repriced at Step 4.3.
-/
import Circe.Emit.Fragment
import Circe.Emit.Array

/-- Mangled name in `tests/cpp/cursor_deref.cpp`. -/
def cursorDerefName : String := "_Z12cursor_derefPKil"

/-- Canonical CoreIR for `_Z12cursor_derefPKil`. -/
def cursorDerefFunc : Func :=
  ⟨cursorDerefName,
   [{ name := "p", ty := .array (.i 32) 4096, role := .sharedBorrow },
    { name := "k", ty := .i 64, role := .owned }],
   .i 32,
   .return_ (.idxi "p" (.u64ofI64 (.var "k")))⟩

/-- Value-level forward for `cursor_deref`: the array
    read at the offset's bit pattern (`OOB` off the end;
    negative offsets wrap huge and fail loudly). -/
def cursorDerefFwd (l : List (BitVec 32)) (k : BitVec 64) :
    Result Value :=
  arrayRefFwd l k

theorem cursorDerefFwd_is_call (l : List (BitVec 32)) (k : BitVec 64) :
    cursorDerefFwd l k = arrayRefFwd l k := rfl

/-- Env facts for the `cursor_deref` shape. -/
theorem envLookup_cursorDeref_p (l : List (BitVec 32)) (k : BitVec 64) :
    envLookup [("p", .arr32 l), ("k", .i64 k)] "p" =
      some (.arr32 l) := by
  simp [envLookup]

theorem envLookup_cursorDeref_k (l : List (BitVec 32)) (k : BitVec 64) :
    envLookup [("p", .arr32 l), ("k", .i64 k)] "k" =
      some (.i64 k) := by
  simp [envLookup, show ("k" : String) ≠ "p" by decide]

/-- `emit_correct` for `cursor_deref` (all inputs, hit and
    `OOB` paths, any fuel). -/
theorem evalFuncFuel_cursorDeref (F : Nat) (l : List (BitVec 32))
    (k : BitVec 64) :
    evalFuncFuel F cursorDerefFunc [.arr32 l, .i64 k] =
      cursorDerefFwd l k := by
  have hbind : bindArgs cursorDerefFunc.args [.arr32 l, .i64 k] =
      some [("p", .arr32 l), ("k", .i64 k)] := rfl
  have hbody : cursorDerefFunc.body =
      .return_ (.idxi "p" (.u64ofI64 (.var "k"))) := rfl
  have hp := envLookup_cursorDeref_p l k
  have hk := envLookup_cursorDeref_k l k
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, litVal, cursorDerefFwd, arrayRefFwd,
      hp, hk] <;>
    (cases h : l[k.toNat]? <;> simp [h])

/-- Emitter correctness, `cursor_deref`. -/
theorem emit_correct_cursorDeref (l : List (BitVec 32)) (k : BitVec 64) :
    evalFunc cursorDerefFunc [.arr32 l, .i64 k] = cursorDerefFwd l k :=
  evalFuncFuel_cursorDeref EVAL_FUEL l k

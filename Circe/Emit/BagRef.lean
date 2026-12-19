/-
Circe.Emit.BagRef — Step 3.2: struct-of-array read leaf
(`b.xs[n]` through a `const Bag&`): the sole array field
erases to the `.array (.i 32) 3` parameter (the `_M_elems`
identity precedent), so the canonical body is the unchecked
`idxi` read, mirroring the N4d-i `_S_ref` leaf at length 3
with the arrayRef forward reused by delegation.
-/
import Circe.Emit.Fragment
import Circe.Emit.Array

/-- Mangled name in `tests/cpp/bag_ref.cpp`. -/
def bagRefName : String := "_Z7bag_refRK3Bagm"

/-- Canonical CoreIR for `_Z7bag_refRK3Bagm`: the erased
    three-word array read at `u64` index `n` (`OOB` off the
    end, like `_S_ref`). -/
def bagRefFunc : Func :=
  ⟨bagRefName,
   [{ name := "b", ty := .array (.i 32) 3, role := .sharedBorrow },
    { name := "n", ty := .u 64, role := .owned }],
   .i 32,
   .return_ (.idxi "b" (.var "n"))⟩

/-- Value-level forward for `bag_ref`: the same read (the
    erasure is definitional, so the forward is the leaf
    forward by definition). -/
def bagRefFwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=
  arrayRefFwd l n

theorem bagRefFwd_is_call (l : List (BitVec 32)) (n : BitVec 64) :
    bagRefFwd l n = arrayRefFwd l n := rfl

/-- Env facts for the `bag_ref` shape. -/
theorem envLookup_bagRef_b (l : List (BitVec 32)) (n : BitVec 64) :
    envLookup [("b", .arr32 l), ("n", .u64 n)] "b" =
      some (.arr32 l) := by
  simp [envLookup]

theorem envLookup_bagRef_n (l : List (BitVec 32)) (n : BitVec 64) :
    envLookup [("b", .arr32 l), ("n", .u64 n)] "n" =
      some (.u64 n) := by
  simp [envLookup, show ("n" : String) ≠ "b" by decide]

/-- `emit_correct` for `bag_ref` (all inputs, hit and `OOB`
    paths). Loop-free body, so every fuel agrees. -/
theorem evalFuncFuel_bagRef (F : Nat) (l : List (BitVec 32))
    (n : BitVec 64) :
    evalFuncFuel F bagRefFunc [.arr32 l, .u64 n] =
      bagRefFwd l n := by
  have hbind : bindArgs bagRefFunc.args [.arr32 l, .u64 n] =
      some [("b", .arr32 l), ("n", .u64 n)] := rfl
  have hbody : bagRefFunc.body =
      .return_ (.idxi "b" (.var "n")) := rfl
  have hb := envLookup_bagRef_b l n
  have hn := envLookup_bagRef_n l n
  cases F <;>
    simp only [evalFuncFuel, hbind, hbody, evalStmtFuel, evalStmtZero,
      evalStmtWith, evalExpr, bagRefFwd, arrayRefFwd, hb, hn] <;>
    (cases h : l[n.toNat]? <;> simp [h])

/-- Emitter correctness, `bag_ref`: evaluating the CoreIR
    function agrees with the forward function on all inputs. -/
theorem emit_correct_bagRef (l : List (BitVec 32)) (n : BitVec 64) :
    evalFunc bagRefFunc [.arr32 l, .u64 n] = bagRefFwd l n :=
  evalFuncFuel_bagRef EVAL_FUEL l n

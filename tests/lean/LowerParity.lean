-- Lowering dual-run suite (Step 2.1).
--
-- For each covered function, old (`validateModule`) and new
-- (`lowerModule`) must agree exactly:
-- - both admit: emitted Lean text is byte-identical;
-- - both reject: same `RejectCode` and byte-identical message;
-- - mixed verdicts fail loudly.
--
-- Corpus: the three leaf families (`add`, `incr`, `choose`), the
-- robust add spellings (renamed/comment/dead-alloca), the four
-- report-only negatives whose rejections come from the ported
-- pre-pass (`alias`, `escape`, `float`, `throw`), the generic
-- ternary-max rejection, and both functions of the definition-order
-- pair. Everything else is out of scope until its family migrates.
--
-- Run from the repo root: `lake env lean --run tests/lean/LowerParity.lean`
-- The driver (`lake exe circe-test`) runs `LowerParity.main`.
import Circe.Lower
import Circe.Emit
import Circe.Validator

namespace LowerParity

open CirParse

/-- One dual-run case. -/
def checkLower (file func : String) (fact : OracleFact) : IO Nat := do
  let text ← IO.FS.readFile file
  let oldM := validateModule text [fact]
  let newM := Lower.lowerModule text [fact]
  let oldR := oldM.find? (fun p => p.1 == func)
  let newR := newM.find? (fun p => p.1 == func)
  match oldR, newR with
  | none, _ => throw (IO.userError s!"lower-parity: old gate missing {func} in {file}")
  | _, none => throw (IO.userError s!"lower-parity: new gate missing {func} in {file}")
  | some (_, .ok fo), some (_, .ok fn) =>
    let to := emitFileText (emitFunc fo)
    let tn := emitFileText (emitFunc fn)
    if to == "" then
      throw (IO.userError s!"lower-parity: old emit empty for {func} in {file}")
    if tn == "" then
      throw (IO.userError s!"lower-parity: new gate admits but does not emit {func} in {file}")
    unless to == tn do
      throw (IO.userError s!"lower-parity: emit mismatch for {func} in {file}")
    IO.println s!"PASS lower {file} {func} [admit, identical]"
    pure 2
  | some (_, .error ro), some (_, .error rn) =>
    unless ro.code == rn.code do
      throw (IO.userError s!"lower-parity: reject-code mismatch for {func} in {file}: old {(repr ro.code).pretty} vs new {(repr rn.code).pretty}")
    unless ro.message == rn.message do
      throw (IO.userError s!"lower-parity: reject-message mismatch for {func} in {file}:\n--- old ---\n{ro.message}\n--- new ---\n{rn.message}")
    IO.println s!"PASS lower {file} {func} [reject {(repr ro.code).pretty}]"
    pure 2
  | some (_, .ok _), some (_, .error rn) =>
    throw (IO.userError s!"lower-parity: old admits but new rejects {func} in {file}: [{(repr rn.code).pretty}] {rn.message.take 200}")
  | some (_, .error ro), some (_, .ok _) =>
    throw (IO.userError s!"lower-parity: old rejects but new admits {func} in {file}: [{(repr ro.code).pretty}] {ro.message.take 200}")

def main : IO Unit := do
  let mut checks := 0
  let cases : List (String × String × OracleFact) :=
    [ ("tests/cir/add.cir", "add", ⟨"add", .unknown⟩)
    , ("tests/cir/incr_ptr.cir", "incr", ⟨"incr", .noalias⟩)
    , ("tests/cir/choose_ptr.cir", "choose", ⟨"choose", .noalias⟩)
    , ("tests/robust/robust_add_renamed.cir", "robust_add_renamed", ⟨"robust_add_renamed", .unknown⟩)
    , ("tests/robust/robust_add_comment.cir", "robust_add_comment", ⟨"robust_add_comment", .unknown⟩)
    , ("tests/robust/robust_add_dead.cir", "robust_add_dead", ⟨"robust_add_dead", .unknown⟩)
    , ("tests/robust/robust_alias_plain.cir", "robust_alias_plain", ⟨"robust_alias_plain", .unknown⟩)
    , ("tests/robust/robust_escape.cir", "robust_escape", ⟨"robust_escape", .unknown⟩)
    , ("tests/robust/robust_float.cir", "robust_float", ⟨"robust_float", .unknown⟩)
    , ("tests/robust/robust_throw.cir", "robust_throw", ⟨"robust_throw", .unknown⟩)
    , ("tests/robust/robust_max_ternary.cir", "robust_max", ⟨"robust_max", .unknown⟩)
    , ("tests/robust/robust_two_ab.cir", "ord_add_a", ⟨"ord_add_a", .unknown⟩)
    , ("tests/robust/robust_two_ab.cir", "ord_add_b", ⟨"ord_add_b", .unknown⟩)
    ]
  for (file, func, fact) in cases do
    checks := checks + (← checkLower file func fact)
  IO.println s!"LOWERPARITY-OK checks={checks}"

end LowerParity

-- Golden test for the `sum_do` admission (Step 3.0b): the
-- corpus pipeline (real `.cir` validates to `sumDoFunc`
-- and emits byte-identical text to the golden) plus an
-- adversarial rejection pinning the do-while form
-- (`cir.do` → `cir.while` spelling rejects loudly: the
-- region order is the semantics).
--
-- Run: `lake env lean --run tests/lean/GoldenSumDo.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenSumDo

def sumDoFact : OracleFact := ⟨"sum_do", .noalias⟩

def checkSumDoPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/sum_do.cir"
  let want ← IO.FS.readFile "tests/golden/SumDo.lean"
  match runPipelineNew text sumDoFact with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected sum_do: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for sum_do")
    IO.println s!"PASS pipeline sum_do"
    pure 1

/-- The `while` spelling: loud rejection at lowering or emission
    (a `cir.do` body's regions are [body, cond]; reading them as
    a `while` guard/body pair is not admitted). -/
def checkRejectWhile : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/sum_do.cir"
  let bad := base.replace "cir.do" "cir.while"
  if bad == base then
    throw (IO.userError "reject-sumdo: while surgery did not change the corpus text")
  match (Lower.lowerModule bad [sumDoFact]).find? (fun p => p.1 == "sum_do") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-sumdo while-spelling [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-sumdo: while spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-sumdo while-spelling [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-sumdo: while spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkSumDoPipeline
  passed := passed + c0
  let r1 ← checkRejectWhile
  passed := passed + r1
  IO.println s!"GOLDENSUMDO-OK passed={passed}"

end GoldenSumDo

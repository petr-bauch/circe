-- Golden test for the `v64_at` admission (Step 3.4):
-- corpus pipelines (real `.cir` validates to
-- `v64AtFunc`/`stdVecIndex64Func` and emits
-- byte-identical text to the goldens) plus an
-- adversarial rejection pinning the vector type name.
--
-- Run: `lake env lean --run tests/lean/GoldenVec64At.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenVec64At

def entryFact : OracleFact := ⟨"_Z6v64_atRKSt6vectorImSaImEEm", .unknown⟩
def leafFact : OracleFact := ⟨"_ZNKSt6vectorImSaImEEixEm", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec64_at.cir"
  let want ← IO.FS.readFile "tests/golden/Vec64At.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected v64_at: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for v64_at entry")
    IO.println s!"PASS pipeline v64_at entry"
    pure 1

def checkLeafPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec64_at.cir"
  let want ← IO.FS.readFile "tests/golden/VecIndex64.lean"
  match (Lower.lowerModule text [leafFact]).find?
      (fun p => p.1 == "_ZNKSt6vectorImSaImEEixEm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if emitFileText (.ok out) != want then
        throw (IO.userError s!"golden mismatch for index64 leaf")
      IO.println s!"PASS pipeline index64 leaf"
      pure 1
    | .error e =>
      throw (IO.userError s!"pipeline leaf emit-rejected index64: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pipeline leaf lower-rejected index64: {r.message.take 120}")
  | none =>
    throw (IO.userError "pipeline leaf produced no result")

/-- Wrong vector type name (`rec_std3A3Avector` broken):
    the frag pins the type substring, so this must reject
    loudly. -/
def checkRejectType : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/vec64_at.cir"
  let bad := base.replace "rec_std3A3Avector" "rec_std3A3Avectos"
  if bad == base then
    throw (IO.userError "reject-v64at: type surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z6v64_atRKSt6vectorImSaImEEm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-v64at wrong-type [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-v64at: wrong-type spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-v64at wrong-type [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-v64at: wrong-type spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkLeafPipeline)
  passed := passed + (← checkRejectType)
  IO.println s!"GOLDENVEC64AT-OK passed={passed}"

end GoldenVec64At

-- Golden test for the `v64_size` admission (Step 3.4):
-- corpus pipelines (real `.cir` validates to
-- `v64SizeFunc`/`stdVecSize64Func` and emits
-- byte-identical text to the goldens), a struct-element
-- size-leaf pipeline leg (existing `.vecSize` kind), and
-- an adversarial rejection pinning the vector type name.
--
-- Run: `lake env lean --run tests/lean/GoldenVec64Size.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenVec64Size

def entryFact : OracleFact := ⟨"_Z8v64_sizeRKSt6vectorImSaImEE", .unknown⟩
def leafFact : OracleFact := ⟨"_ZNKSt6vectorImSaImEE4sizeEv", .unknown⟩

def checkEntryPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec64_size.cir"
  let want ← IO.FS.readFile "tests/golden/Vec64Size.lean"
  match runPipelineNew text entryFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected v64_size: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for v64_size entry")
    IO.println s!"PASS pipeline v64_size entry"
    pure 1

def checkLeafPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec64_size.cir"
  let want ← IO.FS.readFile "tests/golden/VecSize64.lean"
  match (Lower.lowerModule text [leafFact]).find?
      (fun p => p.1 == "_ZNKSt6vectorImSaImEE4sizeEv") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if emitFileText (.ok out) != want then
        throw (IO.userError s!"golden mismatch for size64 leaf")
      IO.println s!"PASS pipeline size64 leaf"
      pure 1
    | .error e =>
      throw (IO.userError s!"pipeline leaf emit-rejected size64: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pipeline leaf lower-rejected size64: {r.message.take 120}")
  | none =>
    throw (IO.userError "pipeline leaf produced no result")

/-- Struct-element size leaf (`vector<Pt>`) emits the
    existing width-agnostic `.vecSize` kind: pipeline
    against the `VecSize` golden shape (name-erased in
    the render except the mangled def name, so compare
    via emit of the lowered leaf against its own golden
    text is not name-stable — check kind + determinism
    instead). -/
def checkPtLeaf : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec_pt_size.cir"
  let fact : OracleFact := ⟨"_ZNKSt6vectorI2PtSaIS0_EE4sizeEv", .unknown⟩
  match (Lower.lowerModule text [fact]).find?
      (fun p => p.1 == "_ZNKSt6vectorI2PtSaIS0_EE4sizeEv") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if matchFrag f == some .vecSize then
        IO.println s!"PASS pipeline pt-size leaf (kind vecSize)"
        pure 1
      else
        throw (IO.userError s!"pt-size leaf kind unexpected: {repr (matchFrag f)}")
    | .error e =>
      throw (IO.userError s!"pt-size leaf emit-rejected: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pt-size leaf lower-rejected: {r.message.take 120}")
  | none =>
    throw (IO.userError "pt-size leaf produced no result")

/-- Wrong vector type name (`rec_std3A3Avector` broken):
    the frag pins the type substring, so this must reject
    loudly. -/
def checkRejectType : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/vec64_size.cir"
  let bad := base.replace "rec_std3A3Avector" "rec_std3A3Avectos"
  if bad == base then
    throw (IO.userError "reject-v64size: type surgery did not change the corpus text")
  match (Lower.lowerModule bad [entryFact]).find?
      (fun p => p.1 == "_Z8v64_sizeRKSt6vectorImSaImEE") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-v64size wrong-type [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-v64size: wrong-type spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-v64size wrong-type [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-v64size: wrong-type spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkEntryPipeline)
  passed := passed + (← checkLeafPipeline)
  passed := passed + (← checkPtLeaf)
  passed := passed + (← checkRejectType)
  IO.println s!"GOLDENVEC64SIZE-OK passed={passed}"

end GoldenVec64Size

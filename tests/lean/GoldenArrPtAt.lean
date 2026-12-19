-- Golden test for the `arr_pt_at_x` / `arr_pt_at_y`
-- admissions (Step 4.3): corpus pipelines (real `.cir`
-- validates to the flattened-read entries (the
-- `vec_pt_at` canonicals over the raw-pointer shape) and
-- emits byte-identical text to the goldens) plus
-- adversarial rejections pinning the element type and
-- the `get_member` field index.
--
-- Run: `lake env lean --run tests/lean/GoldenArrPtAt.lean`
import Circe.Emit
import Circe.Validator
import Circe.Lower

namespace GoldenArrPtAt

def xFact : OracleFact :=
  ⟨"_Z11arr_pt_at_xPK2Ptm", .unknown⟩
def yFact : OracleFact :=
  ⟨"_Z11arr_pt_at_yPK2Ptm", .unknown⟩

def checkXPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/arr_pt_at.cir"
  let want ← IO.FS.readFile "tests/golden/ArrPtAtX.lean"
  match runPipelineNew text xFact with
  | .error msg =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected arr_pt_at_x: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError "golden mismatch for arr_pt_at_x entry")
    IO.println "PASS pipeline arr_pt_at_x entry"
    pure 1

def checkYPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/arr_pt_at.cir"
  let want ← IO.FS.readFile "tests/golden/ArrPtAtY.lean"
  match (Lower.lowerModule text [yFact]).find?
      (fun p => p.1 == "_Z11arr_pt_at_yPK2Ptm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok out =>
      if emitFileText (.ok out) != want then
        throw (IO.userError "golden mismatch for arr_pt_at_y entry")
      IO.println "PASS pipeline arr_pt_at_y entry"
      pure 1
    | .error e =>
      throw (IO.userError s!"pipeline entry emit-rejected arr_pt_at_y: {repr e}")
  | some (_, .error r) =>
    throw (IO.userError s!"pipeline entry unexpectedly rejected arr_pt_at_y: {r.message.take 120}")
  | none =>
    throw (IO.userError "pipeline arr_pt_at_y produced no result")

/-- Wrong element type (`!rec_Pt` broken): the frag pins
    the pointer inner type, so this must reject loudly. -/
def checkRejectType : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/arr_pt_at.cir"
  let bad := base.replace "!rec_Pt" "!rec_Px"
  if bad == base then
    throw (IO.userError "reject-arrpt: type surgery did not change the corpus text")
  match (Lower.lowerModule bad [xFact]).find?
      (fun p => p.1 == "_Z11arr_pt_at_xPK2Ptm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-arrpt wrong-type [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-arrpt: wrong-type spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-arrpt wrong-type [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-arrpt: wrong-type spelling produced no result")

/-- Out-of-range field index (`get_member[0]` → `[2]`):
    neither the `x` frag (pins index `0`) nor the `y` frag
    (pins index `1`) fires, so this must reject loudly.
    (Rewriting to `[1]` would genuinely make the entry the
    `y` shape and emit as such — admission is shape-based,
    names do not pin semantics.) -/
def checkRejectField : IO Nat := do
  let base ← IO.FS.readFile "tests/cir/arr_pt_at.cir"
  let bad := base.replace "%5[0]" "%5[2]"
  if bad == base then
    throw (IO.userError "reject-arrpt: field surgery did not change the corpus text")
  match (Lower.lowerModule bad [xFact]).find?
      (fun p => p.1 == "_Z11arr_pt_at_xPK2Ptm") with
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      IO.println s!"PASS reject-arrpt wrong-field [emit-reject: {msg.take 80}]"
      pure 1
    | .ok _ =>
      throw (IO.userError "reject-arrpt: wrong-field spelling wrongly emits")
  | some (_, .error r) =>
    IO.println s!"PASS reject-arrpt wrong-field [lower-reject: {r.message.take 80}]"
    pure 1
  | none =>
    throw (IO.userError "reject-arrpt: wrong-field spelling produced no result")

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkXPipeline)
  passed := passed + (← checkYPipeline)
  passed := passed + (← checkRejectType)
  passed := passed + (← checkRejectField)
  IO.println s!"GOLDENARRPTAT-OK passed={passed}"

end GoldenArrPtAt

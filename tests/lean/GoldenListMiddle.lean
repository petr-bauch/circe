-- Golden test for the two-speed middle chase (`list_middle` over
-- caller-owned `Node {val, next}`): the first multi-speed chase
-- (slow advances one link per step, fast advances two with a
-- null-guarded second hop), admitted via the single-pointer
-- exemption (one bare pointer cannot alias itself, so the
-- restrict/triple demand is lifted and the shape arm decides).
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenListMiddle.main`).
-- 1. Corpus pipeline: `tests/cir/list_middle.cir` (real CIRGen
--    output: `Node* head` in (bare `!cir.ptr<!rec_Node>`,
--    nullable by design), `Node*` out; the single
--    `cir.while (fast != nullptr)` chase with the inner
--    `fast->next == null` break (one `cir.if` + `cir.break`)
--    and the two-speed step (one slow `cir.get_member` plus
--    two fast `cir.get_member`s) validates via
--    `runModulePipelineNew` with NO oracle facts (single-pointer
--    exemption: synthetic `unknown` verdict) and emits
--    byte-identical text to `tests/golden/ListMiddle.lean`.
-- 2. Rejection suite: two-pointer `list_middle` variant (second
--    bare `Node*` param added — the alias discipline still
--    fires: `alias-reject`); one-pointer void variant (no shape
--    matches — the exemption is not blanket admission:
--    `out-of-subset`); `list_find` text is not
--    middle-shaped (shape-exactness both directions); and
--    `list_middle` text is not find-shaped (break + four
--    `get_member`s vs find's branch + two) nor
--    length-shaped (no break, no second cursor).
import Circe.Validator

namespace GoldenListMiddle

def checkListMiddlePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_middle.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/ListMiddle.lean"
  match runModulePipelineNew text [] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected list_middle: {msg}")
  | .ok [("_Z11list_middleP4Node", gotEntry)] =>
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for list_middle entry")
    IO.println "PASS pipeline list_middle (entry, no oracle facts)"
    pure 1
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Adversarial case: inline CIR must reject with `code` in the
    message plus `substr`. -/
def checkRejectListMiddle (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-listmid: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-listmid: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-listmid: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-listmid {name} [{code}]"
    pure 1

/-- Two-pointer variant: the corpus signature plus a second bare
    `Node*` param. Same body, one more live pointer — the alias
    discipline still fires before shapes are consulted. -/
def advTwoPtr (text : String) : String :=
  text.replace "%arg0: !cir.ptr<!rec_Node> {llvm.noundef} loc(fused[#loc3, #loc4])"
    "%arg0: !cir.ptr<!rec_Node> {llvm.noundef} loc(fused[#loc3, #loc4]), %arg1: !cir.ptr<!rec_Node> {llvm.noundef} loc(fused[#loc3, #loc4])"

def checkTwoPtrRejects : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_middle.cir"
  checkRejectListMiddle "_Z11list_middleP4Node" (advTwoPtr text) .unknown
    "alias-reject" "uniqueness cannot be established"

/-- One-pointer void variant: the exemption lifts alias discipline,
    but no shape arm matches a body that is not the middle chase —
    the fragment gate rejects. Exemption is not blanket admission. -/
def advOnePtrVoid : String :=
  "module {\n  cir.func @llvoid(%arg0: !cir.ptr<!rec_Node> {llvm.noundef}) -> () attributes {\"nothrow\"} {\n    cir.return\n  }\n}\n"

/-- `list_find` text is not middle-shaped (single-speed chase
    with a payload comparison, no break, two `get_member`s). -/
def checkListFindNotListMiddle : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_find.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-listmid: list_find corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z9list_findP4Nodei") with
    | none => throw (IO.userError "reject-listmid: list_find not found")
    | some raw =>
      if isListMiddleShape raw then
        throw (IO.userError "reject-listmid: list_find text wrongly middle-shaped")
      IO.println "PASS reject-listmid listfind-not-listmiddle [shape-exact]"
      pure 1

/-- `list_middle` text is not find-shaped (two-speed chase with
    a break, no payload comparison) and not length-shaped (the
    break plus the second cursor). -/
def checkListMiddleNotListFind : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_middle.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-listmid: list_middle corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z11list_middleP4Node") with
    | none => throw (IO.userError "reject-listmid: list_middle not found")
    | some raw =>
      if isListFindShape raw then
        throw (IO.userError "reject-listmid: list_middle text wrongly find-shaped")
      if isListLengthShape raw then
        throw (IO.userError "reject-listmid: list_middle text wrongly length-shaped")
      IO.println "PASS reject-listmid listmiddle-not-listfind [shape-exact]"
      pure 1

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkListMiddlePipeline
  passed := passed + c0
  let r1 ← checkTwoPtrRejects
  passed := passed + r1
  let r2 ← checkRejectListMiddle "llvoid" advOnePtrVoid .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r2
  let r3 ← checkListFindNotListMiddle
  passed := passed + r3
  let r4 ← checkListMiddleNotListFind
  passed := passed + r4
  IO.println s!"GOLDENLISTMIDDLE-OK passed={passed}"

end GoldenListMiddle

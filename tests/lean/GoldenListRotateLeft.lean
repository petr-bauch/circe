-- Golden test for in-place left rotation (`list_rotate_left` over
-- caller-owned `Node {val, next}` with an unsigned-long shift):
-- pillar-1 first composing slice, three `list_reverse` passes over
-- the two split segments plus the joined chain, no allocation or
-- free.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `GoldenListRotateLeft.main`).
-- 1. Corpus pipeline: `tests/cir/list_rotate_left.cir` (real CIRGen
--    output: `Node* head` in (plain `llvm.noundef`), `unsigned long
--    k` in, `Node*` out; one `cir.if` null-head early identity, one
--    `cir.if` zero-count identity, the split-chase `cir.while`
--    (`i < k` with predecessor/store/cursor bumps), the cut store,
--    and three `cir.while` reversal swings with a tail-link store)
--    validates via `runModulePipelineNew` with an `unknown` oracle fact
--    and emits byte-identical text to `tests/golden/ListRotateLeft.lean`.
-- 2. Rejection suite: two-pointer variant (one more live pointer —
--    the offender gate fires: `alias-reject`); one-pointer void
--    variant (no shape matches: `out-of-subset`); `list_rev` text
--    is not listrotateleft-shaped and `list_rotate_left` text is
--    not sibling-shaped (shape-exactness both directions).
import Circe.Validator

namespace GoldenListRotateLeft

def rotateFact : OracleFact := ⟨"_Z16list_rotate_leftP4Nodem", .unknown⟩

def checkListRotateLeftPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_rotate_left.cir"
  let wantEntry ← IO.FS.readFile "tests/golden/ListRotateLeft.lean"
  match runModulePipelineNew text [rotateFact] with
  | .error msg =>
    throw (IO.userError s!"pipeline unexpectedly rejected list_rotate_left: {msg}")
  | .ok [("_Z16list_rotate_leftP4Nodem", gotEntry)] =>
    if gotEntry != wantEntry then
      throw (IO.userError "golden mismatch for list_rotate_left entry")
    IO.println "PASS pipeline list_rotate_left (entry, unknown oracle fact)"
    pure 1
  | .ok pairs =>
    throw (IO.userError s!"pipeline unexpected module shape: {pairs.map (·.1)}")

/-- Adversarial case: inline CIR must reject with `code` in the
    message plus `substr`. -/
def checkRejectListRotateLeft (name text : String) (verdict : Verdict)
    (code substr : String) : IO Nat := do
  let oracle : OracleFact := ⟨name, verdict⟩
  match runPipelineNew text oracle with
  | .ok got =>
    throw (IO.userError s!"reject-listrotateleft: {name} unexpectedly accepted:\n{got}")
  | .error msg =>
    if !containsSubstr msg code then
      throw (IO.userError s!"reject-listrotateleft: {name}: expected code {code} in: {msg}")
    if !containsSubstr msg substr then
      throw (IO.userError s!"reject-listrotateleft: {name}: expected {substr} in: {msg}")
    IO.println s!"PASS reject-listrotateleft {name} [{code}]"
    pure 1

/-- Two-pointer variant: the corpus signature with `noalias`
    on the head plus a second `noalias` `Node*` param. Same body,
    one more live pointer — the multi-pointer listing is exact, so
    the alias discipline fires before shapes are consulted:
    `alias-reject`. -/
def advTwoPtr (text : String) : String :=
  (text.replace "%arg0: !cir.ptr<!rec_Node> {llvm.noundef} loc(fused[#loc3, #loc4])"
    "%arg0: !cir.ptr<!rec_Node> {llvm.noalias, llvm.noundef} loc(fused[#loc3, #loc4])").replace
    "%arg1: !u64i {llvm.noundef} loc(fused[#loc5, #loc6])"
    "%arg1: !u64i {llvm.noundef} loc(fused[#loc5, #loc6]), %arg2: !cir.ptr<!rec_Node> {llvm.noalias, llvm.noundef} loc(fused[#loc5, #loc6])"

def checkTwoPtrRejects : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_rotate_left.cir"
  checkRejectListRotateLeft "_Z16list_rotate_leftP4Nodem" (advTwoPtr text) .noalias
    "alias-reject" "live pointer parameters"

/-- One-pointer void variant: a single `Node*` in, nothing out —
    no shape arm matches a body that is not the split/cut/rotate
    composition: `out-of-subset`. -/
def advOnePtrVoid : String :=
  "module {\n  cir.func @lrone(%arg0: !cir.ptr<!rec_Node> {llvm.noundef}) -> () attributes {\"nothrow\"} {\n    cir.return\n  }\n}"

/-- `list_rev` text is not rotateright-shaped (vector link chase,
    not the split/cut/three-pass composition). -/
def checkListRevNotListRotateLeft : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_rev.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-listrotateleft: list_rev corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z8list_revRSt6vectorIiSaIiEES2_mm") with
    | none => throw (IO.userError "reject-listrotateleft: list_rev not found")
    | some raw =>
      if isListRotateLeftShape raw then
        throw (IO.userError "reject-listrotateleft: list_rev text wrongly listrotateleft-shaped")
      IO.println "PASS reject-listrotateleft listrev-not-listrotateleft [shape-exact]"
      pure 1

/-- `list_rotate_left` text is not listrev-shaped, not
    linkedreverse-shaped, not listlength-shaped, and not
    listappend-shaped (three-pass composition with a split chase
    and cut, not a single chase or insertion). -/
def checkListRotateLeftNotOthers : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/list_rotate_left.cir"
  match parseModule text with
  | none =>
    throw (IO.userError "reject-listrotateleft: list_rotate_left corpus failed to parse")
  | some m =>
    match m.funcs.find? (fun f => f.name == "_Z16list_rotate_leftP4Nodem") with
    | none => throw (IO.userError "reject-listrotateleft: list_rotate_left not found")
    | some raw =>
      if isListRevShape raw then
        throw (IO.userError "reject-listrotateleft: list_rotate_left text wrongly listrev-shaped")
      if isLinkedReverseShape raw then
        throw (IO.userError "reject-listrotateleft: list_rotate_left text wrongly linkedreverse-shaped")
      if isListLengthShape raw then
        throw (IO.userError "reject-listrotateleft: list_rotate_left text wrongly listlength-shaped")
      if isListAppendShape raw then
        throw (IO.userError "reject-listrotateleft: list_rotate_left text wrongly listappend-shaped")
      IO.println "PASS reject-listrotateleft listrotateleft-not-others [shape-exact]"
      pure 1

def main : IO Unit := do
  let mut passed := 0
  let c0 ← checkListRotateLeftPipeline
  passed := passed + c0
  let r1 ← checkTwoPtrRejects
  passed := passed + r1
  let r2 ← checkRejectListRotateLeft "lrone" advOnePtrVoid .unknown
    "outOfSubset" "admitted Phase-4 fragment"
  passed := passed + r2
  let r3 ← checkListRevNotListRotateLeft
  passed := passed + r3
  let r4 ← checkListRotateLeftNotOthers
  passed := passed + r4
  IO.println s!"GOLDENLISTROTATELEFT-OK passed={passed}"

end GoldenListRotateLeft

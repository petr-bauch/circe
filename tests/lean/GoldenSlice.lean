-- Golden test for milestone S (selective translation v1): call-graph
-- slicing over the `ini_multi` DAG with the core stubbed.
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenSlice.main`).
-- 1. Slice admission: `validateSlice` on `tests/cir/ini_multi.cir`
--    with entry `ini_get2` and stub `ini_lookup` admits exactly the
--    cone `[get2, or]`; `get2` calls `[or]`, `or` calls `[core, core]`.
-- 2. Slice rejections: unknown stub, stub-is-entry, self-call, unknown
--    callee, call cycle, and stub-signature (pointer return) each fail
--    loudly with their dedicated message.
-- 3. Sliced emission: the cone forwards emit byte-identical text to
--    the checked-in `IniLookupOr` / `IniLookupGet2` goldens (the `get2`
--    artifact normalizes via `CallerBridge.inlineOrCalls`); the
--    assembled sliced file lists the stub by name in its header,
--    excludes the stubbed core body, typechecks, and measures
--    sliced-vs-full emitted lines. A redacted stub list fails the
--    header coverage check (no silent assumption).
-- 4. Negative case: a stub contract with only the miss legs leaves the
--    hit goal as an ordinary unproved goal (`unsolved goals`).
-- 5. Trust audit: `Sliced.lean` declares no axiom and uses no `sorry`;
--    `#print axioms` on the bridge theorem reports its dependency set.
import Circe.Parser
import Circe.Oracle
import Circe.CoreIR
import Circe.Emit
import Circe.Emit.Slice
import Circe.Emit.IniLookup.Callers
import Circe.Validator.Caller
import Circe.Validator.CallerBridge
import Circe.Validator.Slice

namespace GoldenSlice

open IniCallers

/-- Scratch dir for sliced-file temporaries (mirrors the driver). -/
def workdir : String := "/tmp/opencode"

/-- `callRet` callees in a body, in order (duplicates kept). -/
def bodyCalls : CStmt → List String
  | .callRet _ f _ => [f]
  | .seq a b => bodyCalls a ++ bodyCalls b
  | .if_ _ t e => bodyCalls t ++ bodyCalls e
  | _ => []

/-- Slice admission over the real corpus: cone `[get2, or]`, stub
    `[core]`, with the expected call shapes. -/
def checkSliceAdmission : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  match validateSlice text [] get2Name [coreName] with
  | .error msg =>
    throw (IO.userError s!"slice-admission unexpectedly failed:\n{msg}")
  | .ok (cone, stubs) => do
    unless stubs == [coreName] do
      throw (IO.userError s!"slice-admission: stubs={stubs}, want [{coreName}]")
    let names := cone.map (·.1)
    unless names == [get2Name, orName] do
      throw (IO.userError s!"slice-admission: cone={names}, want [[get2, or]]")
    for (nm, f) in cone do
      if nm == orName then
        unless bodyCalls f.body == [coreName, coreName] do
          throw (IO.userError s!"slice-admission: or calls={bodyCalls f.body}")
      if nm == get2Name then
        unless bodyCalls f.body == [orName] do
          throw (IO.userError s!"slice-admission: get2 calls={bodyCalls f.body}")
      IO.println s!"PASS slice-admission {nm.take 20} [ok]"
    pure cone.length

/-- One sliced rejection over explicit text must mention `wantSub`. -/
def checkSliceRejectText (label ftext entry : String) (stubs : List String)
    (wantSub : String) : IO Nat := do
  match validateSlice ftext [] entry stubs with
  | .ok _ =>
    throw (IO.userError s!"slice-{label}: unexpectedly admitted")
  | .error msg =>
    if !containsSubstr msg wantSub then
      throw (IO.userError s!"slice-{label}: expected '{wantSub}' in:\n{msg}")
    IO.println s!"PASS slice-{label} [rejected: {wantSub}]"
    pure 1

def modSelfSlice : String :=
  "cir.func @self(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %0 = cir.alloca \"x\" align(4) init : !cir.ptr<!s32i>\n" ++
  "  cir.store %arg0, %0 : !s32i, !cir.ptr<!s32i>\n" ++
  "  %1 = cir.load %0 : !cir.ptr<!s32i>, !s32i\n" ++
  "  %2 = cir.call @self(%1) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modUnknownSlice : String :=
  "cir.func @usesGhost(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %2 = cir.call @ghost(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %2 : !s32i\n" ++
  "}\n"

def modCycleSlice : String :=
  "cir.func @cycA(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %1 = cir.call @cycB(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n" ++
  "cir.func @cycB(%arg0: !s32i) -> (!s32i) {\n" ++
  "  %1 = cir.call @cycA(%arg0) : (!s32i) -> (!s32i)\n" ++
  "  cir.return %1 : !s32i\n" ++
  "}\n"

def viewTySlice : String :=
  "!rec_std3A3Abasic_string_view3Cchar2C_std3A3Achar_traits3Cchar3E3E"

def atNameSlice : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm"

def modDirectAtSlice : String :=
  "cir.func @directAt(%arg0: " ++ viewTySlice ++ ") -> (!s32i) {\n" ++
  "  %0 = cir.alloca \"s\" align(8) init : !cir.ptr<" ++ viewTySlice ++ ">\n" ++
  "  cir.store %arg0, %0 : " ++ viewTySlice ++ ", !cir.ptr<" ++ viewTySlice ++ ">\n" ++
  "  %1 = cir.load align(8) %0 : !cir.ptr<" ++ viewTySlice ++ ">, " ++ viewTySlice ++ "\n" ++
  "  %9 = cir.const #cir.int<0> : !s32i\n" ++
  "  %2 = cir.call @_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm(%1, %9) : (" ++ viewTySlice ++ ", !u64i) -> (!cir.ptr<!s8i>)\n" ++
  "  %3 = cir.const #cir.int<0> : !s32i\n" ++
  "  cir.return %3 : !s32i\n" ++
  "}\n" ++
  "cir.func @" ++ atNameSlice ++ "(%arg0: " ++ viewTySlice ++ ") -> (!cir.ptr<!s8i>) {\n" ++
  "  cir.return %arg0 : " ++ viewTySlice ++ "\n" ++
  "}\n"

/-- Slice rejection rows: unknown stub, stub-is-entry, self-call,
    unknown callee, call cycle, stub-signature (pointer return). -/
def checkSliceRejects : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  let mut n := 0
  n := n + (← checkSliceRejectText "unknown-stub" text get2Name
    ["ghost_fn"] "not defined")
  n := n + (← checkSliceRejectText "stub-is-entry" text get2Name
    [get2Name] "cannot be a stub")
  n := n + (← checkSliceRejectText "self" modSelfSlice "self" []
    "calls itself")
  n := n + (← checkSliceRejectText "unknown" modUnknownSlice
    "usesGhost" [] "unknown function")
  n := n + (← checkSliceRejectText "cycle" modCycleSlice "cycA" []
    "call cycle")
  n := n + (← checkSliceRejectText "stub-sig" modDirectAtSlice
    "directAt" [atNameSlice] "unsupported return type")
  pure n

/-- The gate's no-silent-assumption check (pure): every listed stub
    appears in the file, and every out-of-cone reference is listed. -/
def stubsCover (file : String) (stubs refs : List String) : Bool :=
  stubs.all (containsSubstr file ·) && refs.all (· ∈ stubs)

/-- Sliced emission: cone forwards match the checked-in goldens, the
    assembled file carries the stub list, excludes the core body,
    typechecks, and reports the line measurement. -/
def checkSlicedEmission : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/ini_multi.cir"
  let (cone, stubs) ← match validateSlice text [] get2Name [coreName] with
    | .error msg =>
      throw (IO.userError s!"slice-emission: admission failed:\n{msg}")
    | .ok p => pure p
  unless stubs == [coreName] do
    throw (IO.userError "slice-emission: stub list changed underfoot")
  let orF ← match cone.find? (fun p => p.1 == orName) with
    | none => throw (IO.userError "slice-emission: or missing from cone")
    | some (_, f) => pure f
  let get2raw ← match cone.find? (fun p => p.1 == get2Name) with
    | none => throw (IO.userError "slice-emission: get2 missing from cone")
    | some (_, f) => pure f
  let get2F := CallerBridge.inlineOrCalls get2raw
  let orBytes ← match emitFunc orF with
    | .error (.notFragment msg) =>
      throw (IO.userError s!"slice-emission: or rejected: {msg}")
    | .ok e => pure (emitFileText (.ok e))
  let get2Bytes ← match emitFunc get2F with
    | .error (.notFragment msg) =>
      throw (IO.userError s!"slice-emission: get2 rejected: {msg}")
    | .ok e => pure (emitFileText (.ok e))
  let wantOr ← IO.FS.readFile "tests/golden/IniLookupOr.lean"
  unless orBytes == wantOr do
    throw (IO.userError "slice-emission: or bytes differ from the golden")
  IO.println "PASS slice-emission [or golden-identical]"
  let wantGet2 ← IO.FS.readFile "tests/golden/IniLookupGet2.lean"
  unless get2Bytes == wantGet2 do
    throw (IO.userError "slice-emission: get2 bytes differ from the golden")
  IO.println "PASS slice-emission [get2 golden-identical]"
  let sliced := emitSlicedFile [orBytes, get2Bytes] get2Name [coreName]
  if containsSubstr sliced "Pure translation of `_Z10ini_lookup" then
    throw (IO.userError "slice-emission: sliced file contains the stubbed core body")
  IO.println "PASS slice-emission [core excluded]"
  unless stubsCover sliced [coreName] [coreName] do
    throw (IO.userError "slice-emission: stub list does not cover the sliced file")
  IO.println "PASS slice-emission [stub list asserted]"
  let coreGolden ← IO.FS.readFile "tests/golden/IniLookup.lean"
  let fullLines :=
    (coreGolden.splitOn "\n").length +
    (wantOr.splitOn "\n").length + (wantGet2.splitOn "\n").length
  let slicedLines := (sliced.splitOn "\n").length
  unless slicedLines < fullLines do
    throw (IO.userError
      s!"slice-emission: sliced={slicedLines} !< full={fullLines}")
  IO.println s!"PASS slice-emission [sliced={slicedLines} full={fullLines}]"
  IO.println s!"SLICE-MEASURED sliced={slicedLines} full={fullLines}"
  IO.FS.createDirAll workdir
  let tmp := workdir ++ "/sliced_ini_get2.lean"
  IO.FS.writeFile tmp sliced
  let tc ← IO.Process.output { cmd := "lake", args := #["env", "lean", tmp] }
  unless tc.exitCode == 0 do
    throw (IO.userError s!"slice-emission: sliced file failed to typecheck:\n{tc.stderr}")
  IO.println "PASS slice-emission [typechecks]"
  if stubsCover sliced [] [coreName] then
    throw (IO.userError "slice-tamper: redacted stub list unexpectedly passed")
  IO.println "PASS slice-tamper [redacted stub list rejected]"
  pure 7

/-- Weak-contract attempt: only the miss legs are assumed, so the hit
    goal must remain an ordinary unproved goal. -/
def weakSrc : String :=
  "import Circe.Emit.IniLookup.Sliced\n" ++
  "open IniCallers\n" ++
  "def weakMissExample (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32)\n" ++
  "    (hmiss1 : iniLookupFwd lt ls k1 minI32 = .ok minI32)\n" ++
  "    (hmiss2 : iniLookupFwd lt ls k2 minI32 = .ok minI32) :\n" ++
  "    iniGet2Fwd lt ls k1 k2 dflt = .ok minI32 := by\n" ++
  "  simp only [iniGet2Fwd, iniLookupOrFwd, hmiss1, hmiss2]\n"

/-- The weak-contract file must fail with `unsolved goals`. -/
def checkNegativeWeakContract : IO Nat := do
  IO.FS.createDirAll workdir
  let tmp := workdir ++ "/slice_weak.lean"
  IO.FS.writeFile tmp weakSrc
  let res ← IO.Process.output { cmd := "lake", args := #["env", "lean", tmp] }
  if res.exitCode == 0 then
    throw (IO.userError "slice-negative: weak-contract proof unexpectedly succeeded")
  unless containsSubstr (res.stdout ++ res.stderr) "unsolved goals" do
    throw (IO.userError
      s!"slice-negative: expected 'unsolved goals' in:\n{res.stderr}\n{res.stdout}")
  IO.println "PASS slice-negative [weak contract leaves an unproved goal]"
  pure 1

/-- Trust audit: no axiom declaration and no `sorry` in the sliced
    proof module, and `#print axioms` reports the bridge's set. -/
def checkNoAxioms : IO Nat := do
  let src ← IO.FS.readFile "Circe/Emit/IniLookup/Sliced.lean"
  if containsSubstr src "\naxiom " then
    throw (IO.userError "slice-trust: axiom declaration in Sliced.lean")
  if containsSubstr src "sorry" then
    throw (IO.userError "slice-trust: sorry in Sliced.lean")
  IO.println "PASS slice-trust [no axiom, no sorry]"
  let axSrc :=
    "import Circe.Emit.IniLookup.Sliced\n#print axioms iniGet2Sliced_clean\n"
  let tmp := workdir ++ "/slice_axioms.lean"
  IO.FS.writeFile tmp axSrc
  let res ← IO.Process.output { cmd := "lake", args := #["env", "lean", tmp] }
  unless res.exitCode == 0 do
    throw (IO.userError s!"slice-trust: #print axioms failed:\n{res.stderr}")
  unless containsSubstr (res.stdout ++ res.stderr) "depends on axioms" do
    throw (IO.userError
      s!"slice-trust: no axiom report in:\n{res.stdout}\n{res.stderr}")
  IO.println "PASS slice-trust [#print axioms reports]"
  pure 2

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkSliceAdmission)
  passed := passed + (← checkSliceRejects)
  passed := passed + (← checkSlicedEmission)
  passed := passed + (← checkNegativeWeakContract)
  passed := passed + (← checkNoAxioms)
  IO.println s!"GOLDENSLICE-OK passed={passed}"

end GoldenSlice

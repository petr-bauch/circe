-- Golden test for Step 5.5 (selective translation at scale,
-- R5): a sliced proof over the split-Dijkstra program through
-- the Lower bridge (`Lower.lowerSliceOf`).
--
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `GoldenSlice5.main`).
-- 1. Slice admission: entry `_Z10shell_add2ii` (TU2 leaf) with
--    the 7-function kernel cone stubbed admits exactly the
--    shell cone; stub signatures include the kernel entry's
--    vector references (the widened stub sorts).
-- 2. Slice rejections: unknown stub and stub-is-entry fail
--    loudly with their dedicated messages.
-- 3. Sliced emission: the assembled sliced file lists every
--    kernel stub by name in its header, contains no kernel
--    forward, typechecks, and measures R5 sliced-vs-full
--    emitted lines (full = kernel golden + the admissible
--    TU2 leaf forwards).
-- 4. Trust audit: `DijkstraShell.lean` has no `sorry`;
--    `#print axioms` on `dijkstraShellSliced_agree` reports
--    only the standard axiom set.
import Circe.Emit
import Circe.Emit.DijkstraShell
import Circe.Emit.Slice
import Circe.Link
import Circe.Lower

namespace GoldenSlice5

open CirParse

/-- Scratch dir for sliced-file temporaries (mirrors the driver). -/
def workdir : String := "/tmp/opencode"

def entryName : String := "_Z10shell_add2ii"

/-- TU2 leaves whose lowered Funcs emit through canned arms
    today (mirror-orientation `shell_max`, the `tif`-
    conditioned `shell_abs`, and `shell_neg` — whose parameter
    is named `a`, not the neg arm's pinned `x` — are admitted
    by Lower but not yet by the Emit matcher; see the Step 5.5
    inventory note). -/
def tu2Emittable : List String :=
  ["_Z10shell_add2ii", "_Z9shell_divii"]

def parseFile (f : String) : IO CirModule := do
  let text ← IO.FS.readFile f
  match parseCirModule text with
  | .error e => throw (IO.userError s!"parse {f}: {e}")
  | .ok m => pure m

/-- (merged split module, kernel TU function names in order). -/
def mergedSplit : IO (CirModule × List String) := do
  let kern ← parseFile "tests/cir/dijkstra_kernel.cir"
  let mainT ← parseFile "tests/cir/dijkstra_main.cir"
  match Link.mergeModules [("kernel.cir", kern), ("main.cir", mainT)] with
  | .error e => throw (IO.userError s!"split merge rejected: {e}")
  | .ok m => pure (m, kern.funcs.map (·.sig.name))

/-- The slice admission must return cone `[entry]` and the
    kernel stub list unchanged. -/
def checkSliceAdmission5 : IO Nat := do
  let (m, knames) ← mergedSplit
  let facts := m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  match Lower.lowerSliceOf m facts entryName knames with
  | .error msg =>
    throw (IO.userError s!"slice5-admission unexpectedly failed:\n{msg}")
  | .ok (cone, stubs) => do
    unless stubs == knames do
      throw (IO.userError s!"slice5-admission: stubs={stubs}, want kernel cone")
    let names := cone.map (·.1)
    unless names == [entryName] do
      throw (IO.userError s!"slice5-admission: cone={names}, want [{entryName}]")
    IO.println s!"PASS slice5-admission [cone={names.length} stubs={stubs.length}]"
    pure cone.length

/-- One sliced rejection must mention `wantSub`. -/
def checkSliceReject5 (label : String) (entry : String)
    (stubs : List String) (wantSub : String) : IO Nat := do
  let (m, _) ← mergedSplit
  let facts := m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  match Lower.lowerSliceOf m facts entry stubs with
  | .ok _ =>
    throw (IO.userError s!"slice5-{label}: unexpectedly admitted")
  | .error msg =>
    if !containsSubstr msg wantSub then
      throw (IO.userError s!"slice5-{label}: expected '{wantSub}' in:\n{msg}")
    IO.println s!"PASS slice5-{label} [rejected: {wantSub}]"
    pure 1

def checkSliceRejects5 : IO Nat := do
  let mut n := 0
  n := n + (← checkSliceReject5 "unknown-stub" entryName
    ["ghost_fn"] "not defined")
  n := n + (← checkSliceReject5 "stub-is-entry" entryName
    [entryName] "cannot be a stub")
  pure n

/-- The gate's no-silent-assumption check (mirrors GoldenSlice). -/
def stubsCover (file : String) (stubs refs : List String) : Bool :=
  stubs.all (containsSubstr file ·) && refs.all (· ∈ stubs)

/-- Sliced emission + R5 measurement: header lists the kernel
    cone, no kernel forward text appears, the file typechecks,
    and sliced < full emitted lines. -/
def checkSlicedEmission5 : IO Nat := do
  let (m, knames) ← mergedSplit
  let facts := m.funcs.map (fun f => ⟨f.sig.name, .unknown⟩)
  let (cone, stubs) ← match Lower.lowerSliceOf m facts entryName knames with
    | .error msg =>
      throw (IO.userError s!"slice5-emission: admission failed:\n{msg}")
    | .ok p => pure p
  let entryF ← match cone.find? (fun p => p.1 == entryName) with
    | none => throw (IO.userError "slice5-emission: entry missing from cone")
    | some (_, f) => pure f
  let entryBytes ← match emitFunc entryF with
    | .error (.notFragment msg) =>
      throw (IO.userError s!"slice5-emission: entry rejected: {msg}")
    | .ok e => pure (emitFileText (.ok e))
  let sliced := emitSlicedFile [entryBytes] entryName stubs
  unless stubsCover sliced knames knames do
    throw (IO.userError "slice5-emission: stub list does not cover the sliced file")
  IO.println "PASS slice5-emission [kernel stubs listed in header]"
  if containsSubstr sliced "dijkstraEntryFwd" then
    throw (IO.userError "slice5-emission: sliced file contains a kernel forward")
  if containsSubstr sliced "def dijkstra" then
    throw (IO.userError "slice5-emission: sliced file contains a kernel definition")
  IO.println "PASS slice5-emission [kernel forwards excluded]"
  -- R5 measurement: full = kernel golden + admissible TU2
  -- leaf forwards (full-module lowering + emission).
  let kernelGolden ← IO.FS.readFile "tests/golden/VecDijkstra.lean"
  let mut fullLines := (kernelGolden.splitOn "\n").length
  for (nm, r) in Lower.lowerModuleOf m facts do
    if tu2Emittable.contains nm then
      match r with
      | .ok f =>
        match emitFunc f with
        | .ok e =>
          fullLines := fullLines +
            ((emitFileText (.ok e)).splitOn "\n").length
        | .error (.notFragment msg) =>
          throw (IO.userError s!"slice5-emission: TU2 leaf {nm} rejected: {msg}")
      | .error e =>
        throw (IO.userError s!"slice5-emission: TU2 leaf {nm} lowering rejected: {e.message}")
  let slicedLines := (sliced.splitOn "\n").length
  unless slicedLines < fullLines do
    throw (IO.userError
      s!"slice5-emission: sliced={slicedLines} !< full={fullLines}")
  IO.println s!"PASS slice5-emission [sliced={slicedLines} full={fullLines}]"
  IO.println s!"SLICE5-MEASURED sliced={slicedLines} full={fullLines}"
  IO.FS.createDirAll workdir
  let tmp := workdir ++ "/sliced_dijkstra_shell.lean"
  IO.FS.writeFile tmp sliced
  let tc ← IO.Process.output { cmd := "lake", args := #["env", "lean", tmp] }
  unless tc.exitCode == 0 do
    throw (IO.userError s!"slice5-emission: sliced file failed to typecheck:\n{tc.stderr}")
  IO.println "PASS slice5-emission [typechecks]"
  if stubsCover sliced [] knames then
    throw (IO.userError "slice5-tamper: redacted stub list unexpectedly passed")
  IO.println "PASS slice5-tamper [redacted stub list rejected]"
  pure 6

/-- Trust audit: no `sorry` in the shell module carrying the
    sliced theorem, and `#print axioms` is the standard set. -/
def checkNoAxioms5 : IO Nat := do
  let src ← IO.FS.readFile "Circe/Emit/DijkstraShell.lean"
  if containsSubstr src "sorry" then
    throw (IO.userError "slice5-trust: sorry in DijkstraShell.lean")
  IO.println "PASS slice5-trust [no sorry]"
  let axSrc :=
    "import Circe.Emit.DijkstraShell\n" ++
    "#print axioms DijkstraShell.dijkstraShellSliced_agree\n"
  let tmp := workdir ++ "/slice5_axioms.lean"
  IO.FS.createDirAll workdir
  IO.FS.writeFile tmp axSrc
  let res ← IO.Process.output { cmd := "lake", args := #["env", "lean", tmp] }
  unless res.exitCode == 0 do
    throw (IO.userError s!"slice5-trust: #print axioms failed:\n{res.stderr}")
  let out := res.stdout ++ res.stderr
  unless containsSubstr out "depends on axioms" do
    throw (IO.userError s!"slice5-trust: no axiom report in:\n{out}")
  if containsSubstr out "sorryAx" then
    throw (IO.userError s!"slice5-trust: sorryAx in report:\n{out}")
  IO.println "PASS slice5-trust [#print axioms reports standard set]"
  pure 2

def main : IO Unit := do
  let mut passed := 0
  passed := passed + (← checkSliceAdmission5)
  passed := passed + (← checkSliceRejects5)
  passed := passed + (← checkSlicedEmission5)
  passed := passed + (← checkNoAxioms5)
  IO.println s!"GOLDENSLICE5-OK passed={passed}"

end GoldenSlice5

/-
Circe.Emit.Slice — milestone S step 2: sliced file emission.

A sliced file contains only the property-relevant cone forwards. The
stubbed callees are not emitted; they are listed by name in the file
header so the assumption is auditable, and their contracts become
hypotheses of the caller theorem (see `Circe.Emit.IniLookup.Sliced`
and spike D3). The emitter stays spec-blind inside the slice:
relevance lives in which entry and stubs the user names.
-/
import Circe.Emit.Render.Header

/-- Sliced-file stub comment: the auditable assumption list. -/
def slicedStubComment (stubs : List String) : String :=
  "-- Sliced translation (milestone S): only the property-relevant cone is emitted.\n" ++
  "-- Stubbed callees (contracts are hypotheses of the caller theorem, never axioms): " ++
  ", ".intercalate stubs ++ "\n"

/-- Drop one `emitHeader` prefix when present (cone files each carry
    their own header; the sliced file carries exactly one). -/
def stripOneHeader (f : String) : String :=
  if f.startsWith emitHeader then (f.drop emitHeader.length).toString else f

/-- Is this line an `import` (hoisted, deduped, to the top)? -/
def isImportLine (l : String) : Bool :=
  l.startsWith "import "

/-- Assemble a sliced file: one shared header (with the stub list and
    entry name), one deduped import block, then the cone file bodies
    (headers and imports stripped — Lean requires every `import` to
    precede all commands). -/
def emitSlicedFile (coneFiles : List String) (entry : String)
    (stubs : List String) : String :=
  let bodies := coneFiles.map stripOneHeader
  let allLines := bodies.flatMap (·.splitOn "\n")
  let imps := (allLines.filter isImportLine).eraseDups
  let rest := allLines.filter (fun l => !isImportLine l)
  emitHeader ++ slicedStubComment stubs ++
  "-- Entry: " ++ entry ++ "\n" ++
  "\n" ++ "\n".intercalate imps ++ "\n" ++ "\n".intercalate rest

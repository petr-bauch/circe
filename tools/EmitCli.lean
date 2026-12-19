-- `circe-emit`: the user-facing emission CLI (frontend MVP).
--
-- Usage:
--   lake exe circe-emit -- --in <file.cir> [<file2.cir> ...]
--     --out <file.lean> [--func <name>]
--
-- Reads raw CIRGen text, lowers every defined function through
-- `Lower.lowerModule` (the compositional pipeline; the old
-- `validateModule` gate stays as the test oracle only), and
-- writes the selected function's emitted Lean file. Repeat
-- `--in` (Step 5.1) for a multi-file program: the inputs are
-- merged by `Circe.Link.mergeModules` (declarations resolve
-- against definitions in sibling files; duplicates, signature
-- mismatches, and called-but-undefined symbols reject by
-- name) and lowered through `Lower.lowerModuleOf`; the
-- one-file path is unchanged. Oracle facts:
-- repeatable `--fact name=verdict` flags win; every defined
-- function without one defaults to `.unknown` (the N4a precedent
-- — pure by-value functions need no aliasing fact; shape
-- validation still enforces everything). `--func` picks one
-- definition out of a multi-def module; with a single definition
-- it is optional. Anything outside the admitted subset rejects
-- loudly with the gate's dedicated message (never silently
-- modeled). Same `emitFunc` path as `tools/GenOut.lean` (single
-- source of truth); the user writes their own spec + proof
-- against the output (see `examples/hello/`).
import Circe.Validator
import Circe.Emit
import Circe.Lower
import Circe.CirParse
import Circe.Link

open CirParse

/-- `--flag value` lookup. -/
def getArg : List String → String → Option String
  | [], _ => none
  | [_], _ => none
  | f :: v :: rest, flag =>
    if f == flag then some v else getArg (v :: rest) flag

/-- All `--flag value` occurrences. -/
def getArgs : List String → String → List String
  | [], _ => []
  | [_], _ => []
  | f :: v :: rest, flag =>
    if f == flag then v :: getArgs rest flag else getArgs (v :: rest) flag

def usage : String :=
  "usage: circe-emit -- --in <file.cir> [--in <file2.cir> ...] --out <file.lean> [--func <name>] [--fact <name>=<unknown|noalias|mayAlias>]..."

/-- `name=verdict` flag value. -/
def parseFact (s : String) : IO OracleFact := do
  match s.splitOn "=" with
  | [n, v] =>
    match parseVerdict v with
    | some verdict => pure ⟨n, verdict⟩
    | none => throw (IO.userError s!"circe-emit: bad --fact '{s}'\n{usage}")
  | _ => throw (IO.userError s!"circe-emit: bad --fact '{s}'\n{usage}")

/-- Append synthetic `unknown` facts for defined functions
    without an explicit `--fact` (the N4a precedent). -/
def withDefaultFacts (facts : List OracleFact)
    (funcs : List CirFunc) : List OracleFact :=
  funcs.foldl (fun acc f =>
    if acc.any (fun g => g.funcName == f.sig.name) then acc
    else ⟨f.sig.name, .unknown⟩ :: acc) facts

def main (args : List String) : IO Unit := do
  let inFs := getArgs args "--in"
  let some outF := getArg args "--out" | throw (IO.userError usage)
  if inFs.isEmpty then throw (IO.userError usage)
  let mut facts : List OracleFact := []
  for fs in getArgs args "--fact" do
    facts := (← parseFact fs) :: facts
  -- Default: `.unknown` for every defined function without an
  -- explicit fact (the N4a precedent — pure by-value functions
  -- have no single-ref params, so the module default cannot kick
  -- in; shape validation still enforces everything).
  let results :=
    if inFs.length == 1 then do
      let inF := inFs.head!
      let text ← IO.FS.readFile inF
      let mod ← match parseCirModule text with
        | .error e => throw (IO.userError
            s!"circe-emit: rejected:\nmodule: [outOfSubset] out-of-subset: parse failed: {e}")
        | .ok m => pure m
      pure (Lower.lowerModule text (withDefaultFacts facts mod.funcs))
    else do
      -- Multi-file (Step 5.1): parse each input, link-merge,
      -- reject called-but-undefined symbols by name, lower.
      let mut tus : List (String × CirModule) := []
      for inF in inFs do
        let text ← IO.FS.readFile inF
        let mod ← match parseCirModule text with
          | .error e => throw (IO.userError
              s!"circe-emit: rejected:\nmodule: [outOfSubset] out-of-subset: parse failed: {e} (in {inF})")
          | .ok m => pure m
        tus := tus ++ [(inF, mod)]
      let merged ← match Link.mergeModules tus with
        | .error e => throw (IO.userError s!"circe-emit: link rejected:\n{e}")
        | .ok m => pure m
      let undef := Link.undefinedCalled merged
      if !undef.isEmpty then
        throw (IO.userError
          s!"circe-emit: link rejected:\nundefined symbol(s) called but defined in no input module: {undef}")
      pure (Lower.lowerModuleOf merged (withDefaultFacts facts merged.funcs))
  let results ← results
  let errs := results.filterMap fun (name, res) =>
    match res with
    | .error rej =>
      some s!"{name}: [{(repr rej.code).pretty}] {rej.message}"
    | .ok _ => none
  if !errs.isEmpty then
    throw (IO.userError ("circe-emit: rejected:\n" ++ "\n".intercalate errs))
  let oks := results.filterMap fun (name, res) =>
    match res with
    | .ok f => some (name, f)
    | .error _ => none
  let (name, f) ← match getArg args "--func" with
    | some want =>
      match oks.find? (fun (n, _) => n == want) with
      | some p => pure p
      | none => throw (IO.userError
          s!"circe-emit: no validated function '{want}' (have: {oks.map (·.1)})")
    | none =>
      match oks with
      | [p] => pure p
      | _ => throw (IO.userError
          s!"circe-emit: --func required (module defines: {oks.map (·.1)})")
  match emitFunc f with
  | .error (.notFragment msg) =>
    throw (IO.userError s!"circe-emit: rejected: {msg}")
  | .ok e =>
    IO.FS.writeFile outF (emitFileText (.ok e))
    IO.println s!"circe-emit: {name} → {outF}"

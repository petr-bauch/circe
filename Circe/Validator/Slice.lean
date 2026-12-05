/-
Circe.Validator.Slice — milestone S step 1: call-graph slicing with
stubbed callees (spike D3 trust rule).

A slice is an entry function plus an explicit stub cut-set. The cone
is the transitive call closure from the entry that does not cross a
stub: stubbed callees are boundary nodes whose contracts become
hypotheses of the caller theorem — never axioms, never silently
assumed. The emitter lists every stubbed name in the emitted file
header, and the gate asserts the list (see `Circe.Emit.Slice`).

Validation reuses the existing pipeline: phase-1 `validate` for cone
members, then the generic-caller fixpoint (`runGenericPhase`) with
synthesized stub `Func`s (signature-only, body `.skip`) satisfying
the callee-admission check by signature. Stub signatures are
restricted to the generic-caller sorts (scalar ints and whole
`string_view`s in, scalar int out); anything else is a loud error.
-/
import Circe.Parser
import Circe.Oracle
import Circe.CoreIR
import Circe.Validator.Caller
import Circe.Validator.Features
import Circe.Validator.Gate

/-- Call-graph cone from `entry` that does not cross a stub.
    Fuel-bounded by `funcs.length + 1` (a DAG walk visits each
    function at most once); exhaustion returns what was visited. -/
def sliceConeAux (funcs : List RawFunc) (stubs : List String) :
    List String → List String → Nat → List String
  | [], visited, _ => visited.reverse
  | _ :: _, visited, 0 => visited.reverse
  | front, visited, fuel + 1 =>
    match front with
    | [] => visited.reverse
    | nm :: rest =>
      if nm ∈ visited then sliceConeAux funcs stubs rest visited fuel
      else if nm ∈ stubs then sliceConeAux funcs stubs rest visited fuel
      else match funcs.find? (fun r => r.name == nm) with
        | none => sliceConeAux funcs stubs rest (nm :: visited) fuel
        | some raw =>
          let cs := calledFuncs raw.text
          let fresh := cs.filter (fun c =>
            !(c ∈ visited) && !(c ∈ rest) && !(c ∈ stubs))
          sliceConeAux funcs stubs (rest ++ fresh) (nm :: visited) fuel

/-- Cone member order is BFS from the entry (deterministic). -/
def sliceCone (funcs : List RawFunc) (entry : String)
    (stubs : List String) : List String :=
  sliceConeAux funcs stubs [entry] [] (funcs.length + 1)

/-- Signature-only stub `Func` for an untranslated callee: parameter
    and return types mirror the `RawFunc` signature through the
    generic-caller sorts; the body is `.skip` (never evaluated — the
    stub only satisfies the arity/type check in `doCall`). -/
def stubFuncOfRaw (raw : RawFunc) : Except String Func := do
  let mut args : List Param := []
  let mut i : Nat := 0
  for p in raw.params do
    match paramInfo p with
    | none =>
      throw s!"slice: stub '{raw.name}' has unsupported parameter type '{p.ctype}' (sliced stubs admit scalar ints and whole string_views only)"
    | some (ty, _, role) =>
      args := args ++ [{ name := s!"p{i}", ty := ty, role := role }]
    i := i + 1
  match callerRetTy raw.ret with
  | none =>
    throw s!"slice: stub '{raw.name}' has unsupported return type '{raw.ret}' (scalar ints only)"
  | some (ty, _) => pure ⟨raw.name, args, ty, .skip⟩

/-- Sliced validation: admit the cone of `entry` with `stubs` as
    signature-only callees. Returns the admitted cone `Func`s (in cone
    order) plus the stub list. Every failure is a dedicated message
    (never a silent default). -/
def validateSlice (text : String) (facts : List OracleFact)
    (entry : String) (stubs : List String) :
    Except String (List (String × Func) × List String) := do
  let some ir := parseModule text
    | throw "slice: parse failed: no `cir.func` signature found"
  let defs := ir.funcs.filter isFuncDef
  unless defs.any (fun r => r.name == entry) do
    throw s!"slice: entry '{entry}' is not defined in the module"
  if entry ∈ stubs then
    throw s!"slice: entry '{entry}' cannot be a stub"
  let mut seen : List String := []
  for s in stubs do
    if s ∈ seen then
      throw s!"slice: duplicate stub '{s}'"
    seen := s :: seen
    unless defs.any (fun r => r.name == s) do
      throw s!"slice: stub '{s}' is not defined in the module (a stubbed callee must be defined so its signature can be checked)"
  let cone := sliceCone defs entry stubs
  if !(cone.contains entry) then
    throw s!"slice: entry '{entry}' missing from its own cone (internal error)"
  for nm in cone do
    unless defs.any (fun r => r.name == nm) do
      throw s!"slice: '{nm}' calls unknown function (callee must be defined in the module or listed as a stub)"
  let coneRaws := defs.filter (fun r => r.name ∈ cone)
  let mut stubFuncs : List (String × Func) := []
  for s in stubs do
    match defs.find? (fun r => r.name == s) with
    | none =>
      throw s!"slice: stub '{s}' is not defined in the module (internal error)"
    | some raw =>
      let f ← stubFuncOfRaw raw
      stubFuncs := stubFuncs ++ [(s, f)]
  let mut phase1 : List (String × Validation) := []
  for raw in coneRaws do
    let v : Validation :=
      match lookupOracle facts raw.name with
      | none =>
        if raw.params.any (fun p => isPtrType p.ctype && p.singleRef) ||
            (oracleParams raw).length == 1 then
          validate raw ⟨raw.name, .unknown⟩
        else
          reject raw.name .outOfSubset
            s!"out-of-subset: function '{raw.name}' is defined but has no oracle fact (wiring error; refusing to translate)"
      | some fact => validate raw fact
    phase1 := phase1 ++ [(raw.name, v)]
  let results0 := phase1 ++ stubFuncs.map (fun p => (p.1, .ok p.2))
  let finalRes := runGenericPhase defs results0
  let mut out : List (String × Func) := []
  let mut errs : List String := []
  for nm in cone do
    match finalRes.find? (fun p => p.1 == nm) with
    | none => errs := errs ++ [s!"slice: '{nm}' missing from validation results (internal error)"]
    | some (_, .ok f) => out := out ++ [(nm, f)]
    | some (_, .error rej) =>
      errs := errs ++ [s!"{nm}: [{(repr rej.code).pretty}] {rej.message}"]
  if !errs.isEmpty then
    throw ("slice: cone admission failed:\n" ++ "\n".intercalate errs)
  pure (out, stubs)

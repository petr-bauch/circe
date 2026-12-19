/-
Circe.Link — Step 5.1: multi-file linking at the CIR-module
level.

`mergeModules` takes parsed translation units (file label +
`CirModule`) and produces one merged `CirModule` the existing
pipeline (`Lower.lowerModuleOf`) consumes unchanged:

- internal-linkage functions (`static`, linkage word
  `internal`) are qualified per TU (`<name>_tu<i>`) in
  signatures, declarations, body call targets, and recorded
  signature text — two TUs may both define `@_ZL5twicei`;
- duplicate external definitions reject by name, except
  identical comdat (`linkonce_odr`) instantiations, which
  dedupe to the first (the ODR rule CIRGen itself relies on);
- declarations resolve against definitions in any TU:
  a signature mismatch (arity, return, parameter types or
  ref flags) rejects naming both sides; a declaration with
  no definition stays in the merged `decls` for the CLI's
  dedicated undefined-symbol diagnostic;
- module type tables merge (conflicting aliases reject) and
  `cir.global` names union.

Single-file lowering never calls this: `lowerModule` keeps
its exact prior behavior, declarations aside.
-/
import Circe.CirParse
import Circe.CirNorm

namespace Link

open CirParse

/-- Does a linkage string carry the word `internal`? -/
def isInternalLinkage (s : String) : Bool :=
  (" " ++ s ++ " ").contains " internal "

/-- Comdat/linkonce instantiation (dedupe-eligible)? -/
def isComdatLinkage (s : String) : Bool :=
  s.contains "linkonce_odr" || s.contains "comdat" ||
  s.contains "linkonce"

/-- Rename map application to one token (`@old` → `@new`). -/
def renameTok (ren : List (String × String)) (t : CirTok) : CirTok :=
  match t with
  | .at s =>
    match ren.find? (fun p => p.1 == s) with
    | some (_, n) => .at n
    | none => t
  | _ => t

def renameHead (ren : List (String × String)) (h : HeadClause) :
    HeadClause :=
  match h with
  | .tok t => .tok (renameTok ren t)
  | .dict es => .dict (es.map (List.map (renameTok ren)))

mutual
def renameOp (ren : List (String × String)) : CirOp → CirOp
  | ⟨result, name, line, head, regions⟩ =>
    ⟨result, name, line,
      head.map (renameHead ren),
      regions.map (renameRegion ren)⟩
termination_by op => sizeOf op

def renameRegion (ren : List (String × String)) : CirRegion →
    CirRegion
  | ⟨kind, labels, ops⟩ =>
    ⟨kind, labels, ops.map (renameOp ren)⟩
termination_by r => sizeOf r
end

/-- Apply a rename map to a whole function: signature name,
    recorded signature text (`@old` occurrences), and body
    call targets. -/
def renameFunc (ren : List (String × String)) (f : CirFunc) :
    CirFunc :=
  let name' := match ren.find? (fun p => p.1 == f.sig.name) with
    | some (_, n) => n
    | none => f.sig.name
  let text' := ren.foldl (fun t p =>
    String.intercalate ("@" ++ p.2) (t.splitOn ("@" ++ p.1)))
    f.sig.text
  ⟨⟨name', f.sig.params, f.sig.ret, text'⟩, f.linkage,
    f.body.map (renameOp ren), f.types⟩

/-- Qualify one TU's internal-linkage names with `_tu<i>`. -/
def qualifyInternals (idx : Nat) (m : CirModule) : CirModule :=
  let internals :=
    (m.funcs.filter (fun f => isInternalLinkage f.linkage)).map
      (fun f => (f.sig.name, f.sig.name ++ "_tu" ++ toString idx)) ++
    (m.decls.filter (fun d => isInternalLinkage d.linkage)).map
      (fun d => (d.sig.name, d.sig.name ++ "_tu" ++ toString idx))
  let ren := internals.eraseDups
  { m with
    funcs := m.funcs.map (renameFunc ren),
    decls := m.decls.map (fun d =>
      let n' := match ren.find? (fun p => p.1 == d.sig.name) with
        | some (_, n) => n
        | none => d.sig.name
      ⟨⟨n', d.sig.params, d.sig.ret, d.sig.text⟩, d.linkage,
        d.variadic⟩) }

/-- Signature compatibility between a declaration and a
    definition: arity, return type, parameter types, and
    parameter reference/noalias flags (names excluded —
    declarations carry none). -/
def sigCompatible (d f : RawFunc) : Bool :=
  d.params.length == f.params.length &&
  d.ret == f.ret &&
  d.params.map (·.ctype) == f.params.map (·.ctype) &&
  d.params.map (·.singleRef) == f.params.map (·.singleRef) &&
  d.params.map (·.noalias) == f.params.map (·.noalias)

/-- All `@name` targets mentioned in a head (call targets —
    plus any global references; callers intersect with the
    declaration set). -/
def headAtNames : List HeadClause → List String
  | [] => []
  | .tok (.at s) :: rest => s :: headAtNames rest
  | .tok _ :: rest => headAtNames rest
  | .dict es :: rest =>
    es.flatMap (List.filterMap (fun t =>
      match t with | .at s => some s | _ => none)) ++
    headAtNames rest

mutual
/-- All `@name` targets mentioned in one op. -/
def bodyAtOp : CirOp → List String
  | ⟨_, _, _, head, regions⟩ =>
    headAtNames head ++ regions.flatMap bodyAtRegion
termination_by op => sizeOf op

def bodyAtRegion : CirRegion → List String
  | ⟨_, _, ops⟩ => ops.flatMap bodyAtOp
termination_by r => sizeOf r
end

/-- All `@name` targets mentioned in a body. -/
def bodyAtNames (ops : List CirOp) : List String :=
  ops.flatMap bodyAtOp

/-- Declared-but-undefined names actually called from the
    merged definitions (the CLI's undefined-symbol set). -/
def undefinedCalled (m : CirModule) : List String :=
  let called := m.funcs.flatMap (fun f => bodyAtNames f.body)
  (m.decls.filter (fun d => !d.variadic)).map (·.sig.name) |>.filter
    (fun n => called.contains n) |>.eraseDups

/-- Merge translation units `(file label, module)` into one
    module. Every failure names the offending symbol and the
    files involved; nothing is silently dropped. -/
def mergeModules (tus : List (String × CirModule)) :
    Except String CirModule := do
  if tus.isEmpty then
    throw "link: no input modules"
  let qualified := tus.zipIdx.map (fun ((label, m), i) =>
    (label, qualifyInternals i m))
  -- Pass 1: definitions (dedupe identical comdat, reject dups).
  let mut defs : List (String × String × CirFunc) := []
  let mut types : CirTypeTable := []
  let mut globals : List String := []
  for (label, m) in qualified do
    for (an, ty) in m.types do
      match types.find? (fun p => p.1 == an) with
      | none => types := types ++ [(an, ty)]
      | some (_, ty0) =>
        if ty0 != ty then
          throw s!"link: type alias '!{an}' disagrees between inputs (\"{ty0}\" vs \"{ty}\" in {label})"
    for g in m.globals do
      if !(globals.contains g) then
        globals := globals ++ [g]
    for f in m.funcs do
      match defs.find? (fun p => p.2.1 == f.sig.name) with
      | none =>
        defs := defs ++ [(label, (f.sig.name, f))]
      | some (label0, (_, g)) =>
        if isComdatLinkage f.linkage && isComdatLinkage g.linkage &&
            CirNorm.renderNormFunc f == CirNorm.renderNormFunc g then
          pure ()
        else
          throw s!"link: duplicate definition of '{f.sig.name}' in {label0} and {label} (only identical comdat instantiations may repeat)"
  -- Pass 2: declarations against the merged definitions.
  let mut unresolved : List CirDecl := []
  for (label, m) in qualified do
    for d in m.decls do
      match defs.find? (fun p => p.2.1 == d.sig.name) with
      | none =>
        if !(unresolved.any (fun u => u.sig.name == d.sig.name)) then
          unresolved := unresolved ++ [d]
        else pure ()
      | some (dlabel, (_, f)) =>
        if sigCompatible d.sig f.sig then
          pure ()
        else
          throw s!"link: declaration of '{d.sig.name}' in {label} does not match its definition in {dlabel} (arity/return/parameter types or ref flags differ)"
  pure ⟨defs.map (fun p => p.2.2), types, globals, unresolved⟩

end Link

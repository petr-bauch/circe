/-
Circe.CirNorm — canonicalising AST pass (Step 1 of the robustness plan).

Takes the structural parse (`Circe.CirParse`) to a canonical form:
SSA values numbered `%v0, …` by definition order (params first, then
results in walk order, scope-correct across regions), block labels to
`^l0, …`, attribute-dictionary entries sorted by rendered text, and
`loc(...)` / `loop_id` / `loop_hints` erased (the parser already
drops them). Rendering (`renderNormFunc`) is the comparison key for
the parity suite: same program under renaming/comment drift
normalises to identical text, and normalisation is idempotent.

Unbound SSA or label uses fail loudly — every use must resolve in
the scope stack. Step 2 builds lowering on this form.
-/
import Circe.CirParse

namespace CirNorm

open CirParse

/-- Normalisation state: a fresh counter, a scope stack of
    `(old, new)` renames (innermost first), and label renames. -/
structure NormSt where
  next : Nat
  scopes : List (List (String × String))
  labels : List (String × String)
  deriving Repr

/-- Fresh value name. -/
def freshVal (st : NormSt) : NormSt × String :=
  (⟨st.next + 1, st.scopes, st.labels⟩, s!"v{st.next}")

/-- Fresh label name. -/
def freshLabel (st : NormSt) : NormSt × String :=
  (⟨st.next + 1, st.scopes, st.labels⟩, s!"l{st.next}")

/-- Resolve an SSA use through the scope stack (innermost first). -/
def lookupVal : List (List (String × String)) → String → Option String
  | [], _ => none
  | sc :: rest, k =>
    match sc.find? (fun p => p.1 == k) with
    | some (_, v) => some v
    | none => lookupVal rest k

/-- Resolve a label use. -/
def lookupLabel (st : NormSt) (s : String) : Option String :=
  match st.labels.find? (fun p => p.1 == s) with
  | some (_, v) => some v
  | none => none

/-- Rewrite SSA and label tokens; anything else passes through. -/
def normToks (st : NormSt) : List CirTok → Except String (List CirTok)
  | [] => .ok []
  | .pct s :: rest =>
    match lookupVal st.scopes s with
    | none => .error s!"cir-norm: unbound SSA use '%{s}'"
    | some v => match normToks st rest with
      | .error e => .error e
      | .ok ts => .ok (.pct v :: ts)
  | .caret s :: rest =>
    match lookupLabel st s with
    | none => .error s!"cir-norm: unbound label use '^{s}'"
    | some v => match normToks st rest with
      | .error e => .error e
      | .ok ts => .ok (.caret v :: ts)
  | t :: rest =>
    match normToks st rest with
    | .error e => .error e
    | .ok ts => .ok (t :: ts)

/-- Rewrite one head clause; dict entries are sorted by rendered text. -/
def normClause (st : NormSt) : HeadClause → Except String HeadClause
  | .tok t => match normToks st [t] with
    | .error e => .error e
    | .ok [t'] => .ok (.tok t')
    | .ok _ => .error "cir-norm: impossible token rewrite"
  | .dict es =>
    match es.mapM (normToks st) with
    | .error e => .error e
    | .ok es' =>
      .ok (.dict (es'.toArray.qsort (fun a b => renderToks a < renderToks b)).toList)

/-- Fresh names for a label binder list, threading state. -/
def freshLabels : NormSt → List String → Except String (NormSt × List String)
  | st, [] => .ok (st, [])
  | st, l :: ls =>
    let (st1, v) := freshLabel st
    match freshLabels { st1 with labels := (l, v) :: st1.labels } ls with
    | .error e => .error e
    | .ok (st2, vs) => .ok (st2, v :: vs)

/-- Bind an op result in the innermost scope (pure helper). -/
def bindResult (st : NormSt) : Option String → Except String (NormSt × Option String)
  | none => .ok (st, none)
  | some s =>
    let (st1, v) := freshVal st
    match st1.scopes with
    | [] => .error "cir-norm: no scope for result binder"
    | sc :: rest => .ok ({ st1 with scopes := ((s, v) :: sc) :: rest }, some v)

mutual
/-- Normalise one op: rename the result binder, rewrite the head,
    normalise nested regions. -/
def normOp : NormSt → CirOp → Except String (NormSt × CirOp)
  | st, ⟨res, n, ln, h, rs⟩ =>
    match bindResult st res with
    | .error e => .error e
    | .ok (st1, res') =>
      match h.mapM (normClause st1) with
      | .error e => .error e
      | .ok h' => match normRegions st1 rs with
        | .error e => .error e
        | .ok (st2, rs') => .ok (st2, ⟨res', n, ln, h', rs'⟩)
termination_by _ op => sizeOf op
/-- Normalise a region list. -/
def normRegions : NormSt → List CirRegion →
    Except String (NormSt × List CirRegion)
  | st, [] => .ok (st, [])
  | st, r :: rs => match normRegion st r with
    | .error e => .error e
    | .ok (st1, r') => match normRegions st1 rs with
      | .error e => .error e
      | .ok (st2, rs') => .ok (st2, r' :: rs')
termination_by _ rs => sizeOf rs
/-- Normalise one region: fresh labels, body under a pushed scope. -/
def normRegion : NormSt → CirRegion →
    Except String (NormSt × CirRegion)
  | st, ⟨k, labs, ops⟩ =>
    match freshLabels st labs with
    | .error e => .error e
    | .ok (st1, labs') =>
      let stScope : NormSt := ⟨st1.next, [] :: st1.scopes, st1.labels⟩
      match normOps stScope ops with
      | .error e => .error e
      | .ok (st2, ops') =>
        .ok (⟨st2.next, st1.scopes, st2.labels⟩, ⟨k, labs', ops'⟩)
termination_by _ r => sizeOf r
/-- Normalise an op list. -/
def normOps : NormSt → List CirOp →
    Except String (NormSt × List CirOp)
  | st, [] => .ok (st, [])
  | st, op :: ops => match normOp st op with
    | .error e => .error e
    | .ok (st1, op') => match normOps st1 ops with
      | .error e => .error e
      | .ok (st2, ops') => .ok (st2, op' :: ops')
termination_by _ ops => sizeOf ops
end

/-- Fresh names for params in order (pure: no failures). -/
def freshParams : NormSt → List RawParam →
    NormSt × List (RawParam × String)
  | st, [] => (st, [])
  | st, p :: ps =>
    let (st1, v) := freshVal st
    let (st2, rest) := freshParams st1 ps
    (st2, (p, v) :: rest)

/-- Normalise one function: params first, then the body. -/
def normFunc (f : CirFunc) : Except String CirFunc :=
  let (st1, named) := freshParams ⟨0, [], []⟩ f.sig.params
  let scope := named.map (fun (p, v) => (p.name, v))
  let params := named.map (fun (p, v) => ⟨v, p.ctype, p.noalias, p.singleRef⟩)
  let stScope : NormSt := ⟨st1.next, [scope], st1.labels⟩
  match normOps stScope f.body with
  | .error e => .error e
  | .ok (_, ops) =>
    .ok ⟨⟨f.sig.name, params, f.sig.ret, f.sig.text⟩, f.linkage, ops,
      f.types⟩

/-- Normalise a whole module (funcs keep their threaded type table). -/
def normModule (m : CirModule) : Except String CirModule :=
  match m.funcs.mapM normFunc with
  | .error e => .error e
  | .ok fs => .ok ⟨fs, m.types, m.globals, m.decls⟩

/-! ## Canonical rendering (comparison key) -/

/-- Indentation. -/
def ind (d : Nat) : String :=
  String.ofList (List.replicate (d * 2) ' ')

mutual
/-- Render one op canonically. -/
def renderNormOp : Nat → CirOp → String
  | d, ⟨res, n, _, h, rs⟩ =>
    let resStr := match res with | none => "" | some s => s!"%{s} = "
    let head := renderHead h
    let base := ind d ++ resStr ++ n ++ (if head == "" then "" else " " ++ head)
    match renderNormRegions (d + 1) rs with
    | "" => base
    | regs => base ++ "\n" ++ regs
termination_by _ op => sizeOf op
/-- Render a region list canonically (newline-separated). -/
def renderNormRegions : Nat → List CirRegion → String
  | _, [] => ""
  | d, r :: rs =>
    let here := renderNormRegion d r
    match renderNormRegions d rs with
    | "" => here
    | rest => here ++ "\n" ++ rest
termination_by _ rs => sizeOf rs
/-- Render one region canonically. -/
def renderNormRegion : Nat → CirRegion → String
  | d, ⟨k, labs, ops⟩ =>
    let open_ := ind d ++ "{" ++ (if k == "" then "" else ":" ++ k)
    let labsStr := "".intercalate
      (labs.map (fun l => "\n" ++ ind (d + 1) ++ s!"^{l}:"))
    open_ ++ labsStr ++ renderNormOps (d + 1) ops ++ "\n" ++ ind d ++ "}"
termination_by _ r => sizeOf r
/-- Render an op list canonically (each on its own line). -/
def renderNormOps : Nat → List CirOp → String
  | _, [] => ""
  | d, op :: ops =>
    let here := "\n" ++ renderNormOp d op
    here ++ renderNormOps d ops
termination_by _ ops => sizeOf ops
end
/-- Render one function canonically. -/
def renderNormFunc (f : CirFunc) : String :=
  let params := ", ".intercalate
    (f.sig.params.map (fun p => s!"%{p.name}:{p.ctype}"))
  let head := s!"func {f.sig.name}({params}) -> {f.sig.ret}"
  f.body.foldl (fun acc op => acc ++ "\n" ++ renderNormOp 1 op) head

end CirNorm

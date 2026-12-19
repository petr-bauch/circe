/-
Circe.Lower.Body.Acc — arg-slot pre-scan and the fused M2b `Acc`
leaf emission (relocated from `Circe.Lower.Body` for the line
budget; behavior-preserving).
-/
import Circe.Lower.Sig
import Circe.Lower.Shape
import Circe.Lower.Frag
import Circe.CirParse

namespace Lower

open CirParse

/-- Index of a name in a list, if present. -/
def indexOfName : List String → String → Option Nat
  | [], _ => none
  | n :: rest, s =>
    if n == s then some 0
    else match indexOfName rest s with
    | none => none
    | some i => some (i + 1)

/-- Pre-scan: slot name → arg index for stores of `%argK` (first wins).
    Order-independent naming for `%arg` uses anywhere. -/
def collectArgSlots (f : CirFunc) : List (String × Nat) :=
  let allocs := f.allOps.filterMap fun op =>
    match op.name, op.result, headFirstStr op.head with
    | "cir.alloca", some res, some name => some (res, name)
    | _, _, _ => none
  let rec go : List CirOp → List (String × Nat) → List (String × Nat)
    | [], acc => acc.reverse
    | op :: rest, acc =>
      if op.name != "cir.store" then go rest acc
      else match headPctToks op.head with
        | [v, s] =>
          match allocs.find? (fun p => p.1 == s),
                indexOfName (f.sig.params.map (·.name)) v with
          | some (_, slot), some i =>
            if acc.any (fun p => p.2 == i) then go rest acc
            else go rest ((slot, i) :: acc)
          | _, _ => go rest acc
        | _ => go rest acc
  go f.allOps []

/-- Fused M2b leaf emission (complete `Func`). The `this` pointer
    erases to an owned `i32` word: the ctor drops it (field-init
    `0`), `add` names the delta from its spill, `get` reads the
    field word, the trivial dtor threads an opaque word through.
    Names mirror the canonicals exactly, as the old gate does. -/
def lowerAccLeafFull (f : CirFunc) : Option Func :=
  let aname (i : Nat) : Option String :=
    (collectArgSlots f).find? (fun q => q.2 == i) |>.map (·.1)
  if isGuardCtorFrag f then
    match aname 1 with
    | some v =>
      some ⟨f.sig.name,
        [{ name := v, ty := .i 32, role := .owned }],
        .i 32, .return_ (.var v)⟩
    | none => none
  else if isAccCtorFrag f then
    some ⟨f.sig.name, [], .i 32, .return_ (.lit (.i32 0))⟩
  else if isAccAddFrag f then
    match aname 1 with
    | some v =>
      some ⟨f.sig.name,
        [{ name := "s", ty := .i 32, role := .owned },
         { name := v, ty := .i 32, role := .owned }],
        .i 32, .return_ (.add (.var "s") (.var v))⟩
    | none => none
  else if isAccGetFrag f then
    some ⟨f.sig.name, [{ name := "s", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "s")⟩
  else if isAccDtorFrag f then
    some ⟨f.sig.name, [{ name := "t", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "t")⟩
  else if isAccMoveCtorFrag f then
    some ⟨f.sig.name,
      [{ name := "d", ty := .i 32, role := .owned },
       { name := "s", ty := .i 32, role := .owned }],
      .i 32, .return_ (.var "s")⟩
  else none

end Lower

/-
Circe.Emit.Render — rendering of accepted fragments to Lean file text.

Pure string functions only (no CoreIR/Eval dependency): one `emit*Text`
per shape plus the `emitForwardText`/`emitFileText` projections used by the
golden linkage in `Circe.Emit`. Trusted pretty-printing; the semantics are
pinned by the `emit_correct` proofs in the fragment modules.
-/

/- Aggregator (line budget): tables live in `Circe.Emit.Render.*` (`Header`
+ two family parts); this module keeps the `EmitError`/`EmittedFunc`
types plus the `emitForwardText`/`emitFileText` projections and re-exports
the parts. -/
import Circe.Emit.Render.Header
import Circe.Emit.Render.CoreList
import Circe.Emit.Render.VecStd

/-! ## Rendering to Lean file text -/

/-- Emission failures: only "not in the admitted fragment" exists
    (oracle/aliasing rejections live in `validate`). -/
inductive EmitError : Type
  | notFragment : String → EmitError
  deriving DecidableEq, Repr

/-- Emitted Lean code for one function: forward definition file text, plus
    an optional backward definition for borrow-returns (`choose`-shape,
    Phase 4). -/
structure EmittedFunc : Type where
  forward : String
  backward : Option String
  deriving DecidableEq, Repr

/-- Project an emission to its forward text (`""` on rejection, so a
    rejection also fails the golden examples below). Top-level def so
    `native_decide` can compile it. -/
def emitForwardText : Except EmitError EmittedFunc → String
  | .ok e => e.forward
  | .error _ => ""

/-- File bytes for one emission: forward text plus the backward definition
    (if any). Top-level def so `native_decide` can compile it. -/
def emitFileText : Except EmitError EmittedFunc → String
  | .ok e =>
    match e.backward with
    | none => e.forward
    | some b => e.forward ++ "\n" ++ b
  | .error _ => ""

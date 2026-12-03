/-
Circe.Emit.SpecStubs — S4 spec-stub rendering (`out/*_Spec.lean`:
signature + body reference + edge list + prop-test entry).

Pure string functions, one per shape; dispatched by `emitSpec` in
`Circe.Emit` exactly like `emitFunc`.
-/

/- Aggregator (line budget): fragment tables live in `Circe.Emit.SpecStubs.*`
(`Header` + five family parts); this module re-exports them. -/
import Circe.Emit.SpecStubs.Header
import Circe.Emit.SpecStubs.ScalarCrypto
import Circe.Emit.SpecStubs.CoreView
import Circe.Emit.SpecStubs.VecList
import Circe.Emit.SpecStubs.VecAlgo
import Circe.Emit.SpecStubs.StdVecMisc

/-! ## S4 spec stubs (`out/*_Spec.lean`)

Unverified scaffolding, not trusted code: each stub re-states the
function signature, names the `Base`-op body reference (the same body
the emitted forward uses — body identity is the transfer argument in
`docs/VERIFYING.md`), lists edge cases, and provides a `Diff`-style
prop-test entry (`_check : Bool`). The user copies the stub into
`Circe.Specs` (or a per-project spec file) and fills the equation;
the `_check` placeholder states whatever equation is already known
(self-agreement where the spec is still TODO, the real equation for
`sum`/`vec`). Out-of-subset input never reaches here: `emitSpec`
dispatches on `matchFrag`, exactly like `emitFunc`. -/

/-
Circe.Emit.SpecStubs.Header — shared `emitSpecHeader` for S4 spec stubs.

Split from `Circe.Emit.SpecStubs` (line budget); imported by every
`Circe.Emit.SpecStubs.*` part. Pure string function, no imports.
-/

/-- File header shared by all rendered spec stubs. -/
def emitSpecHeader : String :=
  "-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.\n"
  ++ "-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec\n"
  ++ "-- file) and fill the equation. The `_fwd` mirror below is body-identical\n"
  ++ "-- to the emitted forward (same library op); specs proved against it\n"
  ++ "-- transfer verbatim by body identity (see docs/VERIFYING.md).\n"


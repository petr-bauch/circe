-- Differential test for Pillar 5 slice 2 `ini_get2`
-- (entry -> wrapper -> proved `ini_lookup` core):
-- verified Lean forward vs the independent oracle vs the
-- native C++ binary.
--
-- Run from the repo root via the driver (`lake exe circe-test` runs
-- `DiffIniMulti.main [bin trials]`).
--
-- STUB (step 2 of the slice): the composed forwards
-- (`ini_lookup_or_fwd`, `ini_get2_fwd`) and their composition
-- proofs do not exist yet — they land with the generic caller
-- admission and the `ini_multi` composition proof (step 5).
-- This stub elaborates (so the roster stays wired) but fails
-- loudly at runtime until then. Mismatch after that = P0.
import Circe.Emit.IniLookup

namespace DiffIniMulti

/-- Placeholder entry point: fails loudly until the composed
    forwards exist (see module docstring). -/
def main (_args : List String) : IO Unit := do
  throw (IO.userError "ini_multi forward not yet proved (P5 step 2: awaiting generic caller admission + composition proof)")

end DiffIniMulti

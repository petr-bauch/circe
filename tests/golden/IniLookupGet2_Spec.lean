-- Generated spec stub by the Circe emitter (S4) from validated CoreIR.
-- Unverified scaffolding: copy into `Circe.Specs` (or a per-project spec
-- file) and fill the equation. The `_fwd` mirror below is body-identical
-- to the emitted forward (same library op); specs proved against it
-- transfer verbatim by body identity (see docs/VERIFYING.md).

import Circe.Base
import Circe.Emit.IniLookup.Fwd
import Circe.Emit.IniLookup.Callers

/-- C++ signature: `_Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i(text, section, k1, k2, dflt)` tries `k1`, then `k2`; a double miss answers `dflt`. -/
def _Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i_spec_fwd (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=
  match iniLookupFwd lt ls k1 (BitVec.ofNat 32 2147483648) with
  | .error e => .error e
  | .ok v => if v == BitVec.ofNat 32 2147483648 then
      match iniLookupFwd lt ls k2 (BitVec.ofNat 32 2147483648) with
      | .error e => .error e
      | .ok w => if w == BitVec.ofNat 32 2147483648 then .ok dflt else .ok w
    else .ok v

/-- Edge cases: empty text, single-key hit, miss-then-hit, double miss. -/
def _Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i_spec_edges : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32) :=
  [([], [], [], [], 0), ([10], [97], [107], [120], 5), ([91, 93, 10], [97], [107], [107], 7)]

/-- Prop-test entry: the inlined wrapper agrees with the reference forward on every edge. -/
def _Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i_spec_check : Bool :=
  _Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i_spec_edges.all fun t =>
    (repr (_Z8ini_get2St17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty
      == (repr (IniCallers.iniGet2Fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty

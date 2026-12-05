/-
Circe.Emit.IniLookup.Sliced — milestone S step 3: end-to-end spec over
the INI parser proved against the sliced translation.

The sliced cone is `ini_lookup_or` + `ini_get2`; the core
`ini_lookup` is the stub. The forwards (`iniLookupOrFwd`,
`iniGet2Fwd` in `IniCallers`) already compose over the core forward
`iniLookupFwd` — that composition IS the sliced translation (the
83-line core state machine is not re-emitted in the slice). The
caller theorem takes the stub contract as hypotheses: two
forward/oracle agreement equations on the stub (sentinel default),
in the shape of `iniLookupFwdEq` — never re-proved, never an axiom.

`iniGet2Sliced_agree` is the slice-correctness bridge (stub equations
imply the entry forward equals the entry oracle). `iniGet2Sliced_clean`
discharges the stub equations on clean inputs via `iniLookupFwdEq`,
giving the end-to-end spec.
-/
import Circe.Emit.IniLookup.Callers
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Agree.Close

open IniCallers

/-- Slice-correctness bridge: the sliced `get2` forward equals the
    `get2` oracle whenever the stubbed core agrees with its oracle on
    both sentinel probes. The stub contract is two hypotheses —
    nothing about the core is re-proved here. -/
theorem iniGet2Sliced_agree (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32)
    (h1 : iniLookupFwd lt ls k1 minI32 = iniLookupOracle lt ls k1 minI32)
    (h2 : iniLookupFwd lt ls k2 minI32 = iniLookupOracle lt ls k2 minI32) :
    iniGet2Fwd lt ls k1 k2 dflt = iniGet2Oracle lt ls k1 k2 dflt := by
  unfold iniGet2Fwd iniLookupOrFwd iniGet2Oracle iniLookupOrOracle
  simp only [minI32] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- End-to-end spec on clean inputs: the stub equations discharge via
    `iniLookupFwdEq`, so the sliced entry forward equals the entry
    oracle. -/
theorem iniGet2Sliced_clean (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32)
    (hls : ls.length = 1) (hlk1 : k1.length = 1) (hlk2 : k2.length = 1)
    (hclean : ∀ L ∈ iniSplitLines lt, iniClassify L ≠ none) :
    iniGet2Fwd lt ls k1 k2 dflt = iniGet2Oracle lt ls k1 k2 dflt := by
  apply iniGet2Sliced_agree
  · exact iniLookupFwdEq lt ls k1 minI32 hls hlk1 hclean
  · exact iniLookupFwdEq lt ls k2 minI32 hls hlk2 hclean

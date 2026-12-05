/-
Circe.Emit.IniLookup.Shell — P5-close: the whole-program harness
boundary as a thin modeled shell around the proved INI core.

The shell is a pure Lean function, not admitted syscalls: `main`
reading stdin (and `argv` decoded as pure inputs) is modeled by
decoding the text bytes + query into the proved `ini_get2` forward
(`iniGet2Fwd`), with the independent line oracle (`iniGet2Oracle`)
as the spec. The `Eval`/`Mem` core, `validate`, and `Emit` are
untouched — the actual `read`/print syscalls live only in the
native oracle (`tests/diff/driver_ini_main.cpp`) and are covered
differentially, never by proof.

Trust rule (inherited from S/D3): any stubbed callee stays a user
contract listed by name in the emitted file header and asserted by
the gate; no `axiom` carries admitted behaviour. This shell adds
no new kernel proof lines: agreement reuses `iniGet2Sliced_clean`
(S bridge tier, ~50 lines), and the miss/malformed/argv legs are
decided examples.
-/
import Circe.Emit.IniLookup.Sliced

namespace IniShell

open IniCallers

/-- Whole-program forward: the modeled `main` — decode is the
    caller's job (`shellDecodeArg`), the text arrives as bytes,
    and the query delegates to the proved `ini_get2` forward. -/
def shellFwd (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  iniGet2Fwd lt ls k1 k2 dflt

/-- Whole-program oracle: same shape over the independent oracle. -/
def shellOracle (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32) : Result (BitVec 32) :=
  iniGet2Oracle lt ls k1 k2 dflt

/-- `argv` decoding for one single-char query argument
    (section, k1, k2): exactly one byte is a query, anything else
    is a loud error — never a silent default. -/
def shellDecodeArg (s : List (BitVec 8)) : Result (BitVec 8) :=
  match s with
  | [b] => .ok b
  | _ => .error .AssertFail

/-- Exit class for the modeled `main`: answers print the integer
    (exit 0), loud errors abort (nonzero exit, nothing to print —
    the native binary's contract). -/
def shellExitCode (r : Result (BitVec 32)) : Nat :=
  match r with
  | .ok _ => 0
  | .error _ => 1

/-- Slice-correctness at the shell boundary: the whole-program
    forward equals the oracle whenever the stubbed core agrees
    with its oracle on both sentinel probes. Zero new kernel
    proof lines — this is the S bridge, restated. -/
theorem shellAgree (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32)
    (h1 : iniLookupFwd lt ls k1 minI32 = iniLookupOracle lt ls k1 minI32)
    (h2 : iniLookupFwd lt ls k2 minI32 = iniLookupOracle lt ls k2 minI32) :
    shellFwd lt ls k1 k2 dflt = shellOracle lt ls k1 k2 dflt :=
  iniGet2Sliced_agree lt ls k1 k2 dflt h1 h2

/-- End-to-end spec on clean inputs: the stub equations discharge
    via `iniLookupFwdEq`, so the modeled `main` equals its oracle. -/
theorem shellClean (lt ls k1 k2 : List (BitVec 8))
    (dflt : BitVec 32)
    (hls : ls.length = 1) (hlk1 : k1.length = 1) (hlk2 : k2.length = 1)
    (hclean : ∀ L ∈ iniSplitLines lt, iniClassify L ≠ none) :
    shellFwd lt ls k1 k2 dflt = shellOracle lt ls k1 k2 dflt :=
  iniGet2Sliced_clean lt ls k1 k2 dflt hls hlk1 hlk2 hclean

/-- Missing-key leg: empty text answers the user default. -/
theorem shellEmptyMiss :
    shellFwd [] [97] [107] [120] 5 = .ok 5 := by
  rfl

/-- Malformed-input leg: a truncated header aborts loudly
    (never a silent default). -/
theorem shellTruncatedHeader :
    shellFwd [91, 10] [97] [107] [120] 5 = .error .AssertFail := by
  rfl

/-- `argv` leg: an empty section arg rejects loudly. -/
theorem shellDecodeEmpty :
    shellDecodeArg [] = .error .AssertFail := by
  rfl

/-- `argv` leg: a multi-char key arg rejects loudly. -/
theorem shellDecodeMulti :
    shellDecodeArg [97, 98] = .error .AssertFail := by
  rfl

/-- `argv` leg: a single-char arg decodes to its byte. -/
theorem shellDecodeOk :
    shellDecodeArg [97] = .ok 97 := by
  rfl

/-- Exit class: answers print (exit 0). -/
theorem shellExitOk : shellExitCode (.ok 5) = 0 := by
  rfl

/-- Exit class: loud errors abort (nonzero exit). -/
theorem shellExitErr : shellExitCode (.error .AssertFail) = 1 := by
  rfl

end IniShell

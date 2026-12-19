-- Differential test for the `switch_fall` admission (Step 3.0c):
-- verified Lean `switchFallFunc` (evaluation + forward) vs the
-- native C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffSwitchFall.lean <switchbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check) and with native. The
-- default arm multiplies (signed overflow is C UB at extremes;
-- the compiled binary wraps and the model wraps identically —
-- the same convention as `switch_calc`'s wrapping legs).
-- Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffSwitchFall

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- U32 draw. -/
def drawU32 (s : Nat) : BitVec 32 × Nat :=
  (BitVec.ofNat 32 (s % 2 ^ 32), lcgNext s)

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Corpus pipeline acceptance: real `.cir` validates and emits
    byte-identical text to the golden. -/
def checkSwitchPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/switch_fall.cir"
  let want ← IO.FS.readFile "tests/golden/SwitchFall.lean"
  match runPipelineNew text ⟨"switch_fall", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"switch_fall pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for switch_fall")
    IO.println s!"PASS pipeline switch_fall"
    pure 1

/-- Directed cases. -/
def switchEdges : List (BitVec 32) :=
  [0, 1, 2, 3, 0xFFFFFFFF, 0x80000000, 0x7FFFFFFF]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkSwitch (bin : String) (x : BitVec 32) : IO Nat := do
  let got := evalFunc switchFallFunc [.i32 x]
  match got with
  | .ok (.i32 r) =>
    if r != switchFallFwd x then
      throw (IO.userError s!"switch_fall eval/fwd mismatch (emit_correct violated at runtime)")
    let native ← runNative bin #[toString x.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"switch_fall native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"switch_fall mismatch: x={x.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"switch_fall eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"switch_fall wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let switchBin := args.getD 0 "/tmp/opencode/circe_switch_fall_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkSwitchPipeline
  passed := passed + c
  for x in switchEdges do
    let c ← checkSwitch switchBin x
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawU32 s
    s := s'
    let c ← checkSwitch switchBin x
    passed := passed + c
  IO.println s!"DIFFSWITCHFALL-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffSwitchFall

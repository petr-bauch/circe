-- Differential test for the `abs_i32` admission (Phase 2.4):
-- verified Lean `absFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg (real `.cir` validates
-- and emits byte-identical text to the golden).
--
-- Run: `lake env lean --run tests/lean/DiffAbs.lean <absbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check). Native agreement is
-- asserted except at `INT_MIN` (C UB there; the model
-- overflow-checks and both Lean sides must agree on `.Overflow`).
-- Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffAbs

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
def checkAbsPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/abs_i32.cir"
  let want ← IO.FS.readFile "tests/golden/AbsI32.lean"
  match runPipelineNew text ⟨"abs_i32", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"abs_i32 pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for abs_i32")
    IO.println s!"PASS pipeline abs_i32"
    pure 1

/-- Directed cases: zero, signs, extremes. -/
def absEdges : List (BitVec 32) :=
  [0, 5, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 1, 0xFFFFFFFE]

/-- One trial: eval-vs-forward always; native agrees away from
    `INT_MIN` (excluded as C UB). -/
def checkAbs (bin : String) (x : BitVec 32) : IO Nat := do
  let got := evalFunc absFunc [.i32 x]
  match got, absFwd x with
  | .ok (.i32 r), .ok w =>
    if r != w then
      throw (IO.userError s!"abs eval/fwd mismatch (emit_correct violated at runtime)")
    if x == 0x80000000 then
      pure 1
    else
      let native ← runNative bin #[toString x.toNat]
      match native.toNat? with
      | none => throw (IO.userError s!"abs native unparsable: {native}")
      | some m =>
        if m != r.toNat then
          throw (IO.userError s!"abs mismatch: x={x.toNat} lean={r.toNat} native={m}")
        pure 1
  | .error .Overflow, .error .Overflow => pure 1
  | .ok v, _ =>
    throw (IO.userError s!"abs eval shape unexpected: {(repr v).pretty}")
  | .error e, _ =>
    throw (IO.userError s!"abs wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let absBin := args.getD 0 "/tmp/opencode/circe_abs_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkAbsPipeline
  passed := passed + c
  for x in absEdges do
    let c ← checkAbs absBin x
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawU32 s
    s := s'
    let c ← checkAbs absBin x
    passed := passed + c
  IO.println s!"DIFFABS-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffAbs

-- Differential test for the `max` admission (Phase 2.3):
-- verified Lean `maxFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg (real `.cir` validates
-- and emits byte-identical text to the golden).
--
-- Run: `lake env lean --run tests/lean/DiffMax.lean <maxbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check) and with native. Mismatch
-- = P0. Inputs are drawn signed-extreme-heavy (small pool).
import Circe.Emit
import Circe.Validator

namespace DiffMax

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
def checkMaxPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/max.cir"
  let want ← IO.FS.readFile "tests/golden/Max.lean"
  match runPipelineNew text ⟨"max", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"max pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for max")
    IO.println s!"PASS pipeline max"
    pure 1

/-- Directed cases: extremes, signs, equality. -/
def maxEdges : List (BitVec 32 × BitVec 32) :=
  [(3, 7), (7, 3), (5, 5), (0, 0),
   (0x80000000, 0x7FFFFFFF), (0x7FFFFFFF, 0x80000000),
   (0xFFFFFFFF, 0), (0, 0xFFFFFFFF),
   (0x80000000, 0x80000000), (0xFFFFFFFE, 0xFFFFFFFF)]

/-- One trial: eval-vs-forward always; native agrees always
    (total function, no UB inputs). -/
def checkMax (bin : String) (a b : BitVec 32) : IO Nat := do
  let got := evalFunc maxFunc [.i32 a, .i32 b]
  match got with
  | .ok (.i32 r) =>
    if r != maxFwd a b then
      throw (IO.userError s!"max eval/fwd mismatch (emit_correct violated at runtime)")
    let native ← runNative bin #[toString a.toNat, toString b.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"max native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"max mismatch: a={a.toNat} b={b.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"max eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"max wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let maxBin := args.getD 0 "/tmp/opencode/circe_max_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkMaxPipeline
  passed := passed + c
  for (a, b) in maxEdges do
    let c ← checkMax maxBin a b
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (a, s') := drawU32 s
    let (b, s'') := drawU32 (lcgNext s')
    s := s''
    let c ← checkMax maxBin a b
    passed := passed + c
  IO.println s!"DIFFMAX-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffMax

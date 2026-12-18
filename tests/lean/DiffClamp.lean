-- Differential test for the `clamp` admission (Phase 2.4):
-- verified Lean `clampFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg (real `.cir` validates
-- and emits byte-identical text to the golden).
--
-- Run: `lake env lean --run tests/lean/DiffClamp.lean <clampbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the value
-- forward (runtime composition check) and with native. Mismatch
-- = P0.
import Circe.Emit
import Circe.Validator

namespace DiffClamp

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
def checkClampPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/clamp.cir"
  let want ← IO.FS.readFile "tests/golden/Clamp.lean"
  match runPipelineNew text ⟨"clamp", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"clamp pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for clamp")
    IO.println s!"PASS pipeline clamp"
    pure 1

/-- Directed cases: `(x, lo, hi)`. -/
def clampEdges : List (BitVec 32 × BitVec 32 × BitVec 32) :=
  [(0, 1, 10), (5, 1, 10), (20, 1, 10), (10, 1, 10),
   (0xFFFFFFFF, 0, 10),
   (0x80000000, 0x80000000, 0x7FFFFFFF),
   (7, 7, 7), (0x7FFFFFFF, 0x80000000, 0x80000000)]

/-- One trial: eval-vs-forward always; native agrees always
    (total function, no UB inputs). -/
def checkClamp (bin : String) (x lo hi : BitVec 32) : IO Nat := do
  let got := evalFunc clampFunc [.i32 x, .i32 lo, .i32 hi]
  match got with
  | .ok (.i32 r) =>
    if r != clampFwd x lo hi then
      throw (IO.userError s!"clamp eval/fwd mismatch (emit_correct violated at runtime)")
    let native ← runNative bin #[toString x.toNat, toString lo.toNat, toString hi.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"clamp native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"clamp mismatch: x={x.toNat} lo={lo.toNat} hi={hi.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"clamp eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"clamp wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let clampBin := args.getD 0 "/tmp/opencode/circe_clamp_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkClampPipeline
  passed := passed + c
  for (x, lo, hi) in clampEdges do
    let c ← checkClamp clampBin x lo hi
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawU32 s
    let (lo, s'') := drawU32 (lcgNext s')
    let (hi, s''') := drawU32 (lcgNext s'')
    s := s'''
    let c ← checkClamp clampBin x lo hi
    passed := passed + c
  IO.println s!"DIFFCLAMP-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffClamp

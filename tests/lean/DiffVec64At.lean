-- Differential test for the `v64_at` admission
-- (Step 3.4): verified Lean `v64AtFunc` (evaluation +
-- forward) vs the native C++ binary, plus the corpus
-- pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffVec64At.lean <atbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with
-- the value forward and with native. Indices stay in
-- [0, length): off-end reads are UB natively and `OOB`
-- in the model. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffVec64At

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- U64 draw. -/
def drawU64 (s : Nat) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 s, lcgNext s)

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Corpus pipeline acceptance: real `.cir` validates and
    emits byte-identical text to the golden. -/
def checkAtPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/vec64_at.cir"
  let want ← IO.FS.readFile "tests/golden/Vec64At.lean"
  match runPipelineNew text ⟨"_Z6v64_atRKSt6vectorImSaImEEm", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"v64_at pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for v64_at")
    IO.println s!"PASS pipeline v64_at"
    pure 1

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkAt (bin : String) (l : List (BitVec 64)) (n : BitVec 64) : IO Nat := do
  let got := evalFunc v64AtFunc [.stdVecVal64 l, .u64 n]
  match got with
  | .ok (.u64 r) =>
    match v64AtFwd l n with
    | .ok (.u64 r') =>
      if r' != r then
        throw (IO.userError s!"v64_at eval/fwd mismatch (emit_correct violated at runtime)")
    | other =>
      throw (IO.userError s!"v64_at fwd shape unexpected: {(repr other).pretty}")
    let args := (l.map (fun w => toString w.toNat)) ++ [toString n.toNat]
    let native ← runNative bin args.toArray
    match native.toNat? with
    | none => throw (IO.userError s!"v64_at native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"v64_at mismatch: n={n.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"v64_at eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"v64_at wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let atBin := args.getD 0 "/tmp/opencode/circe_vec64_at_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  passed := passed + (← checkAtPipeline)
  for (l, n) in [([10, 20, 30], 0), ([10, 20, 30], 2),
      ([0xFFFFFFFFFFFFFFFF, 0], 0), ([5], 0)] do
    passed := passed + (← checkAt atBin l n)
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let len := 1 + s % 8
    let mut l : List (BitVec 64) := []
    let mut s' := s
    for _ in List.range len do
      let (w, s'') := drawU64 s'
      l := l ++ [w]
      s' := s''
    let n := BitVec.ofNat 64 (s' % len)
    s := lcgNext s'
    passed := passed + (← checkAt atBin l n)
  IO.println s!"DIFFVEC64AT-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffVec64At

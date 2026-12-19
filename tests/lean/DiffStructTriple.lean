-- Differential test for the `struct_triple` admission
-- (Step 3.1): verified Lean `tripleSumFunc` (evaluation +
-- forward) vs the native C++ binary, plus the corpus
-- pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffStructTriple.lean <triplebin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the
-- value forward (runtime composition check) and with
-- native. The adds are checked (`nsw`): a signed overflow
-- is C UB and the model errors loudly, so trials keep
-- |values| < 2^20 (sums stay far inside `i32`). Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffStructTriple

/-- 64-bit LCG step. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Small signed draw in [-2^20, 2^20): overflow-free sums. -/
def drawSmall (s : Nat) : BitVec 32 × Nat :=
  let m := s % 2097152
  let v : Int := if m < 1048576 then (m : Int) else (m : Int) - 2097152
  (BitVec.ofInt 32 v, lcgNext s)

/-- Run a native binary with args, returning trimmed stdout. -/
def runNative (bin : String) (args : Array String) : IO String := do
  let out ← IO.Process.run { cmd := bin, args := args }
  pure out.trimAscii.toString

/-- Corpus pipeline acceptance: real `.cir` validates and
    emits byte-identical text to the golden. -/
def checkTriplePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/struct_triple.cir"
  let want ← IO.FS.readFile "tests/golden/StructTriple.lean"
  match runPipelineNew text ⟨"_Z13struct_tripleRK6Triple", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"struct_triple pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for struct_triple")
    IO.println s!"PASS pipeline struct_triple"
    pure 1

/-- Directed cases (all sums overflow-free). -/
def tripleEdges : List (BitVec 32 × BitVec 32 × BitVec 32) :=
  [(0, 0, 0), (1, 2, 3), (0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF),
   (1048575, 1, 0), (0x7FFFFFFF, 0, 0), (0x80000000, 0, 0)]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkTriple (bin : String) (x y z : BitVec 32) : IO Nat := do
  let got := evalFunc tripleSumFunc [.structVal "Triple" [("x", x), ("y", y), ("z", z)]]
  match got with
  | .ok (.i32 r) =>
    match tripleSumFwd x y z with
    | .ok (.i32 r') =>
      if r' != r then
        throw (IO.userError s!"struct_triple eval/fwd mismatch (emit_correct violated at runtime)")
    | other =>
      throw (IO.userError s!"struct_triple fwd shape unexpected: {(repr other).pretty}")
    let native ← runNative bin #[toString x.toNat, toString y.toNat, toString z.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"struct_triple native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"struct_triple mismatch: x={x.toNat} y={y.toNat} z={z.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"struct_triple eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"struct_triple wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let tripleBin := args.getD 0 "/tmp/opencode/circe_struct_triple_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkTriplePipeline
  passed := passed + c
  for (x, y, z) in tripleEdges do
    let c ← checkTriple tripleBin x y z
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawSmall s
    let (y, s'') := drawSmall s'
    let (z, s''') := drawSmall s''
    s := s'''
    let c ← checkTriple tripleBin x y z
    passed := passed + c
  IO.println s!"DIFFSTRUCTTRIPLE-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffStructTriple

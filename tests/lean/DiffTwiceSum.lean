-- Differential test for the `twice_sum` admission
-- (Step 3.3): verified Lean `twiceSumFunc` (program
-- evaluation over `[methodSumFunc]` + forward) vs the
-- native C++ binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffTwiceSum.lean <twicebin> [trials]`
-- Every trial asserts evaluated `evalProgFunc` agrees
-- with the value forward (runtime composition check)
-- and with native. Both adds are checked (`nsw`): a
-- signed overflow is C UB and the model errors loudly,
-- so trials keep |values| < 2^20 (sums stay far inside
-- `i32`). Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffTwiceSum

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
def checkTwicePipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/twice_sum.cir"
  let want ← IO.FS.readFile "tests/golden/TwiceSum.lean"
  match runPipelineNew text ⟨"_Z9twice_sumRK5Point", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"twice_sum pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for twice_sum")
    IO.println s!"PASS pipeline twice_sum"
    pure 1

/-- Directed cases (all sums overflow-free). -/
def twiceEdges : List (BitVec 32 × BitVec 32) :=
  [(0, 0), (1, 2), (0xFFFFFFFF, 0xFFFFFFFF),
   (1048575, 1), (0x3FFFFFFF, 0), (0xC0000000, 0)]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkTwice (bin : String) (x y : BitVec 32) : IO Nat := do
  let got := evalProgFunc [methodSumFunc] EVAL_FUEL twiceSumFunc
    [.structVal "Point" [("x", x), ("y", y)]]
  match got with
  | .ok (.i32 r) =>
    match twiceSumFwd x y with
    | .ok (.i32 r') =>
      if r' != r then
        throw (IO.userError s!"twice_sum eval/fwd mismatch (emit_correct violated at runtime)")
    | other =>
      throw (IO.userError s!"twice_sum fwd shape unexpected: {(repr other).pretty}")
    let native ← runNative bin #[toString x.toNat, toString y.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"twice_sum native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"twice_sum mismatch: x={x.toNat} y={y.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"twice_sum eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"twice_sum wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let twiceBin := args.getD 0 "/tmp/opencode/circe_twice_sum_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkTwicePipeline
  passed := passed + c
  for (x, y) in twiceEdges do
    let c ← checkTwice twiceBin x y
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawSmall s
    let (y, s'') := drawSmall s'
    s := s''
    let c ← checkTwice twiceBin x y
    passed := passed + c
  IO.println s!"DIFFTWICESUM-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffTwiceSum

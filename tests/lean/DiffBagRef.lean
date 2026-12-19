-- Differential test for the `bag_ref` admission (Step 3.2):
-- verified Lean `bagRefFunc` (evaluation + forward) vs the
-- native C++ binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffBagRef.lean <bagbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the
-- value forward (runtime composition check) and with
-- native. Indices stay in [0, 3): off-end reads are UB
-- natively and `OOB` in the model (the `_S_ref`
-- discipline). Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffBagRef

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

/-- Corpus pipeline acceptance: real `.cir` validates and
    emits byte-identical text to the golden. -/
def checkBagPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/bag_ref.cir"
  let want ← IO.FS.readFile "tests/golden/BagRef.lean"
  match runPipelineNew text ⟨"_Z7bag_refRK3Bagm", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"bag_ref pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for bag_ref")
    IO.println s!"PASS pipeline bag_ref"
    pure 1

/-- Directed cases: every in-range index, extreme words. -/
def bagEdges : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 64) :=
  [(10, 20, 30, 0), (10, 20, 30, 1), (10, 20, 30, 2),
   (0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 2), (0, 0, 0, 1)]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkBag (bin : String) (x y z : BitVec 32) (n : BitVec 64) : IO Nat := do
  let got := evalFunc bagRefFunc [.arr32 [x, y, z], .u64 n]
  match got with
  | .ok (.i32 r) =>
    match bagRefFwd [x, y, z] n with
    | .ok (.i32 r') =>
      if r' != r then
        throw (IO.userError s!"bag_ref eval/fwd mismatch (emit_correct violated at runtime)")
    | other =>
      throw (IO.userError s!"bag_ref fwd shape unexpected: {(repr other).pretty}")
    let native ← runNative bin #[toString x.toNat, toString y.toNat, toString z.toNat, toString n.toNat]
    match native.toNat? with
    | none => throw (IO.userError s!"bag_ref native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"bag_ref mismatch: n={n.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v =>
    throw (IO.userError s!"bag_ref eval shape unexpected: {(repr v).pretty}")
  | .error e =>
    throw (IO.userError s!"bag_ref wrongly strict: {(repr e).pretty}")

def main (args : List String) : IO Unit := do
  let bagBin := args.getD 0 "/tmp/opencode/circe_bag_ref_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkBagPipeline
  passed := passed + c
  for (x, y, z, n) in bagEdges do
    let c ← checkBag bagBin x y z n
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s') := drawU32 s
    let (y, s'') := drawU32 s'
    let (z, s''') := drawU32 s''
    let n := BitVec.ofNat 64 (s''' % 3)
    s := lcgNext s'''
    let c ← checkBag bagBin x y z n
    passed := passed + c
  IO.println s!"DIFFBAGREF-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffBagRef

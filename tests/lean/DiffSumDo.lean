-- Differential test for the `sum_do` admission (Step 3.0b):
-- verified Lean `sumDoFunc` (evaluation + forward) vs the
-- native C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffSumDo.lean <sumdobin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the forward
-- function (runtime composition check) and with native. Trials
-- stay nonempty and in range (`n ≤ length`), where the forward is
-- the prefix sum at `max n 1` (the unconditional first iteration
-- reads the head at bound 0); the empty-buffer and over-long
-- `OOB` legs are pinned by `emit_correct_sumDo_oob` and the spec
-- edges. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffSumDo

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
def checkSumDoPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/sum_do.cir"
  let want ← IO.FS.readFile "tests/golden/SumDo.lean"
  match runPipelineNew text ⟨"sum_do", .noalias⟩ with
  | .error msg =>
    throw (IO.userError s!"sum_do pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for sum_do")
    IO.println s!"PASS pipeline sum_do"
    pure 1

/-- Directed cases: head-only at bound 0, bound 1, full prefix,
    leading zero, interior zero. All nonempty (the empty buffer
    is `OOB` — pinned by the spec edges, not natively). -/
def sumDoEdges : List (List (BitVec 32) × BitVec 32) :=
  [ ([5], 0), ([5, 7], 0), ([5, 7], 1), ([5, 7], 2),
    ([0, 5], 2), ([3, 0, 4], 3) ]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkSumDo (bin : String) (l : List (BitVec 32)) (nv : BitVec 32) :
    IO Nat := do
  let got := evalFunc sumDoFunc [.arr32 l, .u32 nv]
  match got, sumDoFwd l nv with
  | .ok (.u32 r), .ok (.u32 w) =>
    if r != w then
      throw (IO.userError s!"sum_do eval/fwd mismatch (emit_correct violated at runtime)")
    let vals : List String := l.map (fun v => toString v.toNat)
    let args : Array String := #[toString nv.toNat] ++ vals.toArray
    let native ← runNative bin args
    match native.toNat? with
    | none => throw (IO.userError s!"sum_do native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"sum_do mismatch: l={repr l} n={nv.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v, fwd =>
    throw (IO.userError s!"sum_do eval shape unexpected: {(repr v).pretty} vs {(repr fwd).pretty}")
  | .error e, fwd =>
    throw (IO.userError s!"sum_do wrongly strict: {(repr e).pretty} vs {(repr fwd).pretty}")

/-- Random in-range case: length 1–8 (nonempty: the first read
    is unconditional), bound anywhere within the list. -/
def drawCase (s : Nat) : (List (BitVec 32) × BitVec 32) × Nat :=
  let len := 1 + s % 8
  let rec go : Nat → Nat → List (BitVec 32) × Nat
    | 0, t => ([], t)
    | k + 1, t =>
      let (v, t1) := drawU32 t
      let (rest, t2) := go k (lcgNext t1)
      (v :: rest, t2)
  let (l, s1) := go len s
  let (nb, s2) := drawU32 s1
  let n := nb.toNat % (l.length + 1)
  ((l, BitVec.ofNat 32 n), s2)

def main (args : List String) : IO Unit := do
  let sumDoBin := args.getD 0 "/tmp/opencode/circe_sum_do_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkSumDoPipeline
  passed := passed + c
  for (l, nv) in sumDoEdges do
    let c ← checkSumDo sumDoBin l nv
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let ((l, nv), s') := drawCase s
    s := s'
    let c ← checkSumDo sumDoBin l nv
    passed := passed + c
  IO.println s!"DIFFSUMDO-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffSumDo

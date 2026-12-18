-- Differential test for the `find_first` admission (Phase 2.8):
-- verified Lean `findFirstFunc` (evaluation + forward) vs the
-- native C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffFindFirst.lean <findfirstbin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the forward
-- function (runtime composition check) and with native. Trials
-- stay in range (`n ≤ length`), where the forward is the
-- first-nonzero index (or `n`); the over-long walk-off-the-end
-- `OOB` leg is pinned by `emit_correct_findFirst_oob` and the
-- spec edges. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffFindFirst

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
def checkFindFirstPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/find_first.cir"
  let want ← IO.FS.readFile "tests/golden/FindFirst.lean"
  match runPipelineNew text ⟨"find_first", .noalias⟩ with
  | .error msg =>
    throw (IO.userError s!"find_first pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for find_first")
    IO.println s!"PASS pipeline find_first"
    pure 1

/-- Directed cases: empty, all-zero, leading zero, nonzero first,
    zero bound, sub-length bound, late hit. -/
def findFirstEdges : List (List (BitVec 32) × BitVec 32) :=
  [ ([], 0), ([0], 1), ([0, 5], 2), ([5, 7], 2), ([5, 7], 0),
    ([0, 0, 3], 3), ([0, 0], 2), ([1, 2, 0, 4], 4) ]

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkFindFirst (bin : String) (l : List (BitVec 32)) (nv : BitVec 32) :
    IO Nat := do
  let got := evalFunc findFirstFunc [.arr32 l, .u32 nv]
  match got, findFirstFwd l nv with
  | .ok (.u32 r), .ok (.u32 w) =>
    if r != w then
      throw (IO.userError s!"find_first eval/fwd mismatch (emit_correct violated at runtime)")
    let vals : List String := (l.take nv.toNat).map (fun v => toString v.toNat)
    let args : Array String := #[toString nv.toNat] ++ vals.toArray
    let native ← runNative bin args
    match native.toNat? with
    | none => throw (IO.userError s!"find_first native unparsable: {native}")
    | some m =>
      if m != r.toNat then
        throw (IO.userError s!"find_first mismatch: l={repr l} n={nv.toNat} lean={r.toNat} native={m}")
      pure 1
  | .ok v, fwd =>
    throw (IO.userError s!"find_first eval shape unexpected: {(repr v).pretty} vs {(repr fwd).pretty}")
  | .error e, fwd =>
    throw (IO.userError s!"find_first wrongly strict: {(repr e).pretty} vs {(repr fwd).pretty}")

/-- Random in-range case: length 0–8, zeros sprinkled with
    probability ~1/4, bound anywhere within the list. -/
def drawCase (s : Nat) : (List (BitVec 32) × BitVec 32) × Nat :=
  let len := s % 9
  let rec go : Nat → Nat → List (BitVec 32) × Nat
    | 0, t => ([], t)
    | k + 1, t =>
      let (v, t1) := drawU32 t
      let x : BitVec 32 := if v.toNat % 4 == 0 then 0 else v
      let (rest, t2) := go k (lcgNext t1)
      (x :: rest, t2)
  let (l, s1) := go len s
  let (nb, s2) := drawU32 s1
  let n := if l.isEmpty then 0 else nb.toNat % (l.length + 1)
  ((l, BitVec.ofNat 32 n), s2)

def main (args : List String) : IO Unit := do
  let findFirstBin := args.getD 0 "/tmp/opencode/circe_find_first_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkFindFirstPipeline
  passed := passed + c
  for (l, nv) in findFirstEdges do
    let c ← checkFindFirst findFirstBin l nv
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let ((l, nv), s') := drawCase s
    s := s'
    let c ← checkFindFirst findFirstBin l nv
    passed := passed + c
  IO.println s!"DIFFFINDFIRST-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffFindFirst

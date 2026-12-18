-- Differential test for the `srem` admission (Phase 2.6a):
-- verified Lean `sremFunc` (evaluation + forward) vs the native
-- C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffSrem.lean <srembin> [trials]`
-- Every trial asserts evaluated `evalFunc` agrees with the
-- forward function exactly (including `DivZero`/`Overflow`
-- error paths). Native comparison runs only on defined inputs
-- (nonzero divisor, not `INT_MIN % -1`): both are C UB there,
-- and the native driver exits 3 on them. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffSrem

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
def checkSremPipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/srem.cir"
  let want ← IO.FS.readFile "tests/golden/Srem.lean"
  match runPipelineNew text ⟨"srem", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"srem pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for srem")
    IO.println s!"PASS pipeline srem"
    pure 1

/-- Directed cases: exact, truncating both signs, zero divisor,
    `INT_MIN % -1` (UB edges checked Lean-vs-Lean only). -/
def sremEdges : List (BitVec 32 × BitVec 32) :=
  [ (7, 3), (0xFFFFFFF9, 3), (7, 0xFFFFFFFD), (0, 5),
    (0x80000000, 2), (1, 0), (0x80000000, 0xFFFFFFFF) ]

/-- Signed spelling of a word for the native driver. -/
def signedStr (x : BitVec 32) : String :=
  toString x.toInt

/-- One trial: eval-vs-forward exact agreement always; native
    agreement on defined inputs. -/
def checkSrem (bin : String) (a b : BitVec 32) : IO Nat := do
  let got := evalFunc sremFunc [.i32 a, .i32 b]
  let fwd := sremFwd a b
  let agree : Bool := match got, fwd with
    | .ok (.i32 r), .ok (.i32 w) => r == w
    | .error e1, .error e2 => e1 == e2
    | _, _ => false
  unless agree do
    throw (IO.userError s!"srem eval/fwd mismatch (emit_correct violated at runtime): a={signedStr a} b={signedStr b}")
  let defined : Bool :=
    b.toInt != 0 && !(a.toInt == -2147483648 && b.toInt == -1)
  if defined then
    let native ← runNative bin #[signedStr a, signedStr b]
    match native.toInt? with
    | none => throw (IO.userError s!"srem native unparsable: {native}")
    | some m =>
      match got with
      | .ok (.i32 r) =>
        unless m == r.toInt do
          throw (IO.userError s!"srem mismatch: a={signedStr a} b={signedStr b} lean={r.toInt} native={m}")
        pure 1
      | other =>
        throw (IO.userError s!"srem eval shape unexpected on defined input: {(repr other).pretty}")
  else pure 1

def main (args : List String) : IO Unit := do
  let sremBin := args.getD 0 "/tmp/opencode/circe_srem_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkSremPipeline
  passed := passed + c
  for (a, b) in sremEdges do
    let c ← checkSrem sremBin a b
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (a, s1) := drawU32 s
    let (b, s2) := drawU32 s1
    s := s2
    let c ← checkSrem sremBin a b
    passed := passed + c
  IO.println s!"DIFFSREM-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffSrem

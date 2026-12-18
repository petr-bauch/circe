-- Differential test for the `add_i8` admission (Phase 2.7):
-- verified Lean `addI8Func` (evaluation + forward) vs the
-- native C binary, plus the corpus pipeline leg.
--
-- Run: `lake env lean --run tests/lean/DiffAddI8.lean <add_i8bin> [trials]`
-- Inputs are contracted sign-extended `s8` words (`wrapI8` of a
-- draw); every trial asserts evaluated `evalFunc` agrees with
-- the forward function and with native. Mismatch = P0.
import Circe.Emit
import Circe.Validator

namespace DiffAddI8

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
def checkAddI8Pipeline : IO Nat := do
  let text ← IO.FS.readFile "tests/cir/add_i8.cir"
  let want ← IO.FS.readFile "tests/golden/AddI8.lean"
  match runPipelineNew text ⟨"add_i8", .unknown⟩ with
  | .error msg =>
    throw (IO.userError s!"add_i8 pipeline unexpectedly rejected: {msg}")
  | .ok got =>
    if got != want then
      throw (IO.userError s!"golden mismatch for add_i8")
    IO.println s!"PASS pipeline add_i8"
    pure 1

/-- Directed cases (as sign-extended words): wrap boundaries. -/
def addI8Edges : List (BitVec 32 × BitVec 32) :=
  [ (127, 1), (100, 100), (0xFFFFFF80, 0xFFFFFF80), (0xFFFFFFFF, 1),
    (0, 0), (0xFFFFFF80, 127) ]

/-- Signed spelling of a word for the native driver. -/
def signedStr (x : BitVec 32) : String :=
  toString x.toInt

/-- One trial: eval-vs-forward always; native agrees always. -/
def checkAddI8 (bin : String) (a b : BitVec 32) : IO Nat := do
  let got := evalFunc addI8Func [.i32 a, .i32 b]
  match got, addI8Fwd a b with
  | .ok (.i32 r), .ok (.i32 w) =>
    if r != w then
      throw (IO.userError s!"add_i8 eval/fwd mismatch (emit_correct violated at runtime)")
    let native ← runNative bin #[signedStr a, signedStr b]
    match native.toInt? with
    | none => throw (IO.userError s!"add_i8 native unparsable: {native}")
    | some m =>
      unless m == r.toInt do
        throw (IO.userError s!"add_i8 mismatch: a={signedStr a} b={signedStr b} lean={r.toInt} native={m}")
      pure 1
  | .ok v, fwd =>
    throw (IO.userError s!"add_i8 eval shape unexpected: {(repr v).pretty} vs {(repr fwd).pretty}")
  | .error e, fwd =>
    throw (IO.userError s!"add_i8 wrongly strict: {(repr e).pretty} vs {(repr fwd).pretty}")

def main (args : List String) : IO Unit := do
  let addI8Bin := args.getD 0 "/tmp/opencode/circe_add_i8_native"
  let trials := (args.getD 1 "1000").toNat?.getD 1000
  let mut passed := 0
  let c ← checkAddI8Pipeline
  passed := passed + c
  for (a, b) in addI8Edges do
    let c ← checkAddI8 addI8Bin a b
    passed := passed + c
  let mut s := 0x9E3779B97F4A7C15
  for _ in List.range trials do
    let (x, s1) := drawU32 s
    let (y, s2) := drawU32 s1
    s := s2
    let c ← checkAddI8 addI8Bin (wrapI8 x) (wrapI8 y)
    passed := passed + c
  IO.println s!"DIFFADDI8-OK passed={passed} (pipeline + edges + {trials} random trials)"

end DiffAddI8

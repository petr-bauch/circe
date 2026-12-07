-- Robustness baseline (Step 0 of the parser/emitter robustness plan).
--
-- Report-only corpus harness: runs `validateModule` + `runModulePipeline`
-- over `tests/robust/*.cir` and reports accept/reject per file. It never
-- fails on a low accept rate (generality is the thing being measured);
-- it fails loudly only on harness bugs and on nondeterminism
-- (double-emission byte mismatch), which is the determinism gate.
--
-- Run from the repo root: `lake env lean --run tests/lean/RobustBaseline.lean`
-- The driver (`lake exe circe-test`) runs `RobustBaseline.main`.
import Circe.Validator

namespace RobustBaseline

/-- One corpus entry: file, defined function, oracle fact, and whether we
    currently expect admission (`true` = accept, `false` = reject loudly).
    Expectations are informational only — mismatches are reported, never
    failures — so the corpus can document the baseline without pinning it. -/
structure Entry where
  file : String
  func : String
  verdict : Verdict
  expectAccept : Bool

def corpus : List Entry :=
  [ ⟨"tests/robust/robust_add_renamed.cir", "robust_add_renamed", .unknown, true⟩
  , ⟨"tests/robust/robust_add_comment.cir", "robust_add_comment", .unknown, true⟩
  , ⟨"tests/robust/robust_add_dead.cir", "robust_add_dead", .unknown, true⟩
  , ⟨"tests/robust/robust_sum_while.cir", "robust_sum_while", .noalias, false⟩
  , ⟨"tests/robust/robust_sum_extratemp.cir", "robust_sum_extratemp", .noalias, true⟩
  , ⟨"tests/robust/robust_struct_triple.cir", "robust_struct_triple", .unknown, false⟩
  , ⟨"tests/robust/robust_max_ternary.cir", "robust_max", .unknown, false⟩
  , ⟨"tests/robust/robust_caller_unknown.cir", "robust_caller", .unknown, false⟩
  , ⟨"tests/robust/robust_escape.cir", "robust_escape", .unknown, false⟩
  , ⟨"tests/robust/robust_float.cir", "robust_float", .unknown, false⟩
  , ⟨"tests/robust/robust_throw.cir", "robust_throw", .unknown, false⟩
  , ⟨"tests/robust/robust_alias_plain.cir", "robust_alias_plain", .unknown, false⟩
  ]

/-- Check one entry: validate, classify, and double-emit when admitted.
    Returns `(accepted, expectMatched, deterministic)`. -/
def checkEntry (e : Entry) : IO (Bool × Bool × Bool) := do
  let text ← IO.FS.readFile e.file
  let facts : List OracleFact := [⟨e.func, e.verdict⟩]
  let results := validateModule text facts
  match results.find? (fun (n, _) => n == e.func) with
  | none =>
    IO.println s!"ROBUST {e.file} {e.func} NO-RESULT (harness bug: function missing)"
    throw (IO.userError s!"robust-baseline: no result for {e.func} in {e.file}")
  | some (_, .error rej) =>
    let code := (repr rej.code).pretty
    let matched := e.expectAccept == false
    let tag := if matched then "as-expected" else "UNEXPECTED-REJECT"
    IO.println s!"ROBUST {e.file} {e.func} REJECT [{code}] {tag}: {rej.message.take 120}"
    pure (false, matched, true)
  | some (_, .ok _) =>
    let matched := e.expectAccept == true
    let tag := if matched then "as-expected" else "UNEXPECTED-ACCEPT"
    -- Determinism gate: the same module pipeline run twice must agree
    -- byte-for-byte (pure emission; never hash/map-order dependent).
    let once := runModulePipeline text facts
    let twice := runModulePipeline text facts
    match once, twice with
    | .ok a, .ok b =>
      if a != b then
        IO.println s!"ROBUST {e.file} {e.func} NONDETERMINISTIC (double-emit mismatch)"
        throw (IO.userError s!"robust-baseline: nondeterministic emission for {e.func}")
      IO.println s!"ROBUST {e.file} {e.func} ACCEPT {tag} deterministic ({a.length} funcs)"
      pure (true, matched, true)
    | .error m, _ =>
      -- Validation admitted but emission failed: harness-visible, fail loudly.
      IO.println s!"ROBUST {e.file} {e.func} EMIT-ERROR: {m.take 120}"
      throw (IO.userError s!"robust-baseline: emit failed for admitted {e.func}: {m}")
    | _, .error m =>
      throw (IO.userError s!"robust-baseline: second emit failed for {e.func}: {m}")

/-- Definition-order determinism: the same two definitions in opposite
    order must emit byte-identical per-function text (emission is a pure
    function of each `Func`, never of module order). -/
def checkOrderPair : IO Unit := do
  let a ← IO.FS.readFile "tests/robust/robust_two_ab.cir"
  let b ← IO.FS.readFile "tests/robust/robust_two_ba.cir"
  let facts : List OracleFact :=
    [⟨"ord_add_a", .unknown⟩, ⟨"ord_add_b", .unknown⟩]
  match runModulePipeline a facts, runModulePipeline b facts with
  | .ok xa, .ok xb =>
    let get := fun (l : List (String × String)) (n : String) =>
      (l.find? (fun (m, _) => m == n)).map (·.2)
    unless get xa "ord_add_a" == get xb "ord_add_a" &&
        get xa "ord_add_b" == get xb "ord_add_b" do
      throw (IO.userError
        "robust-baseline: per-function emission differs under definition reorder")
    IO.println "ROBUST order-pair per-function bytes identical under reorder [ok]"
  | .error m, _ =>
    throw (IO.userError s!"robust-baseline: order-pair ab failed: {m.take 120}")
  | _, .error m =>
    throw (IO.userError s!"robust-baseline: order-pair ba failed: {m.take 120}")

def main : IO Unit := do
  let mut accepted := 0
  let mut matched := 0
  let mut n := 0
  for e in corpus do
    let (acc, m, _) ← checkEntry e
    n := n + 1
    if acc then accepted := accepted + 1
    if m then matched := matched + 1
  checkOrderPair
  IO.println s!"ROBUST-BASELINE accept={accepted}/{n} expect-matched={matched}/{n}"

end RobustBaseline

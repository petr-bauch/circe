-- Held-out robustness baseline (ROADMAP Phase 0; promotes the Step 0
-- report-only harness to a gate).
--
-- Corpus: `tests/robust/*.cir` — semantics-preserving mutants of
-- admitted bases (rename, reorder, spill, loop-form swap, branch
-- reshape, increment idiom, dead code, constant respelling; sources
-- in `tests/robust/src/`, captured with the pinned CIR clang,
-- neutrality verified natively), unseen reasonable programs, and
-- negatives. The tuned corpus (`tests/cir`) is NOT measured here:
-- this suite is the "programs we did not tune for" denominator every
-- later phase reports against.
--
-- Gated semantics (Phase 0): the harness runs the NEW pipeline
-- end-to-end (`Lower.lowerModule` + `emitFunc`) and pins each
-- entry's outcome exactly:
-- - `accept`     — lowered and emitted non-empty text;
-- - `reject`     — loud rejection at lowering (`Rejection` code);
-- - `emitReject` — lowered fine but the emitter has no fragment
--                  for the body (loud at the CLI, counted here as
--                  its own gap class, not an accept).
-- Any outcome change in either direction fails: a drop is an
-- accept-rate regression, a rise is a silent-mis-model alarm until
-- a human re-pins it (with the diff shown). Accepted entries must
-- emit deterministically (double emission byte-identical), and
-- variation entries with a base must emit byte-identically to the
-- base modulo the function name. The aggregate accept count is
-- pinned (`pinnedAccepts`); widening a phase updates the entry and
-- the pin together.
--
-- Run from the repo root: `lake exe circe-test` (job
-- `robust-baseline`). `lake env lean --run` does not reach the
-- namespaced `main`; the driver calls `RobustBaseline.main`.
import Circe.Lower
import Circe.Emit

namespace RobustBaseline

/-- End-to-end outcome of one corpus entry under the new pipeline. -/
inductive Outcome : Type where
  | accept : Outcome
  | reject : Outcome
  | emitReject : Outcome
  deriving DecidableEq, Repr

/-- Corpus role: a semantics-preserving mutant of an admitted base,
    an unseen reasonable program, or a negative (must reject). -/
inductive Kind : Type where
  | variation : Kind
  | unseen : Kind
  | negative : Kind
  deriving DecidableEq, Repr

structure Entry where
  file : String
  func : String
  verdict : Verdict
  expect : Outcome
  kind : Kind
  /-- Base program for variation entries whose emission must match
      the base modulo the function name (empty = no base check). -/
  baseFile : String := ""
  baseFunc : String := ""
  baseVerdict : Verdict := .unknown

/-- Pinned end-to-end accept count over `corpus` (Phase 0 baseline
    17/25, widened by measured Phase 2 re-pins to 20/30, then to
    25/35 by the Phase 2.6–2.8 slices: `srem`, `gcd`, `add_i8`,
    `sum_continue`, `find_first` — see docs/ROBUSTNESS.md).
    Phase 5 re-pin (5.6): +2 scheme-delegation held-out
    renames (`robust_delegate`, `robust_defarg`) admitted by
    the name-free delegation scheme (Step 5.4) → 39/45. The
    per-entry pins imply this; the aggregate is the ROADMAP floor
    made explicit so a future corpus edit cannot silently lower
    it. -/
def pinnedAccepts : Nat := 39

def corpus : List Entry :=
  [ -- Variations of admitted bases.
    ⟨"tests/robust/robust_add_renamed.cir", "robust_add_renamed", .unknown, .accept, .variation, "tests/cir/add.cir", "add", .unknown⟩
  , ⟨"tests/robust/robust_add_comment.cir", "robust_add_comment", .unknown, .accept, .variation, "tests/cir/add.cir", "add", .unknown⟩
  , ⟨"tests/robust/robust_add_dead.cir", "robust_add_dead", .unknown, .accept, .variation, "tests/cir/add.cir", "add", .unknown⟩
  , ⟨"tests/robust/robust_add_temp.cir", "robust_add_temp", .unknown, .accept, .variation, "tests/cir/add.cir", "add", .unknown⟩
  , ⟨"tests/robust/robust_add_zero.cir", "robust_add_zero", .unknown, .accept, .variation, "tests/cir/add.cir", "add", .unknown⟩
  , ⟨"tests/robust/robust_sum_while.cir", "robust_sum_while", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
  , ⟨"tests/robust/robust_sum_extratemp.cir", "robust_sum_extratemp", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
  , ⟨"tests/robust/robust_sum_spill.cir", "robust_sum_spill", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
  , ⟨"tests/robust/robust_sum_rename.cir", "robust_sum_rename", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
  , ⟨"tests/robust/robust_sum_dead.cir", "robust_sum_dead", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
  , ⟨"tests/robust/robust_sum_step2.cir", "robust_sum_step2", .noalias, .emitReject, .unseen, "", "", .unknown⟩
  , ⟨"tests/robust/robust_sum_while_bodyinc.cir", "robust_sum_while_bodyinc", .noalias, .accept, .variation, "tests/cir/sum_array.cir", "sum_array", .noalias⟩
    -- Unseen reasonable programs (no admitted base).
  , ⟨"tests/robust/robust_struct_triple.cir", "robust_struct_triple", .unknown, .accept, .unseen, "tests/cir/struct_triple.cir", "_Z13struct_tripleRK6Triple", .unknown⟩
  , ⟨"tests/robust/robust_max_ternary.cir", "robust_max", .unknown, .accept, .unseen, "tests/cir/max.cir", "max", .unknown⟩
  , ⟨"tests/robust/robust_max_if.cir", "robust_max_if", .unknown, .accept, .unseen, "tests/cir/max.cir", "max", .unknown⟩
  , ⟨"tests/robust/robust_abs.cir", "robust_abs", .unknown, .accept, .unseen, "tests/cir/abs_i32.cir", "abs_i32", .unknown⟩
  , ⟨"tests/robust/robust_count_eq.cir", "robust_count_eq", .noalias, .accept, .unseen, "", "", .unknown⟩
  , ⟨"tests/robust/robust_scale.cir", "robust_scale", .noalias, .accept, .unseen, "", "", .unknown⟩
  , ⟨"tests/robust/robust_clamp.cir", "robust_clamp", .unknown, .accept, .unseen, "tests/cir/clamp.cir", "clamp", .unknown⟩
  , ⟨"tests/robust/robust_vec_range_sum.cir", "_Z20robust_vec_range_sumRKSt6vectorIiSaIiEE", .unknown, .accept, .unseen, "tests/cir/vec_range_sum.cir", "_Z13vec_range_sumRKSt6vectorIiSaIiEE", .unknown⟩
  , ⟨"tests/robust/robust_v64_at.cir", "_Z13robust_v64_atRKSt6vectorImSaImEEm", .unknown, .accept, .unseen, "tests/cir/vec64_at.cir", "_Z6v64_atRKSt6vectorImSaImEEm", .unknown⟩
  , ⟨"tests/robust/robust_vec_pt_at.cir", "_Z18robust_vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm", .unknown, .accept, .unseen, "tests/cir/vec_pt_at.cir", "_Z11vec_pt_at_xRKSt6vectorI2PtSaIS0_EEm", .unknown⟩
  , ⟨"tests/robust/robust_vec_pt_at.cir", "_Z18robust_vec_pt_at_yRKSt6vectorI2PtSaIS0_EEm", .unknown, .accept, .unseen, "tests/cir/vec_pt_at.cir", "_Z11vec_pt_at_yRKSt6vectorI2PtSaIS0_EEm", .unknown⟩
  , ⟨"tests/robust/robust_pair2_sum.cir", "_Z20robust_pair2_sum_refRK5Pair2", .unknown, .accept, .unseen, "tests/cir/pair2_sum.cir", "_Z13pair2_sum_refRK5Pair2", .unknown⟩
  , ⟨"tests/robust/robust_arr_pt0.cir", "_Z16robust_arr_pt0_xRA4_K2Pt", .unknown, .accept, .unseen, "tests/cir/arr_pt0_x.cir", "_Z9arr_pt0_xRA4_K2Pt", .unknown⟩
  , ⟨"tests/robust/robust_guard_get.cir", "_Z16robust_guard_geti", .unknown, .accept, .unseen, "tests/cir/guard_get.cir", "_Z9guard_geti", .unknown⟩
  , ⟨"tests/robust/robust_switch_calc.cir", "robust_switch_calc", .unknown, .accept, .unseen, "tests/cir/switch_calc.cir", "switch_calc", .unknown⟩
  , ⟨"tests/robust/robust_sum_break.cir", "robust_sum_break", .noalias, .accept, .unseen, "tests/cir/sum_break.cir", "sum_break", .noalias⟩
  , ⟨"tests/robust/robust_div_i32.cir", "robust_div_i32", .unknown, .accept, .unseen, "tests/cir/sdiv.cir", "sdiv", .unknown⟩
  , ⟨"tests/robust/robust_gcd.cir", "robust_gcd", .unknown, .accept, .unseen, "tests/cir/gcd.cir", "gcd", .unknown⟩
  , ⟨"tests/robust/robust_add_i8.cir", "robust_add_i8", .unknown, .accept, .unseen, "tests/cir/add_i8.cir", "add_i8", .unknown⟩
  , ⟨"tests/robust/robust_rem_i32.cir", "robust_rem_i32", .unknown, .accept, .unseen, "tests/cir/srem.cir", "srem", .unknown⟩
  , ⟨"tests/robust/robust_sum_continue.cir", "robust_sum_continue", .noalias, .accept, .unseen, "tests/cir/sum_continue.cir", "sum_continue", .noalias⟩
  , ⟨"tests/robust/robust_find_first.cir", "robust_find_first", .noalias, .accept, .unseen, "tests/cir/find_first.cir", "find_first", .noalias⟩
  , ⟨"tests/robust/robust_do_while.cir", "robust_do_while", .noalias, .accept, .unseen, "tests/cir/sum_do.cir", "sum_do", .noalias⟩
  , ⟨"tests/robust/robust_switch_fall.cir", "robust_switch_fall", .unknown, .accept, .unseen, "tests/cir/switch_fall.cir", "switch_fall", .unknown⟩
  , ⟨"tests/robust/robust_cursor_fill.cir", "_Z11fill_cursorPimi", .unknown, .accept, .unseen, "tests/cir/cursor_fill.cir", "_Z11cursor_fillPimi", .unknown⟩
  , ⟨"tests/robust/robust_alias_observe.cir", "_Z13observe_aliasRiS_", .unknown, .accept, .unseen, "", "", .unknown⟩
  , ⟨"tests/robust/robust_delegate.cir", "_Z7rdl_useii", .unknown, .accept, .variation, "tests/cir/delegate.cir", "_Z7use_cmpii", .unknown⟩
  , ⟨"tests/robust/robust_defarg.cir", "_Z11rd_use_bumpi", .unknown, .accept, .variation, "tests/cir/defarg.cir", "_Z8use_bumpi", .unknown⟩
    -- Negatives: defined pipeline behavior is rejection.
  , ⟨"tests/robust/robust_caller_unknown.cir", "robust_caller", .unknown, .reject, .negative, "", "", .unknown⟩
  , ⟨"tests/robust/robust_escape.cir", "robust_escape", .unknown, .reject, .negative, "", "", .unknown⟩
  , ⟨"tests/robust/robust_float.cir", "robust_float", .unknown, .reject, .negative, "", "", .unknown⟩
  , ⟨"tests/robust/robust_throw.cir", "robust_throw", .unknown, .reject, .negative, "", "", .unknown⟩
  , ⟨"tests/robust/robust_alias_plain.cir", "robust_alias_plain", .unknown, .reject, .negative, "", "", .unknown⟩
  ]

/-- Erase the emitted function-name patterns (`<name>_fwd` defs and
    the `` `<name>` `` doc mention) from `t`, for name-insensitive
    emission comparison. Scoped to those patterns: a bare name like
    `add` also occurs inside the emitter header (`emit_correct_add`)
    on both sides asymmetrically. -/
def eraseName (t name : String) : String :=
  let step := fun (s pat repl : String) =>
    (s.splitOn pat).foldl (fun acc part =>
      if acc.isEmpty then part else acc ++ repl ++ part) ""
  let t := step t (name ++ "_fwd") "F_fwd"
  step t ("`" ++ name ++ "`") "`F`"

/-- End-to-end emission of one function; throws on any rejection
    (used for base programs, which must accept). -/
def emitOf (file func : String) (v : Verdict) : IO String := do
  let text ← IO.FS.readFile file
  match (Lower.lowerModule text [⟨func, v⟩]).find? (fun p => p.1 == func) with
  | some (_, .ok f) =>
    match emitFunc f with
    | .ok e =>
      let t := emitFileText (.ok e)
      if t.isEmpty then
        throw (IO.userError s!"robust: {file} {func} accepted but emits empty text (silent mis-model)")
      pure t
    | .error err =>
      throw (IO.userError s!"robust: {file} {func} unexpectedly emit-rejects: {repr err}")
  | some (_, .error r) =>
    throw (IO.userError s!"robust: {file} {func} unexpectedly rejects: [{repr r.code}] {r.message.take 160}")
  | none =>
    throw (IO.userError s!"robust: {file}: no result for {func} (harness bug)")

/-- Check one entry end-to-end. Returns the observed outcome and the
    number of checks performed. Throws on any outcome change. -/
def checkEntry (e : Entry) : IO (Outcome × Nat) := do
  let text ← IO.FS.readFile e.file
  match (Lower.lowerModule text [⟨e.func, e.verdict⟩]).find? (fun p => p.1 == e.func) with
  | none =>
    IO.println s!"ROBUST {e.file} {e.func} NO-RESULT (harness bug: function missing)"
    throw (IO.userError s!"robust-baseline: no result for {e.func} in {e.file}")
  | some (_, .error rej) =>
    unless e.expect == .reject do
      throw (IO.userError s!"robust-baseline: {e.file} {e.func} REJECTED [{repr rej.code}] but pinned {repr e.expect} (accept-rate drop or re-pin needed): {rej.message.take 160}")
    IO.println s!"ROBUST {e.file} {e.func} REJECT [{repr rej.code}] as-expected"
    pure (.reject, 1)
  | some (_, .ok f) =>
    match emitFunc f with
    | .error (.notFragment msg) =>
      unless e.expect == .emitReject do
        throw (IO.userError s!"robust-baseline: {e.file} {e.func} EMIT-REJECTS but pinned {repr e.expect}: {msg.take 160}")
      IO.println s!"ROBUST {e.file} {e.func} EMIT-REJECT as-expected: {msg.take 120}"
      pure (.emitReject, 1)
    | .ok _ =>
      unless e.expect == .accept do
        throw (IO.userError s!"robust-baseline: {e.file} {e.func} now ACCEPTS but pinned {repr e.expect} (possible silent mis-model; re-pin only with review)")
      let t ← emitOf e.file e.func e.verdict
      -- Determinism gate: a second end-to-end emission is identical.
      let t2 ← emitOf e.file e.func e.verdict
      unless t == t2 do
        throw (IO.userError s!"robust-baseline: nondeterministic emission for {e.func}")
      let mut checks := 2
      if !e.baseFile.isEmpty then
        let bt ← emitOf e.baseFile e.baseFunc e.baseVerdict
        unless eraseName t e.func == eraseName bt e.baseFunc do
          throw (IO.userError s!"robust-baseline: {e.func} emission differs from base {e.baseFunc} (lengths {t.length} vs {bt.length})")
        checks := checks + 1
      IO.println s!"ROBUST {e.file} {e.func} ACCEPT as-expected deterministic ({t.length} bytes)"
      pure (.accept, checks)

/-- Definition-order determinism: the same two definitions in
    opposite order must emit byte-identical per-function text. -/
def checkOrderPair : IO Unit := do
  let facts : List OracleFact :=
    [⟨"ord_add_a", .unknown⟩, ⟨"ord_add_b", .unknown⟩]
  let emitPair := fun file => do
    let text ← IO.FS.readFile file
    let mut out : List (String × String) := []
    for (n, r) in Lower.lowerModule text facts do
      match r with
      | .error rej =>
        throw (IO.userError s!"robust-baseline: order-pair {file} {n} rejects: {rej.message.take 120}")
      | .ok f =>
        match emitFunc f with
        | .error err =>
          throw (IO.userError s!"robust-baseline: order-pair {file} {n} emit-rejects: {repr err}")
        | .ok e => out := out ++ [(n, emitFileText (.ok e))]
    pure out
  let xa ← emitPair "tests/robust/robust_two_ab.cir"
  let xb ← emitPair "tests/robust/robust_two_ba.cir"
  let get := fun (l : List (String × String)) (n : String) =>
    (l.find? (fun (m, _) => m == n)).map (·.2)
  unless get xa "ord_add_a" == get xb "ord_add_a" &&
      get xa "ord_add_b" == get xb "ord_add_b" do
    throw (IO.userError
      "robust-baseline: per-function emission differs under definition reorder")
  IO.println "ROBUST order-pair per-function bytes identical under reorder [ok]"

def main : IO Unit := do
  let mut accepted := 0
  let mut emitRejects := 0
  let mut rejects := 0
  let mut checks := 0
  for e in corpus do
    let (outcome, n) ← checkEntry e
    checks := checks + n
    match outcome with
    | .accept => accepted := accepted + 1
    | .emitReject => emitRejects := emitRejects + 1
    | .reject => rejects := rejects + 1
  checkOrderPair
  checks := checks + 1
  unless accepted == pinnedAccepts do
    throw (IO.userError s!"robust-baseline: accept count {accepted} != pinned {pinnedAccepts} (held-out accept-rate regression or unreviewed widening)")
  IO.println s!"ROBUST-BASELINE accept={accepted}/{corpus.length} emit-reject={emitRejects} reject={rejects} checks={checks}"
  IO.println s!"ROBUSTBASELINE-OK accept={accepted}/{corpus.length} checks={checks}"

end RobustBaseline

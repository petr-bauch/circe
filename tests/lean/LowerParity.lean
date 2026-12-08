-- Lowering dual-run suite (Step 2.1).
--
-- For each covered function, old (`validateModule`) and new
-- (`lowerModule`) must agree exactly:
-- - both admit: emitted Lean text is byte-identical;
-- - both reject: same `RejectCode` and byte-identical message;
-- - mixed verdicts fail loudly.
--
-- Corpus: the three leaf families (`add`, `incr`, `choose`), the
-- robust add spellings (renamed/comment/dead-alloca), the four
-- report-only negatives whose rejections come from the ported
-- pre-pass (`alias`, `escape`, `float`, `throw`), the generic
-- ternary-max rejection, both functions of the definition-order
-- pair, and the 2.2 struct shapes (M2a leaf + entry, S2 `translate`).
-- Everything else is out of scope until its family migrates. A final
-- sweep asserts the allowlist admits nothing else across the corpus.
--
-- Run from the repo root: `lake env lean --run tests/lean/LowerParity.lean`
-- The driver (`lake exe circe-test`) runs `LowerParity.main`.
import Circe.Lower
import Circe.Emit
import Circe.Validator

namespace LowerParity

open CirParse

/-- One dual-run case. -/
def checkLower (file func : String) (fact : OracleFact) : IO Nat := do
  let text ← IO.FS.readFile file
  let oldM := validateModule text [fact]
  let newM := Lower.lowerModule text [fact]
  let oldR := oldM.find? (fun p => p.1 == func)
  let newR := newM.find? (fun p => p.1 == func)
  match oldR, newR with
  | none, _ => throw (IO.userError s!"lower-parity: old gate missing {func} in {file}")
  | _, none => throw (IO.userError s!"lower-parity: new gate missing {func} in {file}")
  | some (_, .ok fo), some (_, .ok fn) =>
    let to := emitFileText (emitFunc fo)
    let tn := emitFileText (emitFunc fn)
    if to == "" then
      throw (IO.userError s!"lower-parity: old emit empty for {func} in {file}")
    if tn == "" then
      throw (IO.userError s!"lower-parity: new gate admits but does not emit {func} in {file}")
    unless to == tn do
      throw (IO.userError s!"lower-parity: emit mismatch for {func} in {file}")
    IO.println s!"PASS lower {file} {func} [admit, identical]"
    pure 2
  | some (_, .error ro), some (_, .error rn) =>
    unless ro.code == rn.code do
      throw (IO.userError s!"lower-parity: reject-code mismatch for {func} in {file}: old {(repr ro.code).pretty} vs new {(repr rn.code).pretty}")
    unless ro.message == rn.message do
      throw (IO.userError s!"lower-parity: reject-message mismatch for {func} in {file}:\n--- old ---\n{ro.message}\n--- new ---\n{rn.message}")
    IO.println s!"PASS lower {file} {func} [reject {(repr ro.code).pretty}]"
    pure 2
  | some (_, .ok _), some (_, .error rn) =>
    throw (IO.userError s!"lower-parity: old admits but new rejects {func} in {file}: [{(repr rn.code).pretty}] {rn.message.take 200}")
  | some (_, .error ro), some (_, .ok _) =>
    throw (IO.userError s!"lower-parity: old rejects but new admits {func} in {file}: [{(repr ro.code).pretty}] {ro.message.take 200}")

/-- `.cir` files under a directory, sorted (mirrors `CirParity.cirFiles`). -/
def cirFiles (dir : String) : IO (List String) := do
  let out ← IO.Process.run { cmd := "ls", args := #[dir] }
  let fs := ((out.splitOn "\n").filter (·.endsWith ".cir")).map (fun f => dir ++ "/" ++ f)
  pure (fs.toArray.qsort (· < ·)).toList

/-- Every function the new pipeline admits across `tests/cir` +
    `tests/robust` under an `unknown` verdict must be in this list
    (precision guard: the allowlist may only admit migrated families).
    Verdict-driven admits (`incr`'s `noalias`) are covered by the
    dual-run cases above, not by the sweep. -/
def knownAdmits : List (String × String) :=
  [ ("tests/cir/add.cir", "add")
  , ("tests/cir/choose_ptr.cir", "choose")
  , ("tests/robust/robust_add_renamed.cir", "robust_add_renamed")
  , ("tests/robust/robust_add_comment.cir", "robust_add_comment")
  , ("tests/robust/robust_add_dead.cir", "robust_add_dead")
  , ("tests/robust/robust_two_ab.cir", "ord_add_a")
  , ("tests/robust/robust_two_ab.cir", "ord_add_b")
  , ("tests/cir/point_sum_ref.cir", "_ZNK5Point3sumEv")
  , ("tests/cir/point_sum_ref.cir", "_Z13point_sum_refRK5Point")
  , ("tests/cir/struct_by_value.cir", "translate")
  , ("tests/cir/move_int.cir", "_Z8move_intii")
  , ("tests/cir/ns_add.cir", "_ZN2ns3addEii")
  , ("tests/cir/overload_add.cir", "_Z3addii")
  , ("tests/cir/wr_pair.cir", "wr_pair")
  , ("tests/cir/cond_pair.cir", "cond_pair")
  , ("tests/cir/add64.cir", "add64")
  , ("tests/cir/addu64.cir", "addu64")
  , ("tests/cir/neg.cir", "neg")
  , ("tests/cir/sdiv.cir", "sdiv")
  , ("tests/cir/xor_u32.cir", "xor_u32")
  , ("tests/cir/and_u32.cir", "and_u32")
  , ("tests/cir/or_u32.cir", "or_u32")
  , ("tests/cir/shl_u32.cir", "shl_u32")
  , ("tests/cir/shr_u32.cir", "shr_u32")
  , ("tests/cir/add_caller.cir", "add_caller")
  , ("tests/cir/alias_incr_ref.cir", "_Z14alias_incr_refRi")
  , ("tests/cir/overload_add.cir", "_Z3addiii")
  , ("tests/cir/alias_reborrow.cir", "_Z14alias_reborrowRi")
  , ("tests/cir/alias_reborrow34.cir", "_Z16alias_reborrow34Ri")
  , ("tests/cir/acc_two.cir", "_ZN3AccC2Ev")
  , ("tests/cir/acc_two.cir", "_ZN3Acc3addEi")
  , ("tests/cir/acc_two.cir", "_ZNK3Acc3getEv")
  , ("tests/cir/acc_two.cir", "_ZN3AccD2Ev")
  , ("tests/cir/move_acc.cir", "_ZN3AccC2Ev")
  , ("tests/cir/move_acc.cir", "_ZN3Acc3addEi")
  , ("tests/cir/move_acc.cir", "_ZNK3Acc3getEv")
  , ("tests/cir/move_acc.cir", "_ZN3AccD2Ev")
  , ("tests/cir/scope_early.cir", "_ZN3AccC2Ev")
  , ("tests/cir/scope_early.cir", "_ZN3Acc3addEi")
  , ("tests/cir/scope_early.cir", "_ZNK3Acc3getEv")
  , ("tests/cir/scope_early.cir", "_ZN3AccD2Ev")
  , ("tests/robust/robust_sum_while.cir", "robust_sum_while")
  , ("tests/robust/robust_caller_unknown.cir", "robust_caller")
  , ("tests/robust/robust_struct_triple.cir", "robust_struct_triple")
  , ("tests/cir/cls.cir", "cls")
  , ("tests/cir/cls_dense.cir", "cls_dense")
  , ("tests/cir/cls_fall.cir", "cls_fall")
  , ("tests/cir/cls_add.cir", "cls_add")
  , ("tests/cir/cls_break.cir", "cls_break")
  , ("tests/cir/acc_two.cir", "_Z7acc_twoii")
  , ("tests/cir/move_acc.cir", "_Z8move_accii")
  , ("tests/cir/move_acc.cir", "_ZN3AccC2EOS_")
  , ("tests/cir/scope_early.cir", "_Z11scope_earlyii")
  , ("tests/cir/tadd.cir", "_Z4taddIiET_S0_S0_")
  , ("tests/cir/tadd.cir", "_Z4taddIlET_S0_S0_")
  , ("tests/robust/robust_two_ba.cir", "ord_add_a")
  , ("tests/robust/robust_two_ba.cir", "ord_add_b")
  ]

/-- Corpus-wide precision sweep: run `lowerFunc` (unknown verdict) over
    every function of every `.cir` file; anything admitted outside
    `knownAdmits` is a loud failure. Returns the admitted count. -/
def sweepNoSurprise : IO Nat := do
  let mut admits := 0
  let mut skipped := 0
  for fp in (← cirFiles "tests/cir") ++ (← cirFiles "tests/robust") do
    let text ← IO.FS.readFile fp
    match parseCirModule text with
    | .error _ => skipped := skipped + 1
    | .ok m =>
      for f in m.funcs do
        match Lower.lowerFunc f ⟨f.sig.name, .unknown⟩ with
        | .error _ => pure ()
        | .ok _ =>
          admits := admits + 1
          unless knownAdmits.contains (fp, f.sig.name) do
            throw (IO.userError s!"lower-parity: surprise admit {fp} {f.sig.name}")
  IO.println s!"sweep admits={admits} skipped-parse={skipped}"
  pure admits

def main : IO Unit := do
  let mut checks := 0
  let cases : List (String × String × OracleFact) :=
    [ ("tests/cir/add.cir", "add", ⟨"add", .unknown⟩)
    , ("tests/cir/incr_ptr.cir", "incr", ⟨"incr", .noalias⟩)
    , ("tests/cir/choose_ptr.cir", "choose", ⟨"choose", .noalias⟩)
    , ("tests/robust/robust_add_renamed.cir", "robust_add_renamed", ⟨"robust_add_renamed", .unknown⟩)
    , ("tests/robust/robust_add_comment.cir", "robust_add_comment", ⟨"robust_add_comment", .unknown⟩)
    , ("tests/robust/robust_add_dead.cir", "robust_add_dead", ⟨"robust_add_dead", .unknown⟩)
    , ("tests/robust/robust_alias_plain.cir", "robust_alias_plain", ⟨"robust_alias_plain", .unknown⟩)
    , ("tests/robust/robust_escape.cir", "robust_escape", ⟨"robust_escape", .unknown⟩)
    , ("tests/robust/robust_float.cir", "robust_float", ⟨"robust_float", .unknown⟩)
    , ("tests/robust/robust_throw.cir", "robust_throw", ⟨"robust_throw", .unknown⟩)
    , ("tests/robust/robust_max_ternary.cir", "robust_max", ⟨"robust_max", .unknown⟩)
    , ("tests/robust/robust_two_ab.cir", "ord_add_a", ⟨"ord_add_a", .unknown⟩)
    , ("tests/robust/robust_two_ab.cir", "ord_add_b", ⟨"ord_add_b", .unknown⟩)
    , ("tests/cir/point_sum_ref.cir", "_ZNK5Point3sumEv", ⟨"_ZNK5Point3sumEv", .unknown⟩)
    , ("tests/cir/point_sum_ref.cir", "_Z13point_sum_refRK5Point", ⟨"_Z13point_sum_refRK5Point", .unknown⟩)
    , ("tests/cir/struct_by_value.cir", "translate", ⟨"translate", .unknown⟩)
    , ("tests/cir/move_int.cir", "_Z8move_intii", ⟨"_Z8move_intii", .unknown⟩)
    , ("tests/cir/ns_add.cir", "_ZN2ns3addEii", ⟨"_ZN2ns3addEii", .unknown⟩)
    , ("tests/cir/overload_add.cir", "_Z3addii", ⟨"_Z3addii", .unknown⟩)
    , ("tests/cir/wr_pair.cir", "wr_pair", ⟨"wr_pair", .noalias⟩)
    , ("tests/cir/cond_pair.cir", "cond_pair", ⟨"cond_pair", .noalias⟩)
    , ("tests/cir/add64.cir", "add64", ⟨"add64", .unknown⟩)
    , ("tests/cir/addu64.cir", "addu64", ⟨"addu64", .unknown⟩)
    , ("tests/cir/neg.cir", "neg", ⟨"neg", .unknown⟩)
    , ("tests/cir/sdiv.cir", "sdiv", ⟨"sdiv", .unknown⟩)
    , ("tests/cir/xor_u32.cir", "xor_u32", ⟨"xor_u32", .unknown⟩)
    , ("tests/cir/and_u32.cir", "and_u32", ⟨"and_u32", .unknown⟩)
    , ("tests/cir/or_u32.cir", "or_u32", ⟨"or_u32", .unknown⟩)
    , ("tests/cir/shl_u32.cir", "shl_u32", ⟨"shl_u32", .unknown⟩)
    , ("tests/cir/shr_u32.cir", "shr_u32", ⟨"shr_u32", .unknown⟩)
    , ("tests/cir/add_caller.cir", "add_caller", ⟨"add_caller", .unknown⟩)
    , ("tests/cir/alias_incr_ref.cir", "_Z14alias_incr_refRi", ⟨"_Z14alias_incr_refRi", .unknown⟩)
    , ("tests/cir/overload_add.cir", "_Z3addiii", ⟨"_Z3addiii", .unknown⟩)
    , ("tests/cir/alias_reborrow.cir", "_Z14alias_reborrowRi", ⟨"_Z14alias_reborrowRi", .unknown⟩)
    , ("tests/cir/alias_reborrow34.cir", "_Z16alias_reborrow34Ri", ⟨"_Z16alias_reborrow34Ri", .unknown⟩)
    , ("tests/cir/acc_two.cir", "_ZN3AccC2Ev", ⟨"_ZN3AccC2Ev", .unknown⟩)
    , ("tests/cir/acc_two.cir", "_ZN3Acc3addEi", ⟨"_ZN3Acc3addEi", .unknown⟩)
    , ("tests/cir/acc_two.cir", "_ZNK3Acc3getEv", ⟨"_ZNK3Acc3getEv", .unknown⟩)
    , ("tests/cir/acc_two.cir", "_ZN3AccD2Ev", ⟨"_ZN3AccD2Ev", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZN3AccC2Ev", ⟨"_ZN3AccC2Ev", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZN3Acc3addEi", ⟨"_ZN3Acc3addEi", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZNK3Acc3getEv", ⟨"_ZNK3Acc3getEv", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZN3AccD2Ev", ⟨"_ZN3AccD2Ev", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_ZN3AccC2Ev", ⟨"_ZN3AccC2Ev", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_ZN3Acc3addEi", ⟨"_ZN3Acc3addEi", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_ZNK3Acc3getEv", ⟨"_ZNK3Acc3getEv", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_ZN3AccD2Ev", ⟨"_ZN3AccD2Ev", .unknown⟩)
    , ("tests/robust/robust_sum_while.cir", "robust_sum_while", ⟨"robust_sum_while", .unknown⟩)
    , ("tests/robust/robust_sum_while.cir", "robust_sum_while", ⟨"robust_sum_while", .noalias⟩)
    , ("tests/robust/robust_caller_unknown.cir", "robust_caller", ⟨"robust_caller", .unknown⟩)
    , ("tests/robust/robust_caller_unknown.cir", "robust_caller", ⟨"robust_caller", .noalias⟩)
    , ("tests/robust/robust_struct_triple.cir", "robust_struct_triple", ⟨"robust_struct_triple", .unknown⟩)
    , ("tests/robust/robust_struct_triple.cir", "robust_struct_triple", ⟨"robust_struct_triple", .noalias⟩)
    , ("tests/cir/cls.cir", "cls", ⟨"cls", .unknown⟩)
    , ("tests/cir/cls_dense.cir", "cls_dense", ⟨"cls_dense", .unknown⟩)
    , ("tests/cir/cls_fall.cir", "cls_fall", ⟨"cls_fall", .unknown⟩)
    , ("tests/cir/cls_add.cir", "cls_add", ⟨"cls_add", .unknown⟩)
    , ("tests/cir/cls_break.cir", "cls_break", ⟨"cls_break", .unknown⟩)
    , ("tests/cir/acc_two.cir", "_Z7acc_twoii", ⟨"_Z7acc_twoii", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_Z8move_accii", ⟨"_Z8move_accii", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZN3AccC2EOS_", ⟨"_ZN3AccC2EOS_", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_Z11scope_earlyii", ⟨"_Z11scope_earlyii", .unknown⟩)
    , ("tests/cir/tadd.cir", "_Z4taddIiET_S0_S0_", ⟨"_Z4taddIiET_S0_S0_", .unknown⟩)
    , ("tests/cir/tadd.cir", "_Z4taddIlET_S0_S0_", ⟨"_Z4taddIlET_S0_S0_", .unknown⟩)
    , ("tests/robust/robust_two_ba.cir", "ord_add_a", ⟨"ord_add_a", .unknown⟩)
    , ("tests/robust/robust_two_ba.cir", "ord_add_b", ⟨"ord_add_b", .unknown⟩)
    ]
  for (file, func, fact) in cases do
    checks := checks + (← checkLower file func fact)
  checks := checks + (← sweepNoSurprise)
  IO.println s!"LOWERPARITY-OK checks={checks}"

end LowerParity

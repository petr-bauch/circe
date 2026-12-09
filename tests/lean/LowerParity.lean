-- Lowering dual-run suite (Step 2.1).
--
-- For each covered function, old (`validateModule`) and new
-- (`lowerModule`) must agree exactly:
-- - both admit: emitted Lean text is byte-identical;
-- - both reject: same `RejectCode` and byte-identical message;
-- - mixed verdicts fail loudly.
--
-- Corpus: every migrated family through 2.15 (leaf/entry shapes with
-- their file cases), the robust negatives, old-gate-adversarial
-- rejects, and inline crafted spellings: the `box_through` leak
-- (1-`new`/0-`delete`, same golden) plus the five box adversarials
-- (missing `new`, unguarded `delete`, double-`delete`, wrong size,
-- `cir.try`). Inline texts stay in this file: the `cleanup`-bearing
-- adversarials cannot live in `tests/cir` (the M2 setup gate rejects
-- `cir.cleanup` in unpaired C-corpus files). A final sweep asserts
-- the allowlist admits nothing else across the corpus.
--
-- Run from the repo root: `lake env lean --run tests/lean/LowerParity.lean`
-- The driver (`lake exe circe-test`) runs `LowerParity.main`.
import Circe.Lower
import Circe.Emit
import Circe.Validator

namespace LowerParity

open CirParse

/-- One dual-run comparison over module text (`label` names the case in
    reports; file cases pass their path, inline cases a tag). -/
def checkLowerCore (label text func : String) (fact : OracleFact) : IO Nat := do
  let oldM := validateModule text [fact]
  let newM := Lower.lowerModule text [fact]
  let oldR := oldM.find? (fun p => p.1 == func)
  let newR := newM.find? (fun p => p.1 == func)
  match oldR, newR with
  | none, _ => throw (IO.userError s!"lower-parity: old gate missing {func} in {label}")
  | _, none => throw (IO.userError s!"lower-parity: new gate missing {func} in {label}")
  | some (_, .ok fo), some (_, .ok fn) =>
    let to := emitFileText (emitFunc fo)
    let tn := emitFileText (emitFunc fn)
    if to == "" then
      throw (IO.userError s!"lower-parity: old emit empty for {func} in {label}")
    if tn == "" then
      throw (IO.userError s!"lower-parity: new gate admits but does not emit {func} in {label}")
    unless to == tn do
      throw (IO.userError s!"lower-parity: emit mismatch for {func} in {label}")
    IO.println s!"PASS lower {label} {func} [admit, identical]"
    pure 2
  | some (_, .error ro), some (_, .error rn) =>
    unless ro.code == rn.code do
      throw (IO.userError s!"lower-parity: reject-code mismatch for {func} in {label}: old {(repr ro.code).pretty} vs new {(repr rn.code).pretty}")
    unless ro.message == rn.message do
      throw (IO.userError s!"lower-parity: reject-message mismatch for {func} in {label}:\n--- old ---\n{ro.message}\n--- new ---\n{rn.message}")
    IO.println s!"PASS lower {label} {func} [reject {(repr ro.code).pretty}]"
    pure 2
  | some (_, .ok _), some (_, .error rn) =>
    throw (IO.userError s!"lower-parity: old admits but new rejects {func} in {label}: [{(repr rn.code).pretty}] {rn.message.take 200}")
  | some (_, .error ro), some (_, .ok _) =>
    throw (IO.userError s!"lower-parity: old rejects but new admits {func} in {label}: [{(repr ro.code).pretty}] {ro.message.take 200}")


/-- One dual-run case over a `.cir` file. -/
def checkLower (file func : String) (fact : OracleFact) : IO Nat := do
  let text ← IO.FS.readFile file
  checkLowerCore file text func fact

/-- One dual-run case over inline module text (crafted spellings that
    cannot live in `tests/cir`: the `cleanup`-bearing adversarials are
    rejected from the unpaired C corpus by the M2 setup gate). -/
def checkLowerText (label text func : String) (fact : OracleFact) : IO Nat :=
  checkLowerCore label text func fact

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
  , ("tests/cir/box_through.cir", "_Z11box_throughi")
  , ("tests/cir/sum_array.cir", "sum_array")
  , ("tests/robust/robust_sum_extratemp.cir", "robust_sum_extratemp")
  , ("tests/cir/sum_norestrict.cir", "sum_norestrict")
  , ("tests/cir/sum_caller.cir", "sum_caller")
  , ("tests/cir/nested_sum.cir", "nested_sum")
  , ("tests/cir/skip_sum.cir", "skip_sum")
  , ("tests/cir/find_eq.cir", "find_eq")
  , ("tests/cir/array_sum.cir", "_Z9array_sumRKSt5arrayIiLm4EE")
  , ("tests/cir/array_sum.cir", "_ZNKSt5arrayIiLm4EEixEm")
  , ("tests/cir/array_sum.cir", "_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim")
  , ("tests/cir/conc_incr_racy.cir", "conc_incr_racy")
  , ("tests/cir/array_sort_sum.cir", "_Z14insertion_sortRSt5arrayIjLm4EE")
  , ("tests/cir/array_sort_sum.cir", "_ZNSt5arrayIjLm4EEixEm")
  , ("tests/cir/array_sort_sum.cir", "_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm")
  , ("tests/cir/array_sort_sum.cir", "_Z14array_sort_sumv")
  , ("tests/cir/array_sort_sum8.cir", "_Z15insertion_sort8RSt5arrayIjLm8EE")
  , ("tests/cir/array_sort_sum8.cir", "_ZNSt5arrayIjLm8EEixEm")
  , ("tests/cir/array_sort_sum8.cir", "_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm")
  , ("tests/cir/array_sort_sum8.cir", "_Z15array_sort_sum8v")
  , ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b")
  , ("tests/cir/alias_cond2.cir", "_Z11alias_cond2RiS_bb")
  , ("tests/cir/alias_both.cir", "_Z10alias_bothRiS_")
  , ("tests/cir/span_sum.cir", "_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv")
  , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv")
  , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EEixEm")
  , ("tests/cir/span_sum.cir", "_Z8span_sumSt4spanIKiLm18446744073709551615EE")
  , ("tests/cir/acc_two.cir", "_Z7acc_twoii")
  , ("tests/cir/move_acc.cir", "_Z8move_accii")
  , ("tests/cir/move_acc.cir", "_ZN3AccC2EOS_")
  , ("tests/cir/scope_early.cir", "_Z11scope_earlyii")
  , ("tests/cir/tadd.cir", "_Z4taddIiET_S0_S0_")
  , ("tests/cir/tadd.cir", "_Z4taddIlET_S0_S0_")
  , ("tests/robust/robust_two_ba.cir", "ord_add_a")
  , ("tests/robust/robust_two_ba.cir", "ord_add_b")
  , ("tests/cir/view_sum.cir", "_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE")
  , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv")
  , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv")
  , ("tests/cir/ini_lookup.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i")
  , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv")
  , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm")
  , ("tests/cir/ini_multi.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i")
  , ("tests/cir/ini_multi.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv")
  , ("tests/cir/ini_multi.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm")
  , ("tests/cir/opt_deref.cir", "_Z9opt_derefRKSt8optionalIiE")
  , ("tests/cir/opt_deref.cir", "_ZNKSt8optionalIiE9has_valueEv")
  , ("tests/cir/opt_deref.cir", "_ZNKRSt8optionalIiEdeEv")
  , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv")
  , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv")
  , ("tests/cir/opt_deref.cir", "_ZNKSt22_Optional_payload_baseIiE6_M_getEv")
  , ("tests/cir/opt_value.cir", "_Z15opt_val_guardedRKSt8optionalIiE")
  , ("tests/cir/opt_value.cir", "_ZNKSt8optionalIiE9has_valueEv")
  , ("tests/cir/opt_value.cir", "_ZNKRSt8optionalIiE5valueEv")
  , ("tests/cir/opt_value.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv")
  , ("tests/cir/opt_value.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv")
  , ("tests/cir/opt_value.cir", "_ZSt27__throw_bad_optional_accessv")
  , ("tests/cir/opt_value.cir", "_ZNKSt22_Optional_payload_baseIiE6_M_getEv")
  , ("tests/cir/vec_binary_search.cir", "_Z17vec_binary_searchRKSt6vectorIiSaIiEEi")
  , ("tests/cir/vec_find.cir", "_Z8vec_findRKSt6vectorIiSaIiEEi")
  , ("tests/cir/vec_search.cir", "_Z10vec_searchRKSt6vectorIiSaIiEES3_")
  , ("tests/cir/vec_mismatch.cir", "_Z12vec_mismatchRKSt6vectorIiSaIiEES3_")
  , ("tests/cir/vec_two_sum.cir", "_Z11vec_two_sumRKSt6vectorIiSaIiEEi")
  , ("tests/cir/max_subarray.cir", "_Z12max_subarrayRKSt6vectorIiSaIiEE")
  , ("tests/cir/mat_at.cir", "_Z6mat_atRKSt6vectorIiSaIiEEmmm")
  , ("tests/cir/mark_count.cir", "_Z10mark_countRKSt6vectorIiSaIiEERS1_m")
  , ("tests/cir/stack_push.cir", "_Z10stack_pushRSt6vectorIiSaIiEEmi")
  , ("tests/cir/vec_selection_sort.cir", "_Z9min_indexRKSt6vectorIiSaIiEEm")
  , ("tests/cir/vec_selection_sort.cir", "_Z18vec_selection_sortRSt6vectorIiSaIiEE")
  , ("tests/cir/vec_reverse.cir", "_Z11vec_reverseRSt6vectorIiSaIiEE")
  , ("tests/cir/vec_seg_reverse.cir", "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm")
  , ("tests/cir/vec_rotate.cir", "_Z10vec_rotateRSt6vectorIiSaIiEEm")
  , ("tests/cir/vec_remove.cir", "_Z10vec_removeRSt6vectorIiSaIiEEi")
  , ("tests/cir/vec_partial_sum.cir", "_Z15vec_partial_sumRSt6vectorIiSaIiEE")
  , ("tests/cir/vec_transform_add.cir", "_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i")
  , ("tests/cir/vec_partition.cir", "_Z13vec_partitionRSt6vectorIiSaIiEEi")
  , ("tests/cir/vec_copy_if.cir", "_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i")
  , ("tests/cir/vec_reverse_copy.cir", "_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_")
  , ("tests/cir/vec_union.cir", "_Z9vec_unionRSt6vectorIiSaIiEES2_S2_")
  , ("tests/cir/vec_difference.cir", "_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_")
  , ("tests/cir/vec_intersect.cir", "_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_")
  , ("tests/cir/vec_merge_into.cir", "_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1_")
  , ("tests/cir/vec_merge_sort.cir", "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm")
  , ("tests/cir/vec_merge_sort.cir", "_Z14vec_merge_sortRSt6vectorIiSaIiEES2_")
  , ("tests/cir/vec_partition_copy.cir", "_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i")
  , ("tests/cir/vec_unique.cir", "_Z10vec_uniqueRSt6vectorIiSaIiEE")
  , ("tests/cir/vec_unique_copy.cir", "_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_")
  , ("tests/cir/bfs_order.cir", "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm")
  , ("tests/cir/dfs_reachable.cir", "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm")
  , ("tests/cir/dijkstra.cir", "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm")
  , ("tests/cir/heap_sort.cir", "_Z9heap_sortRSt6vectorIiSaIiEEm")
  , ("tests/cir/vec_quicksort.cir", "_Z13vec_quicksortRSt6vectorIiSaIiEEmm")
  , ("tests/cir/linked_reverse.cir", "_Z12list_reverseP4Node")
  , ("tests/cir/list_length.cir", "_Z11list_lengthP4Node")
  , ("tests/cir/list_find.cir", "_Z9list_findP4Nodei")
  , ("tests/cir/list_copy.cir", "_Z9list_copyP4Node")
  , ("tests/cir/list_clear.cir", "_Z10list_clearP4Node")
  , ("tests/cir/list_erase.cir", "_Z10list_eraseP4Nodei")
  , ("tests/cir/list_filter.cir", "_Z11list_filterP4Nodei")
  , ("tests/cir/list_middle.cir", "_Z11list_middleP4Node")
  , ("tests/cir/list_unique.cir", "_Z11list_uniqueP4Node")
  , ("tests/cir/list_sorted_insert.cir", "_Z18list_sorted_insertP4Nodei")
  , ("tests/cir/list_rotate_left.cir", "_Z16list_rotate_leftP4Nodem")
  , ("tests/cir/push_front.cir", "_Z10push_frontP4Nodei")
  , ("tests/cir/bst_search.cir", "bst_search")
  , ("tests/cir/bst_insert.cir", "bst_insert")
  , ("tests/cir/vec_at_one.cir", "_Z10vec_at_oneRKSt6vectorIiSaIiEE")
  , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_at_sum.cir", "_Z10vec_at_sumRKSt6vectorIiSaIiEE")
  , ("tests/cir/vec_at_sum.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_at_sum.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_at_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_at_sum.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_read_sum.cir", "_Z12vec_read_sumRKSt6vectorIiSaIiEE")
  , ("tests/cir/vec_read_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_read_sum.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_at_set.cir", "_Z10vec_at_setRSt6vectorIiSaIiEEmi")
  , ("tests/cir/vec_at_set.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_at_set.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEEixEm")

  , ("tests/cir/bfs_order.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/bfs_order.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/bfs_order.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/bfs_order.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/bfs_order.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/bfs_order.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dfs_grow.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/dfs_grow.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dfs_grow.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/dfs_grow.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dfs_grow.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dfs_grow.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dfs_reachable.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/dfs_reachable.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dfs_reachable.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/dfs_reachable.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dfs_reachable.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dfs_reachable.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dijkstra.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/dijkstra.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dijkstra.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/dijkstra.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/dijkstra.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/dijkstra.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/heap_sort.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/heap_sort.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/heap_sort.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/heap_sort.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/list_rev.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/list_rev.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/list_rev.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/list_rev.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/mark_count.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/mark_count.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/mark_count.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/mark_count.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/mark_count.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/mark_count.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/mat_at.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/mat_at.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/mat_at.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/mat_at.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/max_subarray.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/max_subarray.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/max_subarray.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/max_subarray.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/stack_push.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/stack_push.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/stack_push.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/stack_push.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_binary_search.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_binary_search.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_binary_search.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_binary_search.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_copy_if.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_copy_if.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_copy_if.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_copy_if.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_copy_if.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_copy_if.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_difference.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_difference.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_difference.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_difference.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_erase_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_erase_sum.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_find.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_find.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_find.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_find.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_insert_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_insert_sum.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_intersect.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_intersect.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_intersect.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_intersect.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_merge_into.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_merge_into.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_merge_into.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_merge_into.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_merge_into.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_merge_into.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_merge_sort.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_merge_sort.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_merge_sort.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_merge_sort.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_merge_sort.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_merge_sort.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_mismatch.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_mismatch.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_mismatch.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_mismatch.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_partial_sum.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_partial_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_partial_sum.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_partial_sum.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_partition.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_partition.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_partition.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_partition.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_partition_copy.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_partition_copy.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_partition_copy.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_partition_copy.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_partition_copy.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_partition_copy.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_push_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_push_sum.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_quicksort.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_quicksort.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_quicksort.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_quicksort.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_remove.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_remove.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_remove.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_remove.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_reserve_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_reserve_sum.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_reverse.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_reverse.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_reverse.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_reverse.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_reverse_copy.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_rotate.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_search.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_search.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_search.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_search.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_seg_reverse.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_seg_reverse.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_seg_reverse.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_seg_reverse.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_selection_sort.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_selection_sort.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_selection_sort.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_selection_sort.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_selection_sort.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_selection_sort.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_transform_add.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_transform_add.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_transform_add.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_transform_add.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_transform_add.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_transform_add.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_two_sum.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_two_sum.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_two_sum.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_two_sum.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_union.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_union.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_union.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_union.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_unique.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_unique.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_unique.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_unique.cir", "_ZNSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_unique_copy.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm")
  , ("tests/cir/vec_unique_copy.cir", "_ZNKSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_unique_copy.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv")
  , ("tests/cir/vec_unique_copy.cir", "_ZNKSt6vectorIiSaIiEEixEm")
  , ("tests/cir/vec_unique_copy.cir", "_ZNSt6vectorIiSaIiEE2atEm")
  , ("tests/cir/vec_unique_copy.cir", "_ZNSt6vectorIiSaIiEEixEm")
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

/-- Leak spelling (M1d): 1 `new`, 0 `delete`, no `cleanup` — same
    golden as the entry (copied from `GoldenBox.checkLeakBox`). -/
def boxLeakText : String :=
  "module {\n  cir.func @_Z11box_throughi(%arg0: !s32i {llvm.noundef}) -> (!s32i {llvm.noundef}) attributes {\"nothrow\"} {\n"
  ++ "    %s = cir.const #cir.int<4> : !u64i\n"
  ++ "    %p = cir.call @_Znwm(%s) {allocsize = array<i32: 0>, builtin} : (!u64i) -> (!cir.ptr<!void>)\n"
  ++ "    %b = cir.cast bitcast %p : !cir.ptr<!void> -> !cir.ptr<!rec_Box>\n"
  ++ "    %m = cir.get_member %b[0] {name = \"x\"} : !cir.ptr<!rec_Box> -> !cir.ptr<!s32i>\n"
  ++ "    cir.store %arg0, %m : !s32i, !cir.ptr<!s32i>\n"
  ++ "    %v = cir.load %m : !cir.ptr<!s32i>, !s32i\n"
  ++ "    cir.return %v : !s32i\n  }\n}"
  ++ "  cir.func private @_Znwm(!u64i) -> (!cir.ptr<!void>) attributes {allocsize = array<i32: 0>} loc(#loc)\n}"

/-- Missing `new`: a `cleanup`-scoped delete without `_Znwm` (copied
    from `GoldenBox.advNoNew`). -/
def boxAdvNoNew : String :=
  "module {\n  cir.func @nnew(%arg0: !s32i {llvm.noundef}) -> (!s32i {llvm.noundef}) attributes {\"nothrow\"} {\n"
  ++ "    %n = cir.const #cir.ptr<null> : !cir.ptr<!rec_Box>\n"
  ++ "    %c = cir.cmp ne %arg0, %n : !cir.ptr<!rec_Box>\n"
  ++ "    cir.if %c {\n"
  ++ "      cir.cleanup.scope {\n        cir.yield\n      } cleanup normal {\n"
  ++ "        %b = cir.cast bitcast %arg0 : !s32i -> !cir.ptr<!void>\n"
  ++ "        %s = cir.const #cir.int<4> : !u64i\n"
  ++ "        cir.call @_ZdlPvm(%b, %s) : (!cir.ptr<!void>, !u64i) -> ()\n"
  ++ "        cir.yield\n      }\n    }\n"
  ++ "    cir.return %arg0 : !s32i\n  }\n}"

/-- Unguarded `delete` (copied from `GoldenBox.advNoGuard`). -/
def boxAdvNoGuard : String :=
  "module {\n  cir.func @ngrd(%arg0: !s32i {llvm.noundef}) -> (!s32i {llvm.noundef}) attributes {\"nothrow\"} {\n"
  ++ "    %s = cir.const #cir.int<4> : !u64i\n"
  ++ "    %p = cir.call @_Znwm(%s) : (!u64i) -> (!cir.ptr<!void>)\n"
  ++ "    %b = cir.cast bitcast %p : !cir.ptr<!void> -> !cir.ptr<!rec_Box>\n"
  ++ "    %m = cir.get_member %b[0] {name = \"x\"} : !cir.ptr<!rec_Box> -> !cir.ptr<!s32i>\n"
  ++ "    cir.store %arg0, %m : !s32i, !cir.ptr<!s32i>\n"
  ++ "    cir.cleanup.scope {\n      cir.yield\n    } cleanup normal {\n"
  ++ "      %d = cir.cast bitcast %b : !cir.ptr<!rec_Box> -> !cir.ptr<!void>\n"
  ++ "      cir.call @_ZdlPvm(%d, %s) : (!cir.ptr<!void>, !u64i) -> ()\n"
  ++ "      cir.yield\n    }\n"
  ++ "    %v = cir.load %m : !cir.ptr<!s32i>, !s32i\n"
  ++ "    cir.return %v : !s32i\n  }\n}"

/-- Double-`delete` (copied from `GoldenBox.advDoubleDelete`). -/
def boxAdvDoubleDelete : String :=
  "module {\n  cir.func @ddel(%arg0: !s32i {llvm.noundef}) -> (!s32i {llvm.noundef}) attributes {\"nothrow\"} {\n"
  ++ "    %s = cir.const #cir.int<4> : !u64i\n"
  ++ "    %p = cir.call @_Znwm(%s) : (!u64i) -> (!cir.ptr<!void>)\n"
  ++ "    %b = cir.cast bitcast %p : !cir.ptr<!void> -> !cir.ptr<!rec_Box>\n"
  ++ "    %m = cir.get_member %b[0] {name = \"x\"} : !cir.ptr<!rec_Box> -> !cir.ptr<!s32i>\n"
  ++ "    cir.store %arg0, %m : !s32i, !cir.ptr<!s32i>\n"
  ++ "    %d = cir.cast bitcast %b : !cir.ptr<!rec_Box> -> !cir.ptr<!void>\n"
  ++ "    cir.call @_ZdlPvm(%d, %s) : (!cir.ptr<!void>, !u64i) -> ()\n"
  ++ "    cir.call @_ZdlPvm(%d, %s) : (!cir.ptr<!void>, !u64i) -> ()\n"
  ++ "    %v = cir.load %m : !cir.ptr<!s32i>, !s32i\n"
  ++ "    cir.return %v : !s32i\n  }\n}"

/-- Wrong size const (copied from `GoldenBox.advWrongSize`). -/
def boxAdvWrongSize : String :=
  "module {\n  cir.func @wsz(%arg0: !s32i {llvm.noundef}) -> (!s32i {llvm.noundef}) attributes {\"nothrow\"} {\n"
  ++ "    %s = cir.const #cir.int<8> : !u64i\n"
  ++ "    %p = cir.call @_Znwm(%s) : (!u64i) -> (!cir.ptr<!void>)\n"
  ++ "    %b = cir.cast bitcast %p : !cir.ptr<!void> -> !cir.ptr<!rec_Box>\n"
  ++ "    %m = cir.get_member %b[0] {name = \"x\"} : !cir.ptr<!rec_Box> -> !cir.ptr<!s32i>\n"
  ++ "    cir.store %arg0, %m : !s32i, !cir.ptr<!s32i>\n"
  ++ "    %v = cir.load %m : !cir.ptr<!s32i>, !s32i\n"
  ++ "    cir.return %v : !s32i\n  }\n}"

/-- `cir.try` beside a valid shape (copied from `GoldenBox.advTryBox`). -/
def boxAdvTry : String :=
  "module {\n  cir.func @tbox(%arg0: !s32i {llvm.noundef}) -> !s32i attributes {\"nothrow\"} {\n"
  ++ "    %r = cir.try {\n      cir.return %arg0 : !s32i\n    }\n    cir.return %r : !s32i\n  }\n}"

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
    , ("tests/cir/box_through.cir", "_Z11box_throughi", ⟨"_Z11box_throughi", .unknown⟩)
    , ("tests/cir/sum_array.cir", "sum_array", ⟨"sum_array", .unknown⟩)
    , ("tests/cir/sum_array.cir", "sum_array", ⟨"sum_array", .noalias⟩)
    , ("tests/robust/robust_sum_extratemp.cir", "robust_sum_extratemp", ⟨"robust_sum_extratemp", .unknown⟩)
    , ("tests/robust/robust_sum_extratemp.cir", "robust_sum_extratemp", ⟨"robust_sum_extratemp", .noalias⟩)
    , ("tests/cir/sum_norestrict.cir", "sum_norestrict", ⟨"sum_norestrict", .unknown⟩)
    , ("tests/cir/sum_norestrict.cir", "sum_norestrict", ⟨"sum_norestrict", .noalias⟩)
    , ("tests/cir/sum_two.cir", "sum_two", ⟨"sum_two", .unknown⟩)
    , ("tests/cir/sum_two.cir", "sum_two", ⟨"sum_two", .noalias⟩)
    , ("tests/cir/sum_caller.cir", "sum_caller", ⟨"sum_caller", .unknown⟩)
    , ("tests/cir/sum_caller.cir", "sum_caller", ⟨"sum_caller", .noalias⟩)
    , ("tests/cir/nested_sum.cir", "nested_sum", ⟨"nested_sum", .unknown⟩)
    , ("tests/cir/nested_sum.cir", "nested_sum", ⟨"nested_sum", .noalias⟩)
    , ("tests/cir/skip_sum.cir", "skip_sum", ⟨"skip_sum", .unknown⟩)
    , ("tests/cir/skip_sum.cir", "skip_sum", ⟨"skip_sum", .noalias⟩)
    , ("tests/cir/find_eq.cir", "find_eq", ⟨"find_eq", .unknown⟩)
    , ("tests/cir/find_eq.cir", "find_eq", ⟨"find_eq", .noalias⟩)
    , ("tests/cir/array_sum.cir", "_Z9array_sumRKSt5arrayIiLm4EE", ⟨"_Z9array_sumRKSt5arrayIiLm4EE", .unknown⟩)
    , ("tests/cir/array_sum.cir", "_Z9array_sumRKSt5arrayIiLm4EE", ⟨"_Z9array_sumRKSt5arrayIiLm4EE", .noalias⟩)
    , ("tests/cir/array_sum.cir", "_ZNKSt5arrayIiLm4EEixEm", ⟨"_ZNKSt5arrayIiLm4EEixEm", .unknown⟩)
    , ("tests/cir/array_sum.cir", "_ZNKSt5arrayIiLm4EEixEm", ⟨"_ZNKSt5arrayIiLm4EEixEm", .noalias⟩)
    , ("tests/cir/array_sum.cir", "_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim", ⟨"_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim", .unknown⟩)
    , ("tests/cir/array_sum.cir", "_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim", ⟨"_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim", .noalias⟩)
    , ("tests/cir/conc_incr_racy.cir", "conc_incr_racy", ⟨"conc_incr_racy", .unknown⟩)
    , ("tests/cir/conc_incr_racy.cir", "conc_incr_racy", ⟨"conc_incr_racy", .noalias⟩)
    , ("tests/cir/xor_n.cir", "xor_n", ⟨"xor_n", .unknown⟩)
    , ("tests/cir/xor_n.cir", "xor_n", ⟨"xor_n", .noalias⟩)
    , ("tests/cir/xor_n.cir", "xor_n", ⟨"xor_n", .mayAlias⟩)
    , ("tests/cir/array_sort_sum.cir", "_Z14insertion_sortRSt5arrayIjLm4EE", ⟨"_Z14insertion_sortRSt5arrayIjLm4EE", .unknown⟩)
    , ("tests/cir/array_sort_sum.cir", "_Z14insertion_sortRSt5arrayIjLm4EE", ⟨"_Z14insertion_sortRSt5arrayIjLm4EE", .noalias⟩)
    , ("tests/cir/array_sort_sum.cir", "_ZNSt5arrayIjLm4EEixEm", ⟨"_ZNSt5arrayIjLm4EEixEm", .unknown⟩)
    , ("tests/cir/array_sort_sum.cir", "_ZNSt5arrayIjLm4EEixEm", ⟨"_ZNSt5arrayIjLm4EEixEm", .noalias⟩)
    , ("tests/cir/array_sort_sum.cir", "_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm", ⟨"_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm", .unknown⟩)
    , ("tests/cir/array_sort_sum.cir", "_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm", ⟨"_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm", .noalias⟩)
    , ("tests/cir/array_sort_sum.cir", "_Z14array_sort_sumv", ⟨"_Z14array_sort_sumv", .unknown⟩)
    , ("tests/cir/array_sort_sum.cir", "_Z14array_sort_sumv", ⟨"_Z14array_sort_sumv", .noalias⟩)
    , ("tests/cir/array_sort_sum8.cir", "_Z15insertion_sort8RSt5arrayIjLm8EE", ⟨"_Z15insertion_sort8RSt5arrayIjLm8EE", .unknown⟩)
    , ("tests/cir/array_sort_sum8.cir", "_Z15insertion_sort8RSt5arrayIjLm8EE", ⟨"_Z15insertion_sort8RSt5arrayIjLm8EE", .noalias⟩)
    , ("tests/cir/array_sort_sum8.cir", "_ZNSt5arrayIjLm8EEixEm", ⟨"_ZNSt5arrayIjLm8EEixEm", .unknown⟩)
    , ("tests/cir/array_sort_sum8.cir", "_ZNSt5arrayIjLm8EEixEm", ⟨"_ZNSt5arrayIjLm8EEixEm", .noalias⟩)
    , ("tests/cir/array_sort_sum8.cir", "_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm", ⟨"_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm", .unknown⟩)
    , ("tests/cir/array_sort_sum8.cir", "_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm", ⟨"_ZNSt14__array_traitsIjLm8EE6_S_refERA8_Kjm", .noalias⟩)
    , ("tests/cir/array_sort_sum8.cir", "_Z15array_sort_sum8v", ⟨"_Z15array_sort_sum8v", .unknown⟩)
    , ("tests/cir/array_sort_sum8.cir", "_Z15array_sort_sum8v", ⟨"_Z15array_sort_sum8v", .noalias⟩)
    , ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .unknown⟩)
    , ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .noalias⟩)
    , ("tests/cir/alias_cond.cir", "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .mayAlias⟩)
    , ("tests/cir/alias_cond2.cir", "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .unknown⟩)
    , ("tests/cir/alias_cond2.cir", "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .noalias⟩)
    , ("tests/cir/alias_cond2.cir", "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .mayAlias⟩)
    , ("tests/cir/alias_both.cir", "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .unknown⟩)
    , ("tests/cir/alias_both.cir", "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .noalias⟩)
    , ("tests/cir/alias_both.cir", "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .mayAlias⟩)
    , ("tests/cir/chacha_block.cir", "chacha20_block", ⟨"chacha20_block", .unknown⟩)
    , ("tests/cir/chacha_block.cir", "chacha20_block", ⟨"chacha20_block", .noalias⟩)
    , ("tests/cir/chacha_block.cir", "chacha20_block", ⟨"chacha20_block", .mayAlias⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv", ⟨"_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv", .unknown⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv", ⟨"_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv", .noalias⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv", ⟨"_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv", .unknown⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv", ⟨"_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv", .noalias⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EEixEm", ⟨"_ZNKSt4spanIKiLm18446744073709551615EEixEm", .unknown⟩)
    , ("tests/cir/span_sum.cir", "_ZNKSt4spanIKiLm18446744073709551615EEixEm", ⟨"_ZNKSt4spanIKiLm18446744073709551615EEixEm", .noalias⟩)
    , ("tests/cir/span_sum.cir", "_Z8span_sumSt4spanIKiLm18446744073709551615EE", ⟨"_Z8span_sumSt4spanIKiLm18446744073709551615EE", .unknown⟩)
    , ("tests/cir/span_sum.cir", "_Z8span_sumSt4spanIKiLm18446744073709551615EE", ⟨"_Z8span_sumSt4spanIKiLm18446744073709551615EE", .noalias⟩)
    , ("tests/cir/sha256_compress.cir", "sha256_compress", ⟨"sha256_compress", .unknown⟩)
    , ("tests/cir/sha256_compress.cir", "sha256_compress", ⟨"sha256_compress", .noalias⟩)
    , ("tests/cir/sha256_compress.cir", "sha256_compress", ⟨"sha256_compress", .mayAlias⟩)
    , ("tests/cir/chacha20_encrypt.cir", "chacha20_encrypt", ⟨"chacha20_encrypt", .unknown⟩)
    , ("tests/cir/chacha20_encrypt.cir", "chacha20_encrypt", ⟨"chacha20_encrypt", .noalias⟩)
    , ("tests/cir/chacha20_encrypt.cir", "chacha20_encrypt", ⟨"chacha20_encrypt", .mayAlias⟩)
    , ("tests/cir/acc_two.cir", "_Z7acc_twoii", ⟨"_Z7acc_twoii", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_Z8move_accii", ⟨"_Z8move_accii", .unknown⟩)
    , ("tests/cir/move_acc.cir", "_ZN3AccC2EOS_", ⟨"_ZN3AccC2EOS_", .unknown⟩)
    , ("tests/cir/scope_early.cir", "_Z11scope_earlyii", ⟨"_Z11scope_earlyii", .unknown⟩)
    , ("tests/cir/tadd.cir", "_Z4taddIiET_S0_S0_", ⟨"_Z4taddIiET_S0_S0_", .unknown⟩)
    , ("tests/cir/tadd.cir", "_Z4taddIlET_S0_S0_", ⟨"_Z4taddIlET_S0_S0_", .unknown⟩)
    , ("tests/robust/robust_two_ba.cir", "ord_add_a", ⟨"ord_add_a", .unknown⟩)
    , ("tests/robust/robust_two_ba.cir", "ord_add_b", ⟨"ord_add_b", .unknown⟩)
    , ("tests/cir/view_sum.cir", "_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE", ⟨"_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE", .unknown⟩)
    , ("tests/cir/view_sum.cir", "_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE", ⟨"_Z8view_sumSt17basic_string_viewIcSt11char_traitsIcEE", .noalias⟩)
    , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv", .unknown⟩)
    , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE5beginEv", .noalias⟩)
    , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv", .unknown⟩)
    , ("tests/cir/view_sum.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE3endEv", .noalias⟩)
    , ("tests/cir/ini_lookup.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", ⟨"_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", .unknown⟩)
    , ("tests/cir/ini_lookup.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", ⟨"_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", .noalias⟩)
    , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv", .unknown⟩)
    , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv", .noalias⟩)
    , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm", .unknown⟩)
    , ("tests/cir/ini_lookup.cir", "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm", ⟨"_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm", .noalias⟩)
    , ("tests/cir/ini_multi.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", ⟨"_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", .unknown⟩)
    , ("tests/cir/ini_multi.cir", "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", ⟨"_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_Z9opt_derefRKSt8optionalIiE", ⟨"_Z9opt_derefRKSt8optionalIiE", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_Z9opt_derefRKSt8optionalIiE", ⟨"_Z9opt_derefRKSt8optionalIiE", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt8optionalIiE9has_valueEv", ⟨"_ZNKSt8optionalIiE9has_valueEv", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt8optionalIiE9has_valueEv", ⟨"_ZNKSt8optionalIiE9has_valueEv", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKRSt8optionalIiEdeEv", ⟨"_ZNKRSt8optionalIiEdeEv", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKRSt8optionalIiEdeEv", ⟨"_ZNKRSt8optionalIiEdeEv", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv", ⟨"_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv", ⟨"_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv", ⟨"_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv", ⟨"_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv", .noalias⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt22_Optional_payload_baseIiE6_M_getEv", ⟨"_ZNKSt22_Optional_payload_baseIiE6_M_getEv", .unknown⟩)
    , ("tests/cir/opt_deref.cir", "_ZNKSt22_Optional_payload_baseIiE6_M_getEv", ⟨"_ZNKSt22_Optional_payload_baseIiE6_M_getEv", .noalias⟩)
    , ("tests/cir/opt_value.cir", "_Z15opt_val_guardedRKSt8optionalIiE", ⟨"_Z15opt_val_guardedRKSt8optionalIiE", .unknown⟩)
    , ("tests/cir/opt_value.cir", "_Z15opt_val_guardedRKSt8optionalIiE", ⟨"_Z15opt_val_guardedRKSt8optionalIiE", .noalias⟩)
    , ("tests/cir/opt_value.cir", "_ZNKRSt8optionalIiE5valueEv", ⟨"_ZNKRSt8optionalIiE5valueEv", .unknown⟩)
    , ("tests/cir/opt_value.cir", "_ZNKRSt8optionalIiE5valueEv", ⟨"_ZNKRSt8optionalIiE5valueEv", .noalias⟩)
    , ("tests/cir/opt_value.cir", "_ZSt27__throw_bad_optional_accessv", ⟨"_ZSt27__throw_bad_optional_accessv", .unknown⟩)
    , ("tests/cir/opt_value.cir", "_ZSt27__throw_bad_optional_accessv", ⟨"_ZSt27__throw_bad_optional_accessv", .noalias⟩)
    , ("tests/cir/vec_binary_search.cir", "_Z17vec_binary_searchRKSt6vectorIiSaIiEEi", ⟨"_Z17vec_binary_searchRKSt6vectorIiSaIiEEi", .unknown⟩)
    , ("tests/cir/vec_binary_search.cir", "_Z17vec_binary_searchRKSt6vectorIiSaIiEEi", ⟨"_Z17vec_binary_searchRKSt6vectorIiSaIiEEi", .noalias⟩)
    , ("tests/cir/vec_find.cir", "_Z8vec_findRKSt6vectorIiSaIiEEi", ⟨"_Z8vec_findRKSt6vectorIiSaIiEEi", .unknown⟩)
    , ("tests/cir/vec_find.cir", "_Z8vec_findRKSt6vectorIiSaIiEEi", ⟨"_Z8vec_findRKSt6vectorIiSaIiEEi", .noalias⟩)
    , ("tests/cir/vec_search.cir", "_Z10vec_searchRKSt6vectorIiSaIiEES3_", ⟨"_Z10vec_searchRKSt6vectorIiSaIiEES3_", .unknown⟩)
    , ("tests/cir/vec_search.cir", "_Z10vec_searchRKSt6vectorIiSaIiEES3_", ⟨"_Z10vec_searchRKSt6vectorIiSaIiEES3_", .noalias⟩)
    , ("tests/cir/vec_mismatch.cir", "_Z12vec_mismatchRKSt6vectorIiSaIiEES3_", ⟨"_Z12vec_mismatchRKSt6vectorIiSaIiEES3_", .unknown⟩)
    , ("tests/cir/vec_mismatch.cir", "_Z12vec_mismatchRKSt6vectorIiSaIiEES3_", ⟨"_Z12vec_mismatchRKSt6vectorIiSaIiEES3_", .noalias⟩)
    , ("tests/cir/vec_two_sum.cir", "_Z11vec_two_sumRKSt6vectorIiSaIiEEi", ⟨"_Z11vec_two_sumRKSt6vectorIiSaIiEEi", .unknown⟩)
    , ("tests/cir/vec_two_sum.cir", "_Z11vec_two_sumRKSt6vectorIiSaIiEEi", ⟨"_Z11vec_two_sumRKSt6vectorIiSaIiEEi", .noalias⟩)
    , ("tests/cir/max_subarray.cir", "_Z12max_subarrayRKSt6vectorIiSaIiEE", ⟨"_Z12max_subarrayRKSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/max_subarray.cir", "_Z12max_subarrayRKSt6vectorIiSaIiEE", ⟨"_Z12max_subarrayRKSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/mat_at.cir", "_Z6mat_atRKSt6vectorIiSaIiEEmmm", ⟨"_Z6mat_atRKSt6vectorIiSaIiEEmmm", .unknown⟩)
    , ("tests/cir/mat_at.cir", "_Z6mat_atRKSt6vectorIiSaIiEEmmm", ⟨"_Z6mat_atRKSt6vectorIiSaIiEEmmm", .noalias⟩)
    , ("tests/cir/mark_count.cir", "_Z10mark_countRKSt6vectorIiSaIiEERS1_m", ⟨"_Z10mark_countRKSt6vectorIiSaIiEERS1_m", .unknown⟩)
    , ("tests/cir/mark_count.cir", "_Z10mark_countRKSt6vectorIiSaIiEERS1_m", ⟨"_Z10mark_countRKSt6vectorIiSaIiEERS1_m", .noalias⟩)
    , ("tests/cir/stack_push.cir", "_Z10stack_pushRSt6vectorIiSaIiEEmi", ⟨"_Z10stack_pushRSt6vectorIiSaIiEEmi", .unknown⟩)
    , ("tests/cir/stack_push.cir", "_Z10stack_pushRSt6vectorIiSaIiEEmi", ⟨"_Z10stack_pushRSt6vectorIiSaIiEEmi", .noalias⟩)
    , ("tests/cir/vec_selection_sort.cir", "_Z9min_indexRKSt6vectorIiSaIiEEm", ⟨"_Z9min_indexRKSt6vectorIiSaIiEEm", .unknown⟩)
    , ("tests/cir/vec_selection_sort.cir", "_Z9min_indexRKSt6vectorIiSaIiEEm", ⟨"_Z9min_indexRKSt6vectorIiSaIiEEm", .noalias⟩)
    , ("tests/cir/vec_selection_sort.cir", "_Z18vec_selection_sortRSt6vectorIiSaIiEE", ⟨"_Z18vec_selection_sortRSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_selection_sort.cir", "_Z18vec_selection_sortRSt6vectorIiSaIiEE", ⟨"_Z18vec_selection_sortRSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_reverse.cir", "_Z11vec_reverseRSt6vectorIiSaIiEE", ⟨"_Z11vec_reverseRSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_reverse.cir", "_Z11vec_reverseRSt6vectorIiSaIiEE", ⟨"_Z11vec_reverseRSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_seg_reverse.cir", "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm", ⟨"_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm", .unknown⟩)
    , ("tests/cir/vec_seg_reverse.cir", "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm", ⟨"_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm", .noalias⟩)
    , ("tests/cir/vec_rotate.cir", "_Z10vec_rotateRSt6vectorIiSaIiEEm", ⟨"_Z10vec_rotateRSt6vectorIiSaIiEEm", .unknown⟩)
    , ("tests/cir/vec_rotate.cir", "_Z10vec_rotateRSt6vectorIiSaIiEEm", ⟨"_Z10vec_rotateRSt6vectorIiSaIiEEm", .noalias⟩)
    , ("tests/cir/vec_remove.cir", "_Z10vec_removeRSt6vectorIiSaIiEEi", ⟨"_Z10vec_removeRSt6vectorIiSaIiEEi", .unknown⟩)
    , ("tests/cir/vec_remove.cir", "_Z10vec_removeRSt6vectorIiSaIiEEi", ⟨"_Z10vec_removeRSt6vectorIiSaIiEEi", .noalias⟩)
    , ("tests/cir/vec_partial_sum.cir", "_Z15vec_partial_sumRSt6vectorIiSaIiEE", ⟨"_Z15vec_partial_sumRSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_partial_sum.cir", "_Z15vec_partial_sumRSt6vectorIiSaIiEE", ⟨"_Z15vec_partial_sumRSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_transform_add.cir", "_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i", ⟨"_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i", .unknown⟩)
    , ("tests/cir/vec_transform_add.cir", "_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i", ⟨"_Z17vec_transform_addRKSt6vectorIiSaIiEERS1_i", .noalias⟩)
    , ("tests/cir/vec_partition.cir", "_Z13vec_partitionRSt6vectorIiSaIiEEi", ⟨"_Z13vec_partitionRSt6vectorIiSaIiEEi", .unknown⟩)
    , ("tests/cir/vec_partition.cir", "_Z13vec_partitionRSt6vectorIiSaIiEEi", ⟨"_Z13vec_partitionRSt6vectorIiSaIiEEi", .noalias⟩)
    , ("tests/cir/vec_copy_if.cir", "_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i", ⟨"_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i", .unknown⟩)
    , ("tests/cir/vec_copy_if.cir", "_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i", ⟨"_Z11vec_copy_ifRKSt6vectorIiSaIiEERS1_i", .noalias⟩)
    , ("tests/cir/vec_reverse_copy.cir", "_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_", ⟨"_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_", .unknown⟩)
    , ("tests/cir/vec_reverse_copy.cir", "_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_", ⟨"_Z16vec_reverse_copyRKSt6vectorIiSaIiEERS1_", .noalias⟩)
    , ("tests/cir/vec_union.cir", "_Z9vec_unionRSt6vectorIiSaIiEES2_S2_", ⟨"_Z9vec_unionRSt6vectorIiSaIiEES2_S2_", .unknown⟩)
    , ("tests/cir/vec_union.cir", "_Z9vec_unionRSt6vectorIiSaIiEES2_S2_", ⟨"_Z9vec_unionRSt6vectorIiSaIiEES2_S2_", .noalias⟩)
    , ("tests/cir/vec_difference.cir", "_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_", ⟨"_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_", .unknown⟩)
    , ("tests/cir/vec_difference.cir", "_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_", ⟨"_Z14vec_differenceRSt6vectorIiSaIiEES2_S2_", .noalias⟩)
    , ("tests/cir/vec_intersect.cir", "_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_", ⟨"_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_", .unknown⟩)
    , ("tests/cir/vec_intersect.cir", "_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_", ⟨"_Z13vec_intersectRSt6vectorIiSaIiEES2_S2_", .noalias⟩)
    , ("tests/cir/vec_merge_into.cir", "_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1_", ⟨"_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1_", .unknown⟩)
    , ("tests/cir/vec_merge_into.cir", "_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1_", ⟨"_Z14vec_merge_intoRKSt6vectorIiSaIiEES3_RS1_", .noalias⟩)
    , ("tests/cir/vec_merge_sort.cir", "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm", ⟨"_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm", .unknown⟩)
    , ("tests/cir/vec_merge_sort.cir", "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm", ⟨"_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm", .noalias⟩)
    , ("tests/cir/vec_merge_sort.cir", "_Z14vec_merge_sortRSt6vectorIiSaIiEES2_", ⟨"_Z14vec_merge_sortRSt6vectorIiSaIiEES2_", .unknown⟩)
    , ("tests/cir/vec_merge_sort.cir", "_Z14vec_merge_sortRSt6vectorIiSaIiEES2_", ⟨"_Z14vec_merge_sortRSt6vectorIiSaIiEES2_", .noalias⟩)
    , ("tests/cir/vec_partition_copy.cir", "_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i", ⟨"_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i", .unknown⟩)
    , ("tests/cir/vec_partition_copy.cir", "_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i", ⟨"_Z18vec_partition_copyRKSt6vectorIiSaIiEERS1_S4_i", .noalias⟩)
    , ("tests/cir/vec_unique.cir", "_Z10vec_uniqueRSt6vectorIiSaIiEE", ⟨"_Z10vec_uniqueRSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_unique.cir", "_Z10vec_uniqueRSt6vectorIiSaIiEE", ⟨"_Z10vec_uniqueRSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_unique_copy.cir", "_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_", ⟨"_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_", .unknown⟩)
    , ("tests/cir/vec_unique_copy.cir", "_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_", ⟨"_Z15vec_unique_copyRKSt6vectorIiSaIiEERS1_", .noalias⟩)
    , ("tests/cir/bfs_order.cir", "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm", ⟨"_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm", .unknown⟩)
    , ("tests/cir/bfs_order.cir", "_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm", ⟨"_Z9bfs_orderRKSt6vectorIiSaIiEERS1_S4_S4_mm", .noalias⟩)
    , ("tests/cir/dfs_reachable.cir", "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm", ⟨"_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm", .unknown⟩)
    , ("tests/cir/dfs_reachable.cir", "_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm", ⟨"_Z13dfs_reachableRKSt6vectorIiSaIiEERS1_S4_mm", .noalias⟩)
    , ("tests/cir/dijkstra.cir", "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm", ⟨"_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm", .unknown⟩)
    , ("tests/cir/dijkstra.cir", "_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm", ⟨"_Z8dijkstraRKSt6vectorIiSaIiEERS1_S4_S4_S4_mmm", .noalias⟩)
    , ("tests/cir/heap_sort.cir", "_Z9heap_sortRSt6vectorIiSaIiEEm", ⟨"_Z9heap_sortRSt6vectorIiSaIiEEm", .unknown⟩)
    , ("tests/cir/heap_sort.cir", "_Z9heap_sortRSt6vectorIiSaIiEEm", ⟨"_Z9heap_sortRSt6vectorIiSaIiEEm", .noalias⟩)
    , ("tests/cir/vec_quicksort.cir", "_Z13vec_quicksortRSt6vectorIiSaIiEEmm", ⟨"_Z13vec_quicksortRSt6vectorIiSaIiEEmm", .unknown⟩)
    , ("tests/cir/vec_quicksort.cir", "_Z13vec_quicksortRSt6vectorIiSaIiEEmm", ⟨"_Z13vec_quicksortRSt6vectorIiSaIiEEmm", .noalias⟩)
    , ("tests/cir/linked_reverse.cir", "_Z12list_reverseP4Node", ⟨"_Z12list_reverseP4Node", .unknown⟩)
    , ("tests/cir/linked_reverse.cir", "_Z12list_reverseP4Node", ⟨"_Z12list_reverseP4Node", .noalias⟩)
    , ("tests/cir/list_length.cir", "_Z11list_lengthP4Node", ⟨"_Z11list_lengthP4Node", .unknown⟩)
    , ("tests/cir/list_length.cir", "_Z11list_lengthP4Node", ⟨"_Z11list_lengthP4Node", .noalias⟩)
    , ("tests/cir/list_find.cir", "_Z9list_findP4Nodei", ⟨"_Z9list_findP4Nodei", .unknown⟩)
    , ("tests/cir/list_find.cir", "_Z9list_findP4Nodei", ⟨"_Z9list_findP4Nodei", .noalias⟩)
    , ("tests/cir/list_copy.cir", "_Z9list_copyP4Node", ⟨"_Z9list_copyP4Node", .unknown⟩)
    , ("tests/cir/list_copy.cir", "_Z9list_copyP4Node", ⟨"_Z9list_copyP4Node", .noalias⟩)
    , ("tests/cir/list_clear.cir", "_Z10list_clearP4Node", ⟨"_Z10list_clearP4Node", .unknown⟩)
    , ("tests/cir/list_clear.cir", "_Z10list_clearP4Node", ⟨"_Z10list_clearP4Node", .noalias⟩)
    , ("tests/cir/list_erase.cir", "_Z10list_eraseP4Nodei", ⟨"_Z10list_eraseP4Nodei", .unknown⟩)
    , ("tests/cir/list_erase.cir", "_Z10list_eraseP4Nodei", ⟨"_Z10list_eraseP4Nodei", .noalias⟩)
    , ("tests/cir/list_filter.cir", "_Z11list_filterP4Nodei", ⟨"_Z11list_filterP4Nodei", .unknown⟩)
    , ("tests/cir/list_filter.cir", "_Z11list_filterP4Nodei", ⟨"_Z11list_filterP4Nodei", .noalias⟩)
    , ("tests/cir/list_middle.cir", "_Z11list_middleP4Node", ⟨"_Z11list_middleP4Node", .unknown⟩)
    , ("tests/cir/list_middle.cir", "_Z11list_middleP4Node", ⟨"_Z11list_middleP4Node", .noalias⟩)
    , ("tests/cir/list_unique.cir", "_Z11list_uniqueP4Node", ⟨"_Z11list_uniqueP4Node", .unknown⟩)
    , ("tests/cir/list_unique.cir", "_Z11list_uniqueP4Node", ⟨"_Z11list_uniqueP4Node", .noalias⟩)
    , ("tests/cir/list_sorted_insert.cir", "_Z18list_sorted_insertP4Nodei", ⟨"_Z18list_sorted_insertP4Nodei", .unknown⟩)
    , ("tests/cir/list_sorted_insert.cir", "_Z18list_sorted_insertP4Nodei", ⟨"_Z18list_sorted_insertP4Nodei", .noalias⟩)
    , ("tests/cir/list_rotate_left.cir", "_Z16list_rotate_leftP4Nodem", ⟨"_Z16list_rotate_leftP4Nodem", .unknown⟩)
    , ("tests/cir/list_rotate_left.cir", "_Z16list_rotate_leftP4Nodem", ⟨"_Z16list_rotate_leftP4Nodem", .noalias⟩)
    , ("tests/cir/push_front.cir", "_Z10push_frontP4Nodei", ⟨"_Z10push_frontP4Nodei", .unknown⟩)
    , ("tests/cir/push_front.cir", "_Z10push_frontP4Nodei", ⟨"_Z10push_frontP4Nodei", .noalias⟩)
    , ("tests/cir/bst_search.cir", "bst_search", ⟨"bst_search", .unknown⟩)
    , ("tests/cir/bst_search.cir", "bst_search", ⟨"bst_search", .noalias⟩)
    , ("tests/cir/bst_insert.cir", "bst_insert", ⟨"bst_insert", .unknown⟩)
    , ("tests/cir/bst_insert.cir", "bst_insert", ⟨"bst_insert", .noalias⟩)
    , ("tests/cir/bst_inorder.cir", "bst_inorder", ⟨"bst_inorder", .unknown⟩)
    , ("tests/cir/bst_inorder.cir", "bst_inorder", ⟨"bst_inorder", .noalias⟩)
    , ("tests/cir/vec_at_one.cir", "_Z10vec_at_oneRKSt6vectorIiSaIiEE", ⟨"_Z10vec_at_oneRKSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_at_one.cir", "_Z10vec_at_oneRKSt6vectorIiSaIiEE", ⟨"_Z10vec_at_oneRKSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv", ⟨"_ZNKSt6vectorIiSaIiEE4sizeEv", .unknown⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE4sizeEv", ⟨"_ZNKSt6vectorIiSaIiEE4sizeEv", .noalias⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEEixEm", ⟨"_ZNKSt6vectorIiSaIiEEixEm", .unknown⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEEixEm", ⟨"_ZNKSt6vectorIiSaIiEEixEm", .noalias⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", ⟨"_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", .unknown⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", ⟨"_ZNKSt6vectorIiSaIiEE14_M_range_checkEm", .noalias⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE2atEm", ⟨"_ZNKSt6vectorIiSaIiEE2atEm", .unknown⟩)
    , ("tests/cir/vec_at_one.cir", "_ZNKSt6vectorIiSaIiEE2atEm", ⟨"_ZNKSt6vectorIiSaIiEE2atEm", .noalias⟩)
    , ("tests/cir/vec_at_sum.cir", "_Z10vec_at_sumRKSt6vectorIiSaIiEE", ⟨"_Z10vec_at_sumRKSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_at_sum.cir", "_Z10vec_at_sumRKSt6vectorIiSaIiEE", ⟨"_Z10vec_at_sumRKSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_read_sum.cir", "_Z12vec_read_sumRKSt6vectorIiSaIiEE", ⟨"_Z12vec_read_sumRKSt6vectorIiSaIiEE", .unknown⟩)
    , ("tests/cir/vec_read_sum.cir", "_Z12vec_read_sumRKSt6vectorIiSaIiEE", ⟨"_Z12vec_read_sumRKSt6vectorIiSaIiEE", .noalias⟩)
    , ("tests/cir/vec_at_set.cir", "_Z10vec_at_setRSt6vectorIiSaIiEEmi", ⟨"_Z10vec_at_setRSt6vectorIiSaIiEEmi", .unknown⟩)
    , ("tests/cir/vec_at_set.cir", "_Z10vec_at_setRSt6vectorIiSaIiEEmi", ⟨"_Z10vec_at_setRSt6vectorIiSaIiEEmi", .noalias⟩)
    , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEEixEm", ⟨"_ZNSt6vectorIiSaIiEEixEm", .unknown⟩)
    , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEEixEm", ⟨"_ZNSt6vectorIiSaIiEEixEm", .noalias⟩)
    , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEE2atEm", ⟨"_ZNSt6vectorIiSaIiEE2atEm", .unknown⟩)
    , ("tests/cir/vec_at_set.cir", "_ZNSt6vectorIiSaIiEE2atEm", ⟨"_ZNSt6vectorIiSaIiEE2atEm", .noalias⟩)
    ]
  for (file, func, fact) in cases do
    checks := checks + (← checkLower file func fact)
  let textCases : List (String × String × String × OracleFact) :=
    [ ("inline:box-leak", boxLeakText, "_Z11box_throughi", ⟨"_Z11box_throughi", .unknown⟩)
    , ("inline:box-nnew", boxAdvNoNew, "nnew", ⟨"nnew", .unknown⟩)
    , ("inline:box-ngrd", boxAdvNoGuard, "ngrd", ⟨"ngrd", .unknown⟩)
    , ("inline:box-ddel", boxAdvDoubleDelete, "ddel", ⟨"ddel", .unknown⟩)
    , ("inline:box-wsz", boxAdvWrongSize, "wsz", ⟨"wsz", .unknown⟩)
    , ("inline:box-tbox", boxAdvTry, "tbox", ⟨"tbox", .unknown⟩)
    ]
  for (label, text, func, fact) in textCases do
    checks := checks + (← checkLowerText label text func fact)
  -- Alias adversarial spellings (same string surgery as the
  -- GoldenAlias* suites, which stay the oracle for the surgery
  -- text; dual-run proves byte-identical rejection here).
  let condBase ← IO.FS.readFile "tests/cir/alias_cond.cir"
  let cond2Base ← IO.FS.readFile "tests/cir/alias_cond2.cir"
  let bothBase ← IO.FS.readFile "tests/cir/alias_both.cir"
  let aliasCases : List (String × String × String × OracleFact) :=
    [ ("inline:alias-cond-nontriple",
        condBase.replace "%arg0: !cir.ptr<!s32i> {llvm.align = 4 : i64, llvm.dereferenceable = 4 : i64, llvm.nonnull, llvm.noundef}"
          "%arg0: !cir.ptr<!s32i> {llvm.align = 4 : i64, llvm.noundef}",
        "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .unknown⟩)
    , ("inline:alias-cond-nowrap",
        condBase.replace "cir.add nsw" "cir.add",
        "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .unknown⟩)
    , ("inline:alias-cond-wrongconst",
        condBase.replace "cir.const #cir.int<2> : !s32i" "cir.const #cir.int<3> : !s32i",
        "_Z10alias_condRiS_b", ⟨"_Z10alias_condRiS_b", .unknown⟩)
    , ("inline:alias-cond2-swapped",
        ((cond2Base.replace
          "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)"
          "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc14)").replace
        "cir.load align(1) %3 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)"
        "cir.load align(1) %2 : !cir.ptr<!cir.bool>, !cir.bool loc(#loc21)"),
        "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .unknown⟩)
    , ("inline:alias-cond2-wrongconst",
        cond2Base.replace "cir.const #cir.int<2> : !s32i" "cir.const #cir.int<3> : !s32i",
        "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .unknown⟩)
    , ("inline:alias-cond2-nowrap",
        cond2Base.replace "cir.add nsw" "cir.add",
        "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .unknown⟩)
    , ("inline:alias-cond2-samecell",
        cond2Base.replace
          "%6 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)"
          "%6 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i> loc(#loc24)",
        "_Z11alias_cond2RiS_bb", ⟨"_Z11alias_cond2RiS_bb", .unknown⟩)
    , ("inline:alias-both-wrongconst",
        bothBase.replace "cir.const #cir.int<2> : !s32i" "cir.const #cir.int<3> : !s32i",
        "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .unknown⟩)
    , ("inline:alias-both-nowrap",
        bothBase.replace "cir.add nsw" "cir.add",
        "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .unknown⟩)
    , ("inline:alias-both-samecell",
        bothBase.replace
          "%7 = cir.load %1 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>"
          "%7 = cir.load %0 : !cir.ptr<!cir.ptr<!s32i>>, !cir.ptr<!s32i>",
        "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .unknown⟩)
    , ("inline:alias-both-crossread",
        bothBase.replace
          "%9 = cir.add nsw %8, %6 : !s32i"
          "%9 = cir.add nsw %4, %6 : !s32i",
        "_Z10alias_bothRiS_", ⟨"_Z10alias_bothRiS_", .unknown⟩)
    ]
  for (label, text, func, fact) in aliasCases do
    checks := checks + (← checkLowerText label text func fact)
  checks := checks + (← sweepNoSurprise)
  IO.println s!"LOWERPARITY-OK checks={checks}"

end LowerParity

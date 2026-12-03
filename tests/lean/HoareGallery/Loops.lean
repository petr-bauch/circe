-- Hoare gallery (H1): the two-cell `pa[0] += 1; pb[0] += 1`
-- body proved end-to-end with the `Circe.Hoare` rule library.
-- Overflow-freedom is explicit hypothesis debt (`hov`/`how`);
-- the frame leg carries the untouched cell through each store.
-- Loads appear inside `mstore` value expressions via
-- `hexpr_mload` (`mload` has no value mirror, so it cannot form
-- statement triples).
--
-- Compile-gated: building this root (`lake build HoareGallery`)
-- is the check.
/- Part: cond-pair/sum/incr loop galleries + main (split from `HoareGallery`, line budget;
`HoareGallery` re-exports this part). -/
import Circe.Hoare.Def
import Circe.Hoare.Rules
import Circe.Hoare.Vec
import Circe.Emit.AliasCond
import Circe.Emit.CondPair
import Circe.Transfer.VecReverse
import Circe.Transfer.VecSegReverse
import Circe.Transfer.VecRotate
import Circe.Emit.VecSearch
import Circe.Transfer.VecSearch
import Circe.Emit.VecListRev
import Circe.Emit.VecHeapSort
import Circe.Emit.LinkedReverse
import Circe.Emit.ListLength
import Circe.Emit.ListAppend
import Circe.Emit.PushFront
import Circe.Emit.ListErase
import Circe.Emit.ListFind
import Circe.Emit.VecUnique
import Circe.Emit.VecUniqueCopy
import HoareGallery.Unique

namespace HoareGallery

/-- `cond_pair` under `c = true` over the real emitted body:
    `tif` takes the incrementing branch (both overflow debts
    live), two lets thread the environment, `return_` delivers
    the pair. Exercises the new `htriple_let`. -/
theorem hoare_condPair_true (ρ : Env) (m : Mem) (π : Layout)
    (p q a b : BitVec 32)
    (hp : envLookup ρ "p" = some (.i32 p))
    (hq : envLookup ρ "q" = some (.i32 q))
    (hc : envLookup ρ "c" = some (.b true))
    (h1 : checkedAddI32 p 1 = .ok a)
    (h2 : checkedAddI32 q 2 = .ok b) :
    HTriple (fun st => st = (ρ, m, π))
      condPairFunc.body
      (fun st o => st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π)) ∧
        o = .returned (.structVal "IPair" [("a", a), ("b", b)])) := by
  have hvc : evalExpr (.var "c") ρ = .ok (.b true) :=
    evalExpr_var_hit _ _ _ hc
  have hadd_agree :
      memEvalExpr (.add (.var "p") (.lit (.i32 1))) ρ m π =
        evalExpr (.add (.var "p") (.lit (.i32 1))) ρ :=
    memEvalExpr_add_agree _ _ _ _ _
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
  have htif_agree :
      memEvalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ m π =
      evalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ :=
    memEvalExpr_tif_true _ _ _ _ _ _
      (memEvalExpr_var _ _ _ _) hvc hadd_agree
  have htif_val :
      evalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ
        = .ok (.i32 a) := by
    rw [evalExpr_tif_true _ _ _ _ hvc,
      evalExpr_add_var_lit _ _ _ _ hp, h1]
    rfl
  have hletA : HTriple (fun st => st = (ρ, m, π))
      (.let_ "a" (.i 32) (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")))
      (fun st o => st = ((("a", .i32 a) :: ρ, m, π)) ∧
        o = .fellThrough) :=
    htriple_let "a" (.i 32) _ ρ m π (.i32 a)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) htif_agree htif_val
  have hseqA : HTriple (fun st => st = (ρ, m, π))
      (.let_ "a" (.i 32) (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")))
      (fun st o => o = .fellThrough ∧
        st = ((("a", .i32 a) :: ρ, m, π))) :=
    htriple_consequence _ _ _ _ _ (fun _ => id) hletA
      (fun st o h => ⟨h.2, h.1⟩)
  have htail : HTriple
      (fun st => st = ((("a", .i32 a) :: ρ, m, π)))
      (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
            (.return_ (.pair (.var "a") (.var "b"))))
      (fun st o => st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π)) ∧
        o = .returned (.structVal "IPair" [("a", a), ("b", b)])) := by
    have hq1 : envLookup (("a", .i32 a) :: ρ) "q" = some (.i32 q) := by
      simp [envLookup, hq]
    have hadd_agree1 :
        memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 a) :: ρ)) m π =
        evalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 a) :: ρ)) :=
      memEvalExpr_add_agree _ _ _ _ _
        (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
    have hadd_val1 :
        evalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 a) :: ρ)) = .ok (.i32 b) := by
      rw [evalExpr_add_var_lit _ _ _ _ hq1, h2]
      rfl
    have hletB : HTriple
        (fun st => st = ((("a", .i32 a) :: ρ, m, π)))
        (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
        (fun st o => st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π)) ∧
          o = .fellThrough) := by
      intro F ρ₀ m₀ π₀ hP
      simp only [Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact htriple_let "b" (.i 32) _ _ _ _ (.i32 b)
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hadd_agree1 hadd_val1
        F _ _ _ rfl
    have hseqB : HTriple
        (fun st => st = ((("a", .i32 a) :: ρ, m, π)))
        (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
        (fun st o => o = .fellThrough ∧
          st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π))) :=
      htriple_consequence _ _ _ _ _ (fun _ => id) hletB
        (fun st o h => ⟨h.2, h.1⟩)
    have hret : HTriple
        (fun st => st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π)))
        (.return_ (.pair (.var "a") (.var "b")))
        (fun st o => st = (((("b", .i32 b) :: ("a", .i32 a) :: ρ), m, π)) ∧
          o = .returned (.structVal "IPair" [("a", a), ("b", b)])) := by
      have hla : envLookup ((("b", .i32 b) :: ("a", .i32 a) :: ρ)) "a" =
          some (.i32 a) := by simp [envLookup]
      have hlb : envLookup ((("b", .i32 b) :: ("a", .i32 a) :: ρ)) "b" =
          some (.i32 b) := by simp [envLookup]
      have hagree :
          memEvalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 a) :: ρ)) m π =
          evalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 a) :: ρ)) :=
        memEvalExpr_pair_agree _ _ _ _ _
          (memEvalExpr_var _ _ _ _) (memEvalExpr_var _ _ _ _)
      have hval :
          evalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 a) :: ρ)) =
          .ok (.structVal "IPair" [("a", a), ("b", b)]) := by
        simp [evalExpr, hla, hlb]
      intro F ρ₀ m₀ π₀ hP
      simp only [Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact htriple_return _ _ _ _ _ hagree hval F _ _ _ rfl
    exact htriple_seq _ _ _ _ _ hseqB hret
  exact htriple_seq _ _ _ _ _ hseqA htail

/-- `cond_pair` under `c = false`: `tif` takes the passthrough
    branch, so the first add is never evaluated — no `p`
    overflow debt (masking made explicit). Only the `q` debt
    is owed. -/
theorem hoare_condPair_false (ρ : Env) (m : Mem) (π : Layout)
    (p q b : BitVec 32)
    (hp : envLookup ρ "p" = some (.i32 p))
    (hq : envLookup ρ "q" = some (.i32 q))
    (hc : envLookup ρ "c" = some (.b false))
    (h2 : checkedAddI32 q 2 = .ok b) :
    HTriple (fun st => st = (ρ, m, π))
      condPairFunc.body
      (fun st o => st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π)) ∧
        o = .returned (.structVal "IPair" [("a", p), ("b", b)])) := by
  have hvc : evalExpr (.var "c") ρ = .ok (.b false) :=
    evalExpr_var_hit _ _ _ hc
  have htif_agree :
      memEvalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ m π =
      evalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ :=
    memEvalExpr_tif_false _ _ _ _ _ _
      (memEvalExpr_var _ _ _ _) hvc
      (memEvalExpr_var _ _ _ _)
  have htif_val :
      evalExpr (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")) ρ
        = .ok (.i32 p) := by
    rw [evalExpr_tif_false _ _ _ _ hvc,
      evalExpr_var_hit _ _ _ hp]
  have hletA : HTriple (fun st => st = (ρ, m, π))
      (.let_ "a" (.i 32) (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")))
      (fun st o => st = ((("a", .i32 p) :: ρ, m, π)) ∧
        o = .fellThrough) :=
    htriple_let "a" (.i 32) _ ρ m π (.i32 p)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) htif_agree htif_val
  have hseqA : HTriple (fun st => st = (ρ, m, π))
      (.let_ "a" (.i 32) (.tif (.var "c")
        (.add (.var "p") (.lit (.i32 1))) (.var "p")))
      (fun st o => o = .fellThrough ∧
        st = ((("a", .i32 p) :: ρ, m, π))) :=
    htriple_consequence _ _ _ _ _ (fun _ => id) hletA
      (fun st o h => ⟨h.2, h.1⟩)
  have htail : HTriple
      (fun st => st = ((("a", .i32 p) :: ρ, m, π)))
      (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
            (.return_ (.pair (.var "a") (.var "b"))))
      (fun st o => st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π)) ∧
        o = .returned (.structVal "IPair" [("a", p), ("b", b)])) := by
    have hq1 : envLookup (("a", .i32 p) :: ρ) "q" = some (.i32 q) := by
      simp [envLookup, hq]
    have hadd_agree1 :
        memEvalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 p) :: ρ)) m π =
        evalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 p) :: ρ)) :=
      memEvalExpr_add_agree _ _ _ _ _
        (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)
    have hadd_val1 :
        evalExpr (.add (.var "q") (.lit (.i32 2)))
          ((("a", .i32 p) :: ρ)) = .ok (.i32 b) := by
      rw [evalExpr_add_var_lit _ _ _ _ hq1, h2]
      rfl
    have hletB : HTriple
        (fun st => st = ((("a", .i32 p) :: ρ, m, π)))
        (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
        (fun st o => st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π)) ∧
          o = .fellThrough) := by
      intro F ρ₀ m₀ π₀ hP
      simp only [Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact htriple_let "b" (.i 32) _ _ _ _ (.i32 b)
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun h => by cases h) hadd_agree1 hadd_val1
        F _ _ _ rfl
    have hseqB : HTriple
        (fun st => st = ((("a", .i32 p) :: ρ, m, π)))
        (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
        (fun st o => o = .fellThrough ∧
          st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π))) :=
      htriple_consequence _ _ _ _ _ (fun _ => id) hletB
        (fun st o h => ⟨h.2, h.1⟩)
    have hret : HTriple
        (fun st => st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π)))
        (.return_ (.pair (.var "a") (.var "b")))
        (fun st o => st = (((("b", .i32 b) :: ("a", .i32 p) :: ρ), m, π)) ∧
          o = .returned (.structVal "IPair" [("a", p), ("b", b)])) := by
      have hla : envLookup ((("b", .i32 b) :: ("a", .i32 p) :: ρ)) "a" =
          some (.i32 p) := by simp [envLookup]
      have hlb : envLookup ((("b", .i32 b) :: ("a", .i32 p) :: ρ)) "b" =
          some (.i32 b) := by simp [envLookup]
      have hagree :
          memEvalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 p) :: ρ)) m π =
          evalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 p) :: ρ)) :=
        memEvalExpr_pair_agree _ _ _ _ _
          (memEvalExpr_var _ _ _ _) (memEvalExpr_var _ _ _ _)
      have hval :
          evalExpr (.pair (.var "a") (.var "b"))
            ((("b", .i32 b) :: ("a", .i32 p) :: ρ)) =
          .ok (.structVal "IPair" [("a", p), ("b", b)]) := by
        simp [evalExpr, hla, hlb]
      intro F ρ₀ m₀ π₀ hP
      simp only [Prod.mk.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact htriple_return _ _ _ _ _ hagree hval F _ _ _ rfl
    exact htriple_seq _ _ _ _ _ hseqB hret
  exact htriple_seq _ _ _ _ _ hseqA htail

/-- Sum-loop body: `while (i < len) { acc = acc + arr[i]; i = i + 1 }`.
    The accumulator lives in a `Mem` cell: `assign`/`let_` need a
    value mirror that `mload` lacks, while `mstore` takes
    Mem-side values directly — so checked accumulation goes
    through a singleton cell framed against the array (read-only
    loop; the first array gallery). -/
def sumLoopBody : CStmt :=
  .while_ (.ult (.var "i") (.var "len"))
    (.seq (.mstore "acc" (.lit (.u64 0))
              (.add (.mload "acc" (.lit (.u64 0)))
                (.mload "arr" (.var "i"))))
          (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- In-place increment body: `while (i < len) { arr[i] = arr[i] + 1;
    i = i + 1 }`. Single array block, no side cell — the second
    array gallery, with the contents evolving under the loop. -/
def incrLoopBody : CStmt :=
  .while_ (.ult (.var "i") (.var "len"))
    (.seq (.mstore "arr" (.var "i")
              (.add (.mload "arr" (.var "i")) (.lit (.i32 1))))
          (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Heap bridge instances: the H fuel-threaded and emitted-entry
    specs pinned on the gallery's concrete `[3,1,2]` input
    (compile-gated; the executable entry checks in `main` shadow
    the behavior). -/
example : ∃ F w, heapSortFwd F ([3, 1, 2] : List (BitVec 32))
    (BitVec.ofNat 64 3) =
    .ok (.stdVecVal w) ∧
    w.Pairwise (fun a b => b.slt a = false) ∧
    List.Perm w [3, 1, 2] :=
  heapSortFwd_sorted _ _ (by decide) (by decide)

example : ∃ F ρ' w, evalStmtFuel F heapSortFunc.body
    [("v", .stdVecVal ([3, 1, 2] : List (BitVec 32))),
      ("n", .u64 (BitVec.ofNat 64 3))] =
    .ok (ρ', .returned (.stdVecVal w)) ∧
    w.Pairwise (fun a b => b.slt a = false) ∧
    List.Perm w [3, 1, 2] :=
  heapSortFunc_sorted _ _ (by decide) (by decide)

/-- 3-node gallery chain `[10,20,30]` (addrs 2,1,0; links rewired by
    the chase; head `some 2`). -/
def linkRevGalleryMem : Mem :=
  (memAllocData (memAllocData (memAllocData emptyMem
    [(30 : BitVec 32), 0]).1 [(20 : BitVec 32), 1]).1
    [(10 : BitVec 32), 2]).1

/-- The gallery chain is a segment. -/
theorem linkRevGallerySeg :
    ListSeg linkRevGalleryMem (some 2) [10, 20, 30] :=
  ListSeg.cons
    (by simp [nodeAt, cellsAt, linkRevGalleryMem, memAllocData,
      memFind, emptyMem, linkWord] :
      nodeAt linkRevGalleryMem 2 2 10 (some 1))
    (ListSeg.cons
      (by simp [nodeAt, cellsAt, linkRevGalleryMem, memAllocData,
        memFind, emptyMem, linkWord] :
        nodeAt linkRevGalleryMem 1 1 20 (some 0))
      (ListSeg.cons
        (by simp [nodeAt, cellsAt, linkRevGalleryMem, memAllocData,
          memFind, emptyMem, linkWord] :
          nodeAt linkRevGalleryMem 0 0 30 none)
        ListSeg.nil))

/-- Every allocated address is small. -/
theorem linkRevGalleryHex : ∀ x,
    (memFind linkRevGalleryMem x).isSome = true → x + 1 < 2 ^ 32 := by
  intro x hx
  have hnone : ∀ y, y ≠ 2 → y ≠ 1 → y ≠ 0 →
      memFind linkRevGalleryMem y = none := by
    intro y h2 h1 h0
    simp [linkRevGalleryMem, memAllocData, memFind, emptyMem,
      beq_iff_eq, h2, h1, h0]
  by_cases h2 : x = 2
  · subst h2
    decide
  · by_cases h1 : x = 1
    · subst h1
      decide
    · by_cases h0 : x = 0
      · subst h0
        decide
      · rw [hnone x h2 h1 h0] at hx
        simp at hx

/-- Reversal bridge instance: the chase forward on the gallery chain
    returns the reversed segment. -/
example : ∃ m' prev',
    linkRevFwd 10 linkRevGalleryMem (some 2) = .ok (m', prev') ∧
    ListSeg m' prev' [30, 20, 10] := by
  obtain ⟨m', prev', hfwd⟩ :
      ∃ m' prev', linkRevFwd 10 linkRevGalleryMem (some 2) =
        .ok (m', prev') := by
    have hok : (match linkRevFwd 10 linkRevGalleryMem (some 2) with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : linkRevFwd 10 linkRevGalleryMem (some 2) with
    | ok p =>
      obtain ⟨m', prev'⟩ := p
      rw [← h]
      exact ⟨m', prev', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  exact ⟨m', prev', hfwd,
    linkRevFwd_correct 10 linkRevGalleryMem linkRevGalleryHex
      (some 2) [10, 20, 30] m' prev' linkRevGallerySeg hfwd⟩

/-- Entry triple instance: the seeded chase returns the reversal. -/
example : ∃ ρ' m' prev',
    memEvalStmtFuel 10 linkRevFunc.body
      [("head", .ptrVal (some 2))] linkRevGalleryMem [] =
      .ok ((ρ', m', []), .returned (.ptrVal prev')) ∧
    ListSeg m' prev' [30, 20, 10] := by
  obtain ⟨m', prev', hfwd⟩ :
      ∃ m' prev', linkRevFwd 10 linkRevGalleryMem (some 2) =
        .ok (m', prev') := by
    have hok : (match linkRevFwd 10 linkRevGalleryMem (some 2) with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : linkRevFwd 10 linkRevGalleryMem (some 2) with
    | ok p =>
      obtain ⟨m', prev'⟩ := p
      rw [← h]
      exact ⟨m', prev', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  obtain ⟨ρ', heval, hlist⟩ := linkRevFunc_correct 10
    linkRevGalleryMem [] linkRevGalleryHex (some 2) [10, 20, 30]
    m' prev' linkRevGallerySeg hfwd
  exact ⟨ρ', m', prev', heval, hlist⟩

/-- Count bridge instance: the count forward on the gallery chain
    returns 3, memory untouched. -/
example : ∃ m' n',
    listLengthFwd 10 linkRevGalleryMem (some 2) = .ok (m', n') ∧
    m' = linkRevGalleryMem ∧ n' = 3 := by
  obtain ⟨m', n', hfwd⟩ :
      ∃ m' n', listLengthFwd 10 linkRevGalleryMem (some 2) =
        .ok (m', n') := by
    have hok : (match listLengthFwd 10 linkRevGalleryMem (some 2) with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : listLengthFwd 10 linkRevGalleryMem (some 2) with
    | ok p =>
      obtain ⟨m', n'⟩ := p
      rw [← h]
      exact ⟨m', n', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  have hcorr := listLengthFwd_correct 10 linkRevGalleryMem
    linkRevGalleryHex (some 2) [10, 20, 30] m' n'
    linkRevGallerySeg (by decide) hfwd
  exact ⟨m', n', hfwd, hcorr.1, by simpa using hcorr.2⟩

/-- Entry triple instance: the seeded chase returns the count. -/
example : ∃ ρ' m' v',
    memEvalStmtFuel 10 listLengthFunc.body
      [("head", .ptrVal (some 2))] linkRevGalleryMem [] =
      .ok ((ρ', m', []), .returned v') ∧
    m' = linkRevGalleryMem ∧
    v' = .u64 (BitVec.ofNat 64 3) := by
  obtain ⟨m', n', hfwd⟩ :
      ∃ m' n', listLengthFwd 10 linkRevGalleryMem (some 2) =
        .ok (m', n') := by
    have hok : (match listLengthFwd 10 linkRevGalleryMem (some 2) with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : listLengthFwd 10 linkRevGalleryMem (some 2) with
    | ok p =>
      obtain ⟨m', n'⟩ := p
      rw [← h]
      exact ⟨m', n', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  obtain ⟨ρ', heval, hm, _⟩ := listLengthFunc_correct 10
    linkRevGalleryMem [] linkRevGalleryHex (some 2) [10, 20, 30]
    m' n' linkRevGallerySeg (by decide) hfwd
  have heval3 : memEvalStmtFuel 10 listLengthFunc.body
      [("head", .ptrVal (some 2))] linkRevGalleryMem [] =
      .ok ((ρ', m', []),
        .returned (.u64 (BitVec.ofNat 64 3))) := heval
  exact ⟨ρ', m', _, heval3, hm, rfl⟩

/-- Append-tail bridge instance: chasing the gallery chain ends at
    cell 0 with memory untouched. -/
example : (match listAppendTailFwd 10 linkRevGalleryMem (some 2) with
    | .ok (m', t) => decide (m' = linkRevGalleryMem) && t == some 0
    | .error _ => false) = true := by
  native_decide

/-- Append node gallery: a single caller-owned cell. -/
def listAppendGalleryMem : Mem :=
  (memAllocData emptyMem [(5 : BitVec 32), 0]).1

theorem listAppendGalleryHex : ∀ x,
    (memFind listAppendGalleryMem x).isSome = true → x + 1 < 2 ^ 32 := by
  intro x hx
  by_cases h0 : x = 0
  · subst h0
    decide
  · simp [listAppendGalleryMem, memAllocData, memFind, emptyMem,
      beq_iff_eq, h0] at hx

theorem listAppendGalleryNode :
    nodeAt listAppendGalleryMem 0 0 5 none := by
  simp [nodeAt, cellsAt, listAppendGalleryMem, memAllocData,
    memFind, emptyMem, linkWord]

/-- Entry triple instance: appending to the empty chain returns the
    node with its link normalized. -/
example : ∃ ρ' m' hd', memEvalStmtFuel 10 listAppendFunc.body
    [("head", .ptrVal none), ("nd", .ptrVal (some 0))]
    listAppendGalleryMem [] =
    .ok ((ρ', m', []), .returned (.ptrVal hd')) ∧
    ListSeg m' hd' [5] := by
  obtain ⟨m', hd', hfwd⟩ :
      ∃ m' hd', listAppendFwd 10 listAppendGalleryMem none (some 0) =
        .ok (m', hd') := by
    have hok : (match listAppendFwd 10 listAppendGalleryMem none (some 0) with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : listAppendFwd 10 listAppendGalleryMem none (some 0) with
    | ok p =>
      obtain ⟨m', hd'⟩ := p
      rw [← h]
      exact ⟨m', hd', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  obtain ⟨ρ', heval, hlist⟩ := listAppendFunc_correct 10
    listAppendGalleryMem [] listAppendGalleryHex none 0 [] 5 0 none
    m' hd' ListSeg.nil listAppendGalleryNode (fun b hb => nomatch hb)
    (by decide) hfwd
  exact ⟨ρ', m', hd', heval, hlist⟩

/-- Push-front gallery: prepending 7 to the empty chain allocates
    cell 0 holding the payload null-linked. -/
def pushFrontGalleryMem : Mem := emptyMem

/-- Entry triple instance: pushing onto the empty chain returns the
    fresh cell with the payload consed. -/
example : ∃ ρ' m' hd', memEvalStmtFuel 10 pushFrontFunc.body
    [("head", .ptrVal none), ("val", .i32 7)]
    pushFrontGalleryMem [] =
    .ok ((ρ', m', []), .returned (.ptrVal hd')) ∧
    ListSeg m' hd' [7] := by
  obtain ⟨m', hd', hfwd⟩ :
      ∃ m' hd', pushFrontFwd pushFrontGalleryMem none 7 =
        .ok (m', hd') := by
    have hok : (match pushFrontFwd pushFrontGalleryMem none 7 with
      | .ok _ => true | .error _ => false) = true := by native_decide
    cases h : pushFrontFwd pushFrontGalleryMem none 7 with
    | ok p =>
      obtain ⟨m', hd'⟩ := p
      rw [← h]
      exact ⟨m', hd', h⟩
    | error e =>
      rw [h] at hok
      simp at hok
  have hmfresh : memFind pushFrontGalleryMem pushFrontGalleryMem.next =
      none := by
    simp [pushFrontGalleryMem, emptyMem, memFind]
  obtain ⟨ρ', heval, hlist⟩ := pushFrontFunc_correct 10
    pushFrontGalleryMem [] none 7 [] m' hd'
    ListSeg.nil hmfresh hfwd
  exact ⟨ρ', m', hd', heval, hlist⟩

/-- Closed-instance runtime checks — executable shadows of the
    gallery triples at one point each (the proofs themselves are
    compile-gated): the two-cell incr, `alias_cond` under both
    guard values over the real emitted body, the countdown
    from 3, the read-only sum loop over `[1,2,3,4]`, the
    in-place increment over `[1,2,3]`, the `vecSet` swap
    pair over `[1,2,3]` with the framed cell intact, and the
    `vec_unique` prelude seeding both cursors at 1. -/
def main : IO Unit := do
  let mut passed := 0
  -- Two-cell incr: `pa=10, pb=20` → `pa=11, pb=21`.
  let (m0, a) := memAllocData emptyMem [10]
  let (m1, b) := memAllocData m0 [20]
  let π : Layout := [("pa", a, a), ("pb", b, b)]
  match memEvalStmtFuel 20 galleryBody [] m1 π with
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: incr instance failed: {(repr e).pretty}")
  | .ok ((_, m', _), .fellThrough) =>
    match memFind m' a, memFind m' b with
    | some ba, some bb =>
      if ba.data != [11] || bb.data != [21] then
        throw (IO.userError
          s!"hoare-gallery: cells={ba.data},{bb.data}, want ([11],[21])")
      else passed := passed + 1
    | _, _ =>
      throw (IO.userError "hoare-gallery: cells missing after run")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: want fellThrough")
  -- `alias_cond` over the emitted body: `(10, 20)` → `(11, 22)`
  -- under `c`, `(10, 22)` without.
  let (n0, p) := memAllocData emptyMem [10]
  let (n1, q) := memAllocData n0 [20]
  let πac : Layout := [("p", p, p), ("q", q, q)]
  for (c, wantP, wantQ) in [(true, 11, 22), (false, 10, 22)] do
    let ρ : Env := [("c", .b c)]
    match memEvalStmtFuel 20 aliasCondFunc.body ρ n1 πac with
    | .ok ((_, m', _), .returned (.u32 0)) =>
      match memFind m' p, memFind m' q with
      | some bp, some bq =>
        if bp.data != [wantP] || bq.data != [wantQ] then
          throw (IO.userError
            s!"hoare-gallery: alias_cond c={c}: cells={bp.data},{bq.data}")
        else passed := passed + 1
      | _, _ =>
        throw (IO.userError
          s!"hoare-gallery: alias_cond c={c}: cells missing")
    | .ok _ =>
      throw (IO.userError
        s!"hoare-gallery: alias_cond c={c}: want returned u32 0")
    | .error e =>
      throw (IO.userError
        s!"hoare-gallery: alias_cond c={c} failed: {(repr e).pretty}")
  -- `cond_pair` over the emitted body is pure-env: `(10, 20)`
  -- answers `(11, 22)` under `c`, `(10, 22)` without (masking).
  for (c, wantA, wantB) in [(true, 11, 22), (false, 10, 22)] do
    let ρcp : Env := [("p", .i32 10), ("q", .i32 20), ("c", .b c)]
    match memEvalStmtFuel 20 condPairFunc.body ρcp emptyMem [] with
    | .ok (_, .returned (.structVal "IPair" [("a", a), ("b", b)])) =>
      if a != wantA || b != wantB then
        throw (IO.userError
          s!"hoare-gallery: cond_pair c={c}: got ({a}, {b})")
      else passed := passed + 1
    | .ok _ =>
      throw (IO.userError
        s!"hoare-gallery: cond_pair c={c}: want returned pair")
    | .error e =>
      throw (IO.userError
        s!"hoare-gallery: cond_pair c={c} failed: {(repr e).pretty}")
  -- Countdown from 3 ends at 0.
  match memEvalStmtFuel 20 countdownBody [("n", .u32 3)] emptyMem [] with
  | .ok ((ρ', _, _), .fellThrough) =>
    match envLookup ρ' "n" with
    | some (.u32 v) =>
      if v != 0 then
        throw (IO.userError "hoare-gallery: countdown did not reach 0")
      else passed := passed + 1
    | _ =>
      throw (IO.userError "hoare-gallery: countdown lost its counter")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: countdown want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: countdown failed: {(repr e).pretty}")
  -- Read-only sum loop over `[1,2,3,4]` totals 10 in `acc`.
  let (s0, aa) := memAllocData emptyMem [(1 : BitVec 32), 2, 3, 4]
  let (s1, ac) := memAllocData s0 [0]
  let πsum : Layout := [("arr", aa, aa), ("acc", ac, ac)]
  let ρsum : Env := [("i", .u64 0), ("len", .u64 4)]
  match memEvalStmtFuel 40 sumLoopBody ρsum s1 πsum with
  | .ok ((_, m', _), .fellThrough) =>
    match memFind m' ac with
    | some b =>
      if b.data != [10] then
        throw (IO.userError
          s!"hoare-gallery: sum loop total={b.data}, want [10]")
      else passed := passed + 1
    | _ =>
      throw (IO.userError "hoare-gallery: sum loop lost accumulator")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: sum loop want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: sum loop failed: {(repr e).pretty}")
  -- In-place increment over `[1,2,3]` gives `[2,3,4]`.
  let (t0, ab) := memAllocData emptyMem [(1 : BitVec 32), 2, 3]
  let πincr : Layout := [("arr", ab, ab)]
  let ρincr : Env := [("i", .u64 0), ("len", .u64 3)]
  match memEvalStmtFuel 40 incrLoopBody ρincr t0 πincr with
  | .ok ((_, m', _), .fellThrough) =>
    match memFind m' ab with
    | some b =>
      if b.data != [2, 3, 4] then
        throw (IO.userError
          s!"hoare-gallery: incr loop cells={b.data}, want [2,3,4]")
      else passed := passed + 1
    | _ =>
      throw (IO.userError "hoare-gallery: incr loop lost array")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: incr loop want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: incr loop failed: {(repr e).pretty}")
  -- Reverse swap step over `[1,2,3]`: one body iteration swaps the
  -- window ends (`i=0, j=3` gives `v=[3,2,1]`, `i=1, j=2`).
  let revL : List (BitVec 32) := [1, 2, 3]
  let revM : Mem := ⟨1, [(0, ⟨0, true,
    (BitVec.ofNat 32 3) :: revL⟩)], []⟩
  let revPi : Layout := [("v", 0, 0)]
  let revRho : Env := [("v", .stdVecVal revL),
    ("i", .u64 0), ("j", .u64 3)]
  match memEvalProgStmt vecReverseProg 5 vecReverseBody revRho revM revPi with
  | .ok ((ρ', _, _), .fellThrough) =>
    match envLookup ρ' "v", envLookup ρ' "i", envLookup ρ' "j" with
    | some (.stdVecVal got), some (.u64 gotI), some (.u64 gotJ) =>
      if got != [3, 2, 1] || gotI.toNat != 1 || gotJ.toNat != 2 then
        throw (IO.userError
          s!"hoare-gallery: reverse swap got={got.map (·.toInt)}, want [3,2,1]")
      else passed := passed + 1
    | _, _, _ =>
      throw (IO.userError "hoare-gallery: reverse swap env lost")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: reverse swap want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: reverse swap failed: {(repr e).pretty}")
  -- Whole countdown over `[1,2,3]`: the while-rule loop exits with
  -- `v=[3,2,1]` (executable instance of `hoare_reverseWhileProg`).
  let wrevL : List (BitVec 32) := [1, 2, 3]
  let wrevM : Mem := ⟨1, [(0, ⟨0, true,
    (BitVec.ofNat 32 3) :: wrevL⟩)], []⟩
  let wrevPi : Layout := [("v", 0, 0)]
  let wrevRho : Env := [("v", .stdVecVal wrevL),
    ("i", .u64 0), ("j", .u64 3)]
  match memEvalProgStmt vecReverseProg 20 vecReverseWhile
      wrevRho wrevM wrevPi with
  | .ok ((ρ', _, _), .fellThrough) =>
    match envLookup ρ' "v" with
    | some (.stdVecVal got) =>
      if got != [3, 2, 1] then
        throw (IO.userError
          s!"hoare-gallery: reverse loop got={got.map (·.toInt)}, want [3,2,1]")
      else passed := passed + 1
    | _ =>
      throw (IO.userError "hoare-gallery: reverse loop env lost")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: reverse loop want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: reverse loop failed: {(repr e).pretty}")
  -- Segment window `[1,4)` over `[1,2,3,4,5]` exits with
  -- `v=[1,4,3,2,5]` (executable instance of the `hoare_segSwap`
  -- window shape, entry-level).
  match memEvalProgFunc vecSegReverseProg 30 vecSegReverseFunc
      [.stdVecVal ([1, 2, 3, 4, 5] : List (BitVec 32)),
        .u64 1, .u64 4] with
  | .ok (.stdVecVal got) =>
    if got != [1, 4, 3, 2, 5] then
      throw (IO.userError
        s!"hoare-gallery: seg window got={got.map (·.toInt)}, want [1,4,3,2,5]")
    else passed := passed + 1
  | .ok _ =>
    throw (IO.userError "hoare-gallery: seg window want stdVecVal")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: seg window failed: {(repr e).pretty}")
  -- Left rotation by 1 over `[1,2,3,4]` exits with `v=[2,3,4,1]`.
  -- Prose note on the while-rule boundary: the rotate entry is
  -- loopless triple entry-over-entry composition, so there is no
  -- loop for `htripleProg_while_at` to consume — a Hoare triple
  -- for the entry would need program-level `seq`/`callRet`
  -- composition rules, which do not exist yet (named future work;
  -- the executable instance below pins the behavior instead).
  match memEvalProgFunc vecRotateProg 30 vecRotateFunc
      [.stdVecVal ([1, 2, 3, 4] : List (BitVec 32)), .u64 1] with
  | .ok (.stdVecVal got) =>
    if got != [2, 3, 4, 1] then
      throw (IO.userError
        s!"hoare-gallery: rotate got={got.map (·.toInt)}, want [2,3,4,1]")
    else passed := passed + 1
  | .ok _ =>
    throw (IO.userError "hoare-gallery: rotate want stdVecVal")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: rotate failed: {(repr e).pretty}")
  -- Link-rewire step over `nxt=[1,2,3]` from the seeded entry
  -- state (`prev=n=3`, `cur=head=0`): one `revBody` iteration
  -- rewires `nxt[0]` to the predecessor and advances both
  -- cursors (`prev=0`, `cur=1`, `nxt_cur=1`, `nxt=[3,2,3]`).
  let revData : List (BitVec 32) := [10, 20, 30]
  let revNxt : List (BitVec 32) := [1, 2, 3]
  match evalStmtFuel 10 revBody
      (mkRevEnv revData revNxt 3 0 3 0 0) with
  | .ok (ρ', .fellThrough) =>
    match envLookup ρ' "nxt", envLookup ρ' "prev",
        envLookup ρ' "cur", envLookup ρ' "nxt_cur" with
    | some (.stdVecVal gotNxt), some (.u64 gotP),
      some (.u64 gotC), some (.u64 gotX) =>
      if gotNxt != [3, 2, 3] || gotP.toNat != 0 ||
          gotC.toNat != 1 || gotX.toNat != 1 then
        throw (IO.userError
          s!"hoare-gallery: listrev step got nxt={gotNxt.map (·.toInt)}, want [3,2,3]")
      else passed := passed + 1
    | _, _, _, _ =>
      throw (IO.userError "hoare-gallery: listrev step env lost")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: listrev step want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: listrev step failed: {(repr e).pretty}")
  -- Whole chase over `nxt=[1,2,3]` from `head=0` exits with the
  -- new head 2 and rewired links `[3,0,1]` (the links leg is what
  -- sets reversal apart from a head-only spec).
  -- Prose note on the Hoare boundary: J has no Mem-level
  -- (Transfer) presence, so there is no rewire-step triple for
  -- `htripleProg_while_at` to consume yet — a triple would need
  -- the step at Mem level plus the loop-rule application (named
  -- future work; the executable instances above pin the behavior
  -- instead). Rule-of-three status: the R/S swap-step tactics
  -- are Mem-level, so the Func-level chase step is not a third
  -- use — no tactic harvest.
  match revOuterFwd 40 revNxt 3 3 0 with
  | .ok (gotNxt, gotP, gotC) =>
    if gotNxt != [3, 0, 1] || gotP.toNat != 2 || gotC.toNat != 3 then
      throw (IO.userError
        s!"hoare-gallery: listrev chase got nxt={gotNxt.map (·.toInt)}, want [3,0,1]")
    else passed := passed + 1
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: listrev chase failed: {(repr e).pretty}")
  -- Sift step over `v=[1,3,2]` from `root=0, B=3`: `child=2*0+1=1`,
  -- `other=2` loses the pick (`v[1]=3` is not less than `v[2]=2`),
  -- `aR=1 < aC=3` swaps through `vecSet`, `root=1`; the next
  -- descent reads `child=3`, out of bound, and breaks
  -- (`v=[3,1,2]`, `root=1`).
  -- Prose note on the Hoare boundary: H has no Mem-level
  -- (Transfer) presence — all reads are pure `stdVecAt` (the J
  -- precedent) — so there is no sift-step triple for
  -- `htripleProg_while_at` to consume yet (named future work; the
  -- executable instances below pin the behavior instead).
  match evalStmtFuel 40 heapSift
      (mkHeapEnv ([1, 3, 2] : List (BitVec 32))
        (BitVec.ofNat 64 3) (BitVec.ofNat 64 3)
        (BitVec.ofNat 64 3) (BitVec.ofNat 64 3)
        (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (BitVec.ofNat 32 0)
        (BitVec.ofNat 32 0)) with
  | .ok (ρ', .fellThrough) =>
    match envLookup ρ' "v", envLookup ρ' "root" with
    | some (.stdVecVal gotV), some (.u64 gotR) =>
      if gotV != [3, 1, 2] || gotR.toNat != 1 then
        throw (IO.userError
          s!"hoare-gallery: heap sift got v={gotV.map (·.toInt)} root={gotR.toNat}, want [3,1,2]/1")
      else passed := passed + 1
    | _, _ =>
      throw (IO.userError "hoare-gallery: heap sift env lost")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: heap sift want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: heap sift failed: {(repr e).pretty}")
  -- Whole entry over `[3,1,2]` exits with `v=[1,2,3]`
  -- (executable instance of `heapSort_body_ok`: the heapify drain
  -- builds the heap, the extract drain emits ascending order).
  match evalProgFunc heapSortProg 60 heapSortFunc
      [.stdVecVal ([3, 1, 2] : List (BitVec 32)),
        .u64 (BitVec.ofNat 64 3)] with
  | .ok (.stdVecVal got) =>
    if got != [1, 2, 3] then
      throw (IO.userError
        s!"hoare-gallery: heap entry got={got.map (·.toInt)}, want [1,2,3]")
    else passed := passed + 1
  | .ok _ =>
    throw (IO.userError "hoare-gallery: heap entry want stdVecVal")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: heap entry failed: {(repr e).pretty}")
  -- Whole entry over `[4,1,3,1,2]` (duplicates) exits with
  -- `v=[1,1,2,3,4]` (executable shadow of `heapSortFunc_sorted`:
  -- ascending with equal neighbors admitted).
  match evalProgFunc heapSortProg 200 heapSortFunc
      [.stdVecVal ([4, 1, 3, 1, 2] : List (BitVec 32)),
        .u64 (BitVec.ofNat 64 5)] with
  | .ok (.stdVecVal got) =>
    if got != [1, 1, 2, 3, 4] then
      throw (IO.userError
        s!"hoare-gallery: heap dup entry got={got.map (·.toInt)}, want [1,1,2,3,4]")
    else passed := passed + 1
  | .ok _ =>
    throw (IO.userError "hoare-gallery: heap dup entry want stdVecVal")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: heap dup entry failed: {(repr e).pretty}")
  -- Raw-pointer reversal over `[10,20,30]` exits with the new head
  -- (executable shadow of `linkRevFunc_correct`).
  match memEvalStmtFuel 10 linkRevFunc.body
      [("head", .ptrVal (some 2))] linkRevGalleryMem [] with
  | .ok ((_, _, _), .returned (.ptrVal (some 0))) =>
    passed := passed + 1
  | .ok ((_, _, _), .returned v) =>
    throw (IO.userError
      s!"hoare-gallery: listrev got={(repr v).pretty}, want some 0")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: listrev want returned")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: listrev failed: {(repr e).pretty}")
  -- `vecSet` swap pair over `[1,2,3]` exits with `[3,2,1]` and the
  -- framed cell intact (executable shadow of `hoare_vecSetSwap`).
  let swM : Mem := ⟨8, [(7, ⟨9, true, [42]⟩),
    (0, ⟨0, true, [(3 : BitVec 32), 1, 2, 3]⟩)], []⟩
  let swPi : Layout := [("v", 0, 0), ("w", 7, 9)]
  let swRho : Env := [("v", .stdVecVal [1, 2, 3]),
    ("i", .u64 0), ("j", .u64 2), ("a", .i32 1), ("b", .i32 3)]
  match memEvalProgStmt vecReverseProg 20
      (.seq (.vecSet "v" (.var "i") (.var "b"))
        (.vecSet "v" (.var "j") (.var "a"))) swRho swM swPi with
  | .ok ((ρ', m', _), .fellThrough) =>
    match envLookup ρ' "v", memFind m' 7 with
    | some (.stdVecVal got), some ⟨9, true, [w]⟩ =>
      if got != [3, 2, 1] || w != 42 then
        throw (IO.userError
          s!"hoare-gallery: vecSet swap got={got.map (·.toInt)}, want [3,2,1] with frame")
      else passed := passed + 1
    | _, _ =>
      throw (IO.userError "hoare-gallery: vecSet swap lost state")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: vecSet swap want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: vecSet swap failed: {(repr e).pretty}")
  -- `vec_unique` prelude: `w := 1; r := 1` (executable shadow of
  -- `vecUnique_prelude_triple`'s cursor establishment, over the
  -- real fragment pinned above).
  match memEvalProgStmt vecUniqueProg 20 uniquePrelude [] emptyMem [] with
  | .ok ((ρ', _, _), .fellThrough) =>
    match envLookup ρ' "w", envLookup ρ' "r" with
    | some (.u64 bw), some (.u64 br) =>
      if bw.toNat != 1 || br.toNat != 1 then
        throw (IO.userError
          s!"hoare-gallery: unique prelude cursors={(bw.toNat, br.toNat)}, want (1, 1)")
      else passed := passed + 1
    | _, _ =>
      throw (IO.userError "hoare-gallery: unique prelude lost cursors")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: unique prelude want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: unique prelude failed: {(repr e).pretty}")
  -- M16 seed + keep: `a=[5,7]`, `out=[0,0]` → the seed plants
  -- `a[0]`, the keep step records `a[1]` (it differs from the
  -- seeded survivor): `out=[5,7]`, `r=w=2` (executable shadow of
  -- `hoare_uniqueCopySeedKeep`, over the real seed + body).
  let (mA, aA) := memAllocData emptyMem
    [(BitVec.ofNat 32 2), 5, 7]
  let (mAB, aB) := memAllocData mA
    [(BitVec.ofNat 32 2), 0, 0]
  let πsk : Layout := [("a", aA, aA), ("out", aB, aB)]
  let ρsk : Env := [("a", .stdVecVal [5, 7]),
    ("out", .stdVecVal [0, 0]),
    ("r", .u64 (BitVec.ofNat 64 1)),
    ("w", .u64 (BitVec.ofNat 64 1))]
  match memEvalStmtFuel 20
      (.seq vecUniqueCopySeed vecUniqueCopyBody) ρsk mAB πsk with
  | .ok ((ρ', m', _), .fellThrough) =>
    match envLookup ρ' "out", envLookup ρ' "r", envLookup ρ' "w",
        memFind m' aB with
    | some (.stdVecVal got), some (.u64 br), some (.u64 bw),
        some bb =>
      if got != [5, 7] || br.toNat != 2 || bw.toNat != 2 ||
          bb.data != [(BitVec.ofNat 32 2), 5, 7] then
        throw (IO.userError
          s!"hoare-gallery: seed+keep got={got.map (·.toInt)}, cursors={(br.toNat, bw.toNat)}, block={bb.data.map (·.toNat)}, want ([5,7], (2,2), [2,5,7])")
      else passed := passed + 1
    | _, _, _, _ =>
      throw (IO.userError "hoare-gallery: seed+keep lost state")
  | .ok _ =>
    throw (IO.userError "hoare-gallery: seed+keep want fellThrough")
  | .error e =>
    throw (IO.userError
      s!"hoare-gallery: seed+keep failed: {(repr e).pretty}")
  -- Outer `vec_search` iteration over `a=[1,2,3,4]`, `b=[2,3]`
  -- from `i=0`: the window `[1,2]` mismatches at once (`1 != 2`,
  -- loud break), the hit test misses (`0 != 2`), and the start
  -- bumps to `i=1` with `fellThrough`.
  match bindMemArgs vecSearchFunc.args
      [.stdVecVal ([1, 2, 3, 4] : List (BitVec 32)),
       .stdVecVal ([2, 3] : List (BitVec 32))] emptyMem with
  | none =>
    throw (IO.userError "hoare-gallery: search bind failed")
  | some (ρ₀, m, π) =>
    let ρ : Env := ("i", .u64 (BitVec.ofNat 64 0)) :: ρ₀
    match memEvalProgStmt vecSearchProg 30 vecSearchOuterBody ρ m π with
    | .ok ((ρ', _, _), .fellThrough) =>
      match envLookup ρ' "i" with
      | some (.u64 iB) =>
        if iB.toNat != 1 then
          throw (IO.userError
            s!"hoare-gallery: search miss got i={iB.toNat}, want 1")
        else passed := passed + 1
      | _ =>
        throw (IO.userError "hoare-gallery: search miss lost i")
    | .ok _ =>
      throw (IO.userError "hoare-gallery: search miss want fellThrough")
    | .error e =>
      throw (IO.userError
        s!"hoare-gallery: search miss failed: {(repr e).pretty}")
  -- Outer `vec_search` iteration over `a=[1,2,3,4]`, `b=[1,2]`
  -- from `i=0`: the window `[1,2]` fully matches (`j` reaches 2),
  -- the hit test fires, and the start returns at once.
  match bindMemArgs vecSearchFunc.args
      [.stdVecVal ([1, 2, 3, 4] : List (BitVec 32)),
       .stdVecVal ([1, 2] : List (BitVec 32))] emptyMem with
  | none =>
    throw (IO.userError "hoare-gallery: search bind failed")
  | some (ρ₀, m, π) =>
    let ρ : Env := ("i", .u64 (BitVec.ofNat 64 0)) :: ρ₀
    match memEvalProgStmt vecSearchProg 30 vecSearchOuterBody ρ m π with
    | .ok (_, .returned (.u64 r)) =>
      if r.toNat != 0 then
        throw (IO.userError
          s!"hoare-gallery: search hit got={r.toNat}, want 0")
      else passed := passed + 1
    | .ok _ =>
      throw (IO.userError "hoare-gallery: search hit want return")
    | .error e =>
      throw (IO.userError
        s!"hoare-gallery: search hit failed: {(repr e).pretty}")
  IO.println s!"HOAREGALLERY-OK passed={passed}"

/-- Fuel-indexed sum invariant: index `iv` with checked prefix
    sum, `len - iv` iterations of fuel left, both cells pinned.
    Memory and its layout float existentially (`mc`, `πc = π`):
    the accumulator store evolves `mc` every iteration, so the
    invariant cannot pin entry memory. -/
def sumLoopInv (π : Layout) (aa : Addr) (ta : Nat)
    (ac : Addr) (tc : Nat) (l : List (BitVec 32)) (k : Nat) :
    Env × Mem × Layout → Prop :=
  fun st => ∃ ρ rest iv accv mc πc, st = (ρ, mc, πc) ∧ πc = π ∧
    ρ = ("i", .u64 iv) :: ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest ∧
    iv.toNat ≤ l.length ∧
    accv = (l.take iv.toNat).sum ∧
    l.length - iv.toNat ≤ k ∧
    cellsAt mc aa ta l ∧
    cellsAt mc ac tc [accv]

/-- Sum-loop post: index at length, accumulator holds the total
    (memory floats existentially, as in the invariant). -/
def sumLoopPost (π : Layout) (aa : Addr) (ta : Nat)
    (ac : Addr) (tc : Nat) (l : List (BitVec 32)) :
    Env × Mem × Layout → Outcome → Prop :=
  fun st o => o = .fellThrough ∧ ∃ ρ' mc πc, st = (ρ', mc, πc) ∧ πc = π ∧
    envLookup ρ' "i" = some (.u64 (BitVec.ofNat 64 l.length)) ∧
    cellsAt mc ac tc [l.sum] ∧
    cellsAt mc aa ta l

/-- Sum-loop triple: per-prefix overflow freedom is explicit
    caller debt (`hdebt`), lengths fit `u64` (`hn`). -/
theorem hoare_sumLoop (π : Layout) (aa : Addr) (ta : Nat)
    (ac : Addr) (tc : Nat) (l : List (BitVec 32))
    (hlaArr : layoutLookup π "arr" = some (aa, ta))
    (hlaAcc : layoutLookup π "acc" = some (ac, tc))
    (hne : aa ≠ ac)
    (hn : l.length < 2 ^ 64)
    (hdebt : ∀ j (x : BitVec 32), l[j]? = some x →
      checkedAddI32 ((l.take j).sum) x = .ok ((l.take (j + 1)).sum)) :
    ∀ F, HTripleAt F (sumLoopInv π aa ta ac tc l F) sumLoopBody
      (sumLoopPost π aa ta ac tc l) := by
  have hexitQ : ∀ (πq : Layout) (ρs : Env) (ms : Mem) (πs : Layout)
      (iv : BitVec 64) (accv : BitVec 32) (rest : Env),
      πs = πq →
      ρs = ("i", .u64 iv) ::
        ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest →
      iv.toNat = l.length → accv = l.sum →
      cellsAt ms aa ta l → cellsAt ms ac tc [accv] →
      sumLoopPost πq aa ta ac tc l (ρs, ms, πs) .fellThrough := by
    intro πq ρs ms πs iv accv rest hπ hρ heqn htotal harr haccC
    subst htotal
    have hiv : iv = BitVec.ofNat 64 l.length :=
      BitVec.toNat_inj.mp (by rw [ofNat64_toNat _ hn]; exact heqn)
    subst hiv
    exact ⟨rfl, ρs, ms, πs, rfl, hπ, by rw [hρ]; simp [envLookup], haccC, harr⟩
  have hzero : ∀ (ρ' : Env) (m' : Mem) (π' : Layout),
      sumLoopInv π aa ta ac tc l 0 (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) := by
    intro ρ' m' π' hI
    simp only [sumLoopInv] at hI
    obtain ⟨ρ'', rest, iv, accv, mc, πc, heq, _hπc, hρ, hle, hacc, hk, harr,
      haccC⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hle' : l.length ≤ iv.toNat := by omega
    rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ hle']
  have hexit : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      sumLoopInv π aa ta ac tc l k (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) →
      sumLoopPost π aa ta ac tc l (ρ', m', π') .fellThrough := by
    intro k ρ' m' π' hI hgf
    simp only [sumLoopInv] at hI
    obtain ⟨ρ'', rest, iv, accv, mc, πc, heq, hπc, hρ, hle, hacc, hk, harr,
      haccC⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hnb : ¬ iv.toNat < l.length := by
      intro hlt
      rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_true _ hn _ hlt] at hgf
      simp at hgf
    have heqn : iv.toNat = l.length := by omega
    have htotal : accv = l.sum := by
      rw [hacc, heqn, List.take_length]
    exact hexitQ π ρ' m' π' iv accv rest hπc hρ heqn htotal harr haccC
  have hdec : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      sumLoopInv π aa ta ac tc l (k + 1) (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) ∨
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b true) := by
    intro k ρ' m' π' hI
    simp only [sumLoopInv] at hI
    obtain ⟨ρ'', rest, iv, accv, mc, πc, heq, _hπc, hρ, hle, hacc, hk, harr,
      haccC⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    by_cases hlt : iv.toNat < l.length
    · right; rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_true _ hn _ hlt]
    · left; rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ (Nat.le_of_not_lt hlt)]
  have hstep : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      sumLoopInv π aa ta ac tc l (k + 1) (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b true) →
      ∃ Pmid Qmid, HTriple Pmid
        (.seq (.mstore "acc" (.lit (.u64 0))
                (.add (.mload "acc" (.lit (.u64 0)))
                  (.mload "arr" (.var "i"))))
              (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))) Qmid ∧
        Pmid (ρ', m', π') ∧
        (∀ ρ₁ m₁ π₁ o, Qmid (ρ₁, m₁, π₁) o →
          (o = .fellThrough ∨ o = .continued) ∧
          sumLoopInv π aa ta ac tc l k (ρ₁, m₁, π₁)) := by
    intro k ρ' m' π' hI hgt
    simp only [sumLoopInv] at hI
    obtain ⟨ρ'', rest, iv, accv, mc, πc, heq, hπc, hρ, hle, hacc, hk, harr,
      haccC⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hlaArr' : layoutLookup π' "arr" = some (aa, ta) := by
      rw [hπc]; exact hlaArr
    have hlaAcc' : layoutLookup π' "acc" = some (ac, tc) := by
      rw [hπc]; exact hlaAcc
    by_cases hlt : iv.toNat < l.length
    · have hget : l[iv.toNat]? = some l[iv.toNat] :=
        List.getElem?_eq_getElem hlt
      have hmemArr : memLoad m' aa ta iv.toNat = .ok l[iv.toNat] :=
        memLoad_cellsAt _ _ _ _ _ _ harr hget
      have hmemAcc : memLoad m' ac tc 0 = .ok accv :=
        memLoad_cellsAt _ _ _ _ _ _ haccC
          (List.getElem?_eq_getElem (Nat.zero_lt_succ _))
      have hi_eval : memEvalExpr (.var "i") ρ' m' π' = .ok (.u64 iv) := by
        rw [memEvalExpr_var]; exact evalExpr_var_hit _ _ _ hi
      have hmArr : memEvalExpr (.mload "arr" (.var "i")) ρ' m' π'
          = .ok (.i32 l[iv.toNat]) :=
        hexpr_mload "arr" (.var "i") ρ' m' π' iv _ aa ta hlaArr' hi_eval hmemArr
      have hmAcc : memEvalExpr (.mload "acc" (.lit (.u64 0))) ρ' m' π'
          = .ok (.i32 accv) :=
        hexpr_mload "acc" (.lit (.u64 0)) ρ' m' π' 0 accv ac tc hlaAcc'
          (hoare_lit_eval (.u64 0) _ _ _) hmemAcc
      have hadd : memEvalExpr
          (.add (.mload "acc" (.lit (.u64 0)))
            (.mload "arr" (.var "i"))) ρ' m' π'
          = .ok (.i32 ((l.take (iv.toNat + 1)).sum)) := by
        have h := memEvalExpr_add_ok _ _ ρ' m' π' accv _ hmAcc hmArr
        have hd := hdebt iv.toNat _ hget
        rw [hacc, hd] at h
        exact h
      have hsa : memStore m' ac tc 0 ((l.take (iv.toNat + 1)).sum)
          = .ok ⟨m'.next, (ac, ⟨tc, true,
            [accv].set 0 ((l.take (iv.toNat + 1)).sum)⟩) :: m'.blocks,
            m'.blocks64⟩ :=
        memStore_cellsAt _ _ _ _ _ _ haccC (Nat.zero_lt_succ _)
      have hstore : HTriple (fun st => st = (ρ', m', π'))
          (.mstore "acc" (.lit (.u64 0))
            (.add (.mload "acc" (.lit (.u64 0)))
              (.mload "arr" (.var "i"))))
          (fun st o => o = .fellThrough ∧ ∃ m₁, st = (ρ', m₁, π') ∧
            cellsAt m₁ aa ta l ∧
            cellsAt m₁ ac tc ([accv].set 0 ((l.take (iv.toNat + 1)).sum))) := by
        intro F ρ₀ m₀ π₀ hP
        simp only [Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        have hev := memEvalStmtFuel_mstore_ok F "acc" (.lit (.u64 0))
          (.add (.mload "acc" (.lit (.u64 0)))
            (.mload "arr" (.var "i")))
          ρ₀ m₀ π₀ 0 _ ac tc _
          (hoare_lit_eval (.u64 0) _ _ _) hadd hlaAcc' hsa
        refine ⟨ρ₀, _, π₀, .fellThrough, hev, rfl, ⟨_, rfl, ?_, ?_⟩⟩
        · unfold cellsAt
          rw [memFind_memStore_other _ _ _ _ _ _ _ hsa hne]
          exact harr
        · exact memFind_cellsAt_store _ _ _ _ _ _ _ haccC
            (Nat.zero_lt_succ _) hsa
      have hassign : HTriple
          (fun st => ∃ m₁, st = (ρ', m₁, π') ∧
            cellsAt m₁ aa ta l ∧
            cellsAt m₁ ac tc ([accv].set 0 ((l.take (iv.toNat + 1)).sum)))
          (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
          (fun st o => (o = .fellThrough ∨ o = .continued) ∧
            sumLoopInv π aa ta ac tc l k st) := by
        intro F ρ₀ m₀ π₀ hP
        obtain ⟨m₁, heq1, hA, hB⟩ := hP
        obtain ⟨rfl, rfl, rfl⟩ := heq1
        obtain ⟨hagree, hval, hu⟩ := hoare_uadd_incr_facts _ _ _ _ _ _ hρ
        have hfr := htriple_assign "i"
          (.uadd (.var "i") (.lit (.u64 1)))
          ρ' m₀ π' (.u64 (iv + 1))
          ((("i", .u64 (iv + 1)) ::
            ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest))
          hagree hval hu
        obtain ⟨ρ₂, m₂, π₂, o₂, hev₂, hQ₂⟩ := hfr F ρ' m₀ π' rfl
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hQ₂
        refine ⟨_, _, _, _, hev₂, Or.inl rfl, _, _, (iv + 1),
          ((l.take (iv.toNat + 1)).sum), _, _, rfl, hπc, rfl,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [u64_succ_toNat _ _ hn hlt]; omega
        · rw [u64_succ_toNat _ _ hn hlt]
        · rw [u64_succ_toNat _ _ hn hlt]; omega
        · exact hA
        · simpa using hB
      exact ⟨_, _, htriple_seq _ _ _ _ _ hstore hassign, rfl,
        fun ρ₁ m₁ π₁ o h => h⟩
    · rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ (Nat.le_of_not_lt hlt)] at hgt
      simp at hgt
  exact htriple_while_at _ _ _ _ hzero hexit hdec hstep

/-- Fuel-indexed increment invariant: the visited prefix is
    incremented, the suffix untouched, `len - iv` fuel left.
    Memory floats existentially, as in the sum loop. -/
def incrLoopInv (π : Layout) (aa : Addr) (ta : Nat)
    (l : List (BitVec 32)) (k : Nat) :
    Env × Mem × Layout → Prop :=
  fun st => ∃ ρ rest iv mc πc, st = (ρ, mc, πc) ∧ πc = π ∧
    ρ = ("i", .u64 iv) :: ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest ∧
    iv.toNat ≤ l.length ∧
    l.length - iv.toNat ≤ k ∧
    cellsAt mc aa ta ((l.take iv.toNat).map (· + 1) ++ l.drop iv.toNat)

/-- Increment post: every word incremented, index at length. -/
def incrLoopPost (π : Layout) (aa : Addr) (ta : Nat)
    (l : List (BitVec 32)) :
    Env × Mem × Layout → Outcome → Prop :=
  fun st o => o = .fellThrough ∧ ∃ ρ' mc πc, st = (ρ', mc, πc) ∧ πc = π ∧
    envLookup ρ' "i" = some (.u64 (BitVec.ofNat 64 l.length)) ∧
    cellsAt mc aa ta (l.map (· + 1))

/-- In-place increment triple: per-word overflow freedom is
    explicit caller debt (`hdebt`), lengths fit `u64` (`hn`). -/
theorem hoare_incrLoop (π : Layout) (aa : Addr) (ta : Nat)
    (l : List (BitVec 32))
    (hlaArr : layoutLookup π "arr" = some (aa, ta))
    (hn : l.length < 2 ^ 64)
    (hdebt : ∀ (j : Nat) (x : BitVec 32), l[j]? = some x →
      checkedAddI32 x 1 = .ok (x + 1)) :
    ∀ F, HTripleAt F (incrLoopInv π aa ta l F) incrLoopBody
      (incrLoopPost π aa ta l) := by
  have ihexitQ : ∀ (πq : Layout) (ρs : Env) (ms : Mem) (πs : Layout)
      (iv : BitVec 64) (rest : Env),
      πs = πq →
      ρs = ("i", .u64 iv) ::
        ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest →
      iv.toNat = l.length →
      cellsAt ms aa ta ((l.take iv.toNat).map (· + 1) ++ l.drop iv.toNat) →
      incrLoopPost πq aa ta l (ρs, ms, πs) .fellThrough := by
    intro πq ρs ms πs iv rest hπ hρ heqn harr
    have hiv : iv = BitVec.ofNat 64 l.length :=
      BitVec.toNat_inj.mp (by rw [ofNat64_toNat _ hn]; exact heqn)
    subst hiv
    rw [ofNat64_toNat _ hn, List.take_length, List.drop_length] at harr
    exact ⟨rfl, ρs, ms, πs, rfl, hπ, by rw [hρ]; simp [envLookup],
      by simpa using harr⟩
  have ihzero : ∀ (ρ' : Env) (m' : Mem) (π' : Layout),
      incrLoopInv π aa ta l 0 (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) := by
    intro ρ' m' π' hI
    simp only [incrLoopInv] at hI
    obtain ⟨ρ'', rest, iv, mc, πc, heq, _hπc, hρ, hle, hk, harr⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hle' : l.length ≤ iv.toNat := by omega
    rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ hle']
  have ihexit : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      incrLoopInv π aa ta l k (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) →
      incrLoopPost π aa ta l (ρ', m', π') .fellThrough := by
    intro k ρ' m' π' hI hgf
    simp only [incrLoopInv] at hI
    obtain ⟨ρ'', rest, iv, mc, πc, heq, hπc, hρ, hle, hk, harr⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hnb : ¬ iv.toNat < l.length := by
      intro hlt
      rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_true _ hn _ hlt] at hgf
      simp at hgf
    have heqn : iv.toNat = l.length := by omega
    exact ihexitQ π ρ' m' π' iv rest hπc hρ heqn harr
  have ihdec : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      incrLoopInv π aa ta l (k + 1) (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b false) ∨
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b true) := by
    intro k ρ' m' π' hI
    simp only [incrLoopInv] at hI
    obtain ⟨ρ'', rest, iv, mc, πc, heq, _hπc, hρ, hle, hk, harr⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    by_cases hlt : iv.toNat < l.length
    · right; rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_true _ hn _ hlt]
    · left; rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ (Nat.le_of_not_lt hlt)]
  have ihstep : ∀ (k : Nat) (ρ' : Env) (m' : Mem) (π' : Layout),
      incrLoopInv π aa ta l (k + 1) (ρ', m', π') →
      memEvalExpr (.ult (.var "i") (.var "len")) ρ' m' π'
        = .ok (.b true) →
      ∃ Pmid Qmid, HTriple Pmid
        (.seq (.mstore "arr" (.var "i")
                (.add (.mload "arr" (.var "i")) (.lit (.i32 1))))
              (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))) Qmid ∧
        Pmid (ρ', m', π') ∧
        (∀ ρ₁ m₁ π₁ o, Qmid (ρ₁, m₁, π₁) o →
          (o = .fellThrough ∨ o = .continued) ∧
          incrLoopInv π aa ta l k (ρ₁, m₁, π₁)) := by
    intro k ρ' m' π' hI hgt
    simp only [incrLoopInv] at hI
    obtain ⟨ρ'', rest, iv, mc, πc, heq, hπc, hρ, hle, hk, harr⟩ := hI
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨hi, hlen⟩ := envLookup_ilen _ _ _ _ hρ
    have hlaArr' : layoutLookup π' "arr" = some (aa, ta) := by
      rw [hπc]; exact hlaArr
    by_cases hlt : iv.toNat < l.length
    · have hget : l[iv.toNat]? = some l[iv.toNat] :=
        List.getElem?_eq_getElem hlt
      have hgetC : (((l.take iv.toNat).map (· + 1) ++
          l.drop iv.toNat)[iv.toNat]? = some l[iv.toNat]) :=
        take_map_drop_getElem l iv.toNat hlt
      have hmemArr : memLoad m' aa ta iv.toNat = .ok l[iv.toNat] :=
        memLoad_cellsAt _ _ _ _ _ _ harr hgetC
      have hi_eval : memEvalExpr (.var "i") ρ' m' π' = .ok (.u64 iv) := by
        rw [memEvalExpr_var]; exact evalExpr_var_hit _ _ _ hi
      have hmArr : memEvalExpr (.mload "arr" (.var "i")) ρ' m' π'
          = .ok (.i32 l[iv.toNat]) :=
        hexpr_mload "arr" (.var "i") ρ' m' π' iv _ aa ta hlaArr' hi_eval hmemArr
      have hlit1 : memEvalExpr (.lit (.i32 1)) ρ' m' π' = .ok (.i32 1) :=
        hoare_lit_eval (.i32 1) _ _ _
      have hadd : memEvalExpr
          (.add (.mload "arr" (.var "i")) (.lit (.i32 1))) ρ' m' π'
          = .ok (.i32 (l[iv.toNat] + 1)) := by
        have h := memEvalExpr_add_ok _ _ ρ' m' π' _ _ hmArr hlit1
        have hd := hdebt iv.toNat _ hget
        rw [hd] at h
        exact h
      have hlenC : iv.toNat <
          (((l.take iv.toNat).map (· + 1) ++ l.drop iv.toNat).length) := by
        simp only [List.length_append, List.length_map, List.length_take,
          List.length_drop]
        omega
      have hsa : memStore m' aa ta iv.toNat (l[iv.toNat] + 1)
          = .ok ⟨m'.next, (aa, ⟨ta, true,
            ((l.take iv.toNat).map (· + 1) ++ l.drop iv.toNat).set iv.toNat
              (l[iv.toNat] + 1)⟩) :: m'.blocks,
            m'.blocks64⟩ :=
        memStore_cellsAt _ _ _ _ _ _ harr hlenC
      have hstore : HTriple (fun st => st = (ρ', m', π'))
          (.mstore "arr" (.var "i")
            (.add (.mload "arr" (.var "i")) (.lit (.i32 1))))
          (fun st o => o = .fellThrough ∧ ∃ m₁, st = (ρ', m₁, π') ∧
            cellsAt m₁ aa ta (((l.take iv.toNat).map (· + 1) ++
              l.drop iv.toNat).set iv.toNat (l[iv.toNat] + 1))) := by
        intro F ρ₀ m₀ π₀ hP
        simp only [Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        have hev := memEvalStmtFuel_mstore_ok F "arr" (.var "i")
          (.add (.mload "arr" (.var "i")) (.lit (.i32 1)))
          ρ₀ m₀ π₀ iv _ aa ta _
          hi_eval hadd hlaArr' hsa
        refine ⟨ρ₀, _, π₀, .fellThrough, hev, rfl, ⟨_, rfl, ?_⟩⟩
        exact memFind_cellsAt_store _ _ _ _ _ _ _ harr hlenC hsa
      have hassign : HTriple
          (fun st => ∃ m₁, st = (ρ', m₁, π') ∧
            cellsAt m₁ aa ta (((l.take iv.toNat).map (· + 1) ++
              l.drop iv.toNat).set iv.toNat (l[iv.toNat] + 1)))
          (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
          (fun st o => (o = .fellThrough ∨ o = .continued) ∧
            incrLoopInv π aa ta l k st) := by
        intro F ρ₀ m₀ π₀ hP
        obtain ⟨m₁, heq1, hA⟩ := hP
        obtain ⟨rfl, rfl, rfl⟩ := heq1
        obtain ⟨hagree, hval, hu⟩ := hoare_uadd_incr_facts _ _ _ _ _ _ hρ
        have hfr := htriple_assign "i"
          (.uadd (.var "i") (.lit (.u64 1)))
          ρ' m₀ π' (.u64 (iv + 1))
          ((("i", .u64 (iv + 1)) ::
            ("len", .u64 (BitVec.ofNat 64 l.length)) :: rest))
          hagree hval hu
        obtain ⟨ρ₂, m₂, π₂, o₂, hev₂, hQ₂⟩ := hfr F ρ' m₀ π' rfl
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hQ₂
        refine ⟨_, _, _, _, hev₂, Or.inl rfl, _, _, (iv + 1), _, _,
          rfl, hπc, rfl, ?_, ?_, ?_⟩
        · rw [u64_succ_toNat _ _ hn hlt]; omega
        · rw [u64_succ_toNat _ _ hn hlt]; omega
        · rw [u64_succ_toNat _ _ hn hlt,
            ←take_map_drop_set_succ l iv.toNat hlt]
          exact hA
      exact ⟨_, _, htriple_seq _ _ _ _ _ hstore hassign, rfl,
        fun ρ₁ m₁ π₁ o h => h⟩
    · rw [memEvalExpr_ult_ilen _ _ _ _ _ hi hlen, ult_ofNat64_false _ hn _ (Nat.le_of_not_lt hlt)] at hgt
      simp at hgt
  exact htriple_while_at _ _ _ _ ihzero ihexit ihdec ihstep


end HoareGallery

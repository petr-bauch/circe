/-
Circe.Contracts.VecDifference — stable contract for
`vec_difference` (sorted-range difference, P2-M15; milestone
G, G3).

The kernel proofs (`Circe.Emit.VecDifference`,
`Circe.Transfer.VecDifference`, `Circe.Specs.Difference`)
thread fuel, environments, layouts, and three memory blocks
through ~3,200 lines (main merge + left drain; leftover right
elements are never recorded). Callers should not re-thread
any of that. This module is the public surface:

- `vec_difference_contract`: the memory run returns the
  difference-oracle count — the single ok leg (total on
  fitting records);
- `differenceInv` / `differenceInv_entry`: the main-merge
  invariant in ideal vocabulary (same lineage as
  `intersectInv`, with the difference oracle and the
  left-only capacity) and its establishment at the
  `(0, 0, 0)` seed (maintenance is `differenceMainFwd_ok`;
  the left drain threads the same conservation to the exit
  and is not renamed here);
- `caller_difference_prefix_length`: a caller-side
  consequence proved using only the contract plus the
  `TwoCursor` pack.

No new pack: the closing rides `take_length_of_le` (the U3
rule).
-/
import Circe.Transfer.VecDifference
import Circe.Lemmas.TwoCursor

/-- Main-merge invariant in ideal vocabulary: the recorded
    prefix is sorted, every recorded word tests `slt`-false
    against both unscanned suffixes, the remaining left
    capacity fits the record, the recorded prefix plus the
    oracle of the remainders conserves the whole oracle, and
    the record length is preserved. Maintenance across
    main-merge steps is `differenceMainFwd_ok`; establishment
    at the seed is `differenceInv_entry` below. -/
def differenceInv (la lb : List (BitVec 32)) (i j w : Nat)
    (lo lo₀ : List (BitVec 32)) : Prop :=
  SortedSeg lo 0 w ∧
  (∀ p, p < w → ∀ a, lo[p]? = some a →
    ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
    (b.slt a) = false) ∧
  (∀ p, p < w → ∀ a, lo[p]? = some a →
    ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
    (b.slt a) = false) ∧
  w + (la.length - i) ≤ lo.length ∧
  lo.take w ++ differenceOracle (la.drop i) (lb.drop j) =
    differenceOracle la lb ∧
  lo.length = lo₀.length

/-- The `(0, 0, 0)` seed establishes the invariant on any
    inputs with a fitting record: sortedness and both cross
    facts hold vacuously, capacity is the entry hypothesis,
    conservation is `hZ0`. -/
theorem differenceInv_entry (la lb lo : List (BitVec 32))
    (hcap0 : la.length ≤ lo.length) :
    differenceInv la lb 0 0 0 lo lo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro p hlo hpq hqk a b ha hb
    have hfalse : False := by omega
    exact hfalse.elim
  · intro p hp a ha q hiq hq b hb
    have hfalse : False := by omega
    exact hfalse.elim
  · intro p hp a ha q hjq hq b hb
    have hfalse : False := by omega
    exact hfalse.elim
  · simpa using hcap0
  · simp

/-- Stable contract: on sufficient fuel with sorted inputs and
    a fitting record, the memory run returns the
    difference-oracle count. This is the only theorem callers
    need — it replays the
    `evalProgFunc_vecDifference_spec_ok` closing (main
    no-fail + drain no-fail + `vecDifferenceFwd_correct`)
    against the memory entry
    `memEvalProgFunc_vecDifference_ok`. -/
theorem vec_difference_contract (F : Nat)
    (la lb lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : la.length ≤ lo.length) :
    ∃ w', memEvalProgFunc vecDifferenceProg F vecDifferenceFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
      w' = (differenceOracle la lb).length := by
  have hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨i, j, w, lo₁, hfwdM⟩ :=
    differenceMainFwd_noFail la lb lo (la.length + lb.length + 1) 0 0 0
      (by omega) (by omega) (by omega)
  obtain ⟨i₂, w₂, lo₂, hfwdA⟩ :=
    differenceDrainFwd_noFail la lo₁ (la.length - i) i w (by omega)
  have hmem := memEvalProgFunc_vecDifference_ok F la lb lo i j w lo₁
    i₂ w₂ lo₂
    hla64 hlb64 hlo64 hF hreadA hreadB hreadO hcap0 hfwdM hfwdA
  have hlen := (vecDifferenceFwd_correct la lb lo hsA hsB hcap0 i j w lo₁
    i₂ w₂ lo₂ hfwdM hfwdA).2.2
  exact ⟨w₂, hmem, hlen⟩

/-- Caller-side consequence, proved using only the contract
    plus the `TwoCursor` pack: the oracle prefix taken at the
    returned count has exactly that length. No evaluator,
    memory, or fuel facts appear — the larger proof plugs the
    contract in and reasons about lists. -/
theorem caller_difference_prefix_length (F : Nat)
    (la lb lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : la.length ≤ lo.length) :
    ∃ w', memEvalProgFunc vecDifferenceProg F vecDifferenceFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
      ((differenceOracle la lb).take w').length = w' := by
  obtain ⟨w', heval, hlen⟩ :=
    vec_difference_contract F la lb lo hla64 hlb64 hlo64 hF hsA hsB hcap0
  refine ⟨w', heval, ?_⟩
  rw [hlen]
  exact take_length_of_le _ _ (Nat.le_refl _)

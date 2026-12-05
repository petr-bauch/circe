/-
Circe.Contracts.VecIntersect — stable contract for
`vec_intersect` (sorted-range intersection, P2-M11; milestone
G, G3).

The kernel proofs (`Circe.Emit.VecIntersect`,
`Circe.Transfer.VecIntersect`, `Circe.Specs.Intersect`)
thread fuel, environments, layouts, and three memory blocks
through ~2,300 lines. Callers should not re-thread any of
that. This module is the public surface:

- `vec_intersect_contract`: the memory run returns the
  intersection-oracle count — the single ok leg (total on
  fitting records);
- `intersectInv` / `intersectInv_entry`: the two-cursor merge
  invariant in ideal vocabulary (sorted recorded prefix,
  cross facts against both unscanned suffixes, capacity, and
  the conservation equation) and its establishment at the
  `(0, 0, 0)` seed (maintenance is `intersectFwd_ok`, never a
  copy);
- `caller_intersect_prefix_length`: a caller-side consequence
  proved using only the contract plus the `TwoCursor` pack.

No new pack: the closing rides `take_length_of_le` (the U3
rule). The union/difference facades share this invariant
lineage with their own oracle and capacity.
-/
import Circe.Transfer.VecIntersect
import Circe.Lemmas.TwoCursor

/-- Two-cursor merge invariant in ideal vocabulary: the
    recorded prefix is sorted, every recorded word tests
    `slt`-false against both unscanned suffixes, the
    remaining capacity fits the record, the recorded prefix
    plus the oracle of the remainders conserves the whole
    oracle, and the record length is preserved. Maintenance
    across steps is `intersectFwd_ok`; establishment at the
    seed is `intersectInv_entry` below. -/
def intersectInv (la lb : List (BitVec 32)) (i j w : Nat)
    (lo lo₀ : List (BitVec 32)) : Prop :=
  SortedSeg lo 0 w ∧
  (∀ p, p < w → ∀ a, lo[p]? = some a →
    ∀ q, i ≤ q → q < la.length → ∀ b, la[q]? = some b →
    (b.slt a) = false) ∧
  (∀ p, p < w → ∀ a, lo[p]? = some a →
    ∀ q, j ≤ q → q < lb.length → ∀ b, lb[q]? = some b →
    (b.slt a) = false) ∧
  w + min (la.length - i) (lb.length - j) ≤ lo.length ∧
  lo.take w ++ intersectOracle (la.drop i) (lb.drop j) =
    intersectOracle la lb ∧
  lo.length = lo₀.length

/-- The `(0, 0, 0)` seed establishes the invariant on sorted
    inputs with a fitting record: sortedness and both cross
    facts hold vacuously, capacity is the entry hypothesis,
    conservation is `hZ0`. -/
theorem intersectInv_entry (la lb lo : List (BitVec 32))
    (hcap0 : min la.length lb.length ≤ lo.length) :
    intersectInv la lb 0 0 0 lo lo := by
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
    intersection-oracle count. This is the only theorem
    callers need — it replays the
    `evalProgFunc_vecIntersect_spec_ok` closing (forward
    no-fail + `intersectFwd_correct`) against the memory entry
    `memEvalProgFunc_vecIntersect_ok`. -/
theorem vec_intersect_contract (F : Nat)
    (la lb lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : min la.length lb.length ≤ lo.length) :
    ∃ w', memEvalProgFunc vecIntersectProg F vecIntersectFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
      w' = (intersectOracle la lb).length := by
  have hreadA : ∀ p, p < la.length → ∃ x, la[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadB : ∀ p, p < lb.length → ∃ x, lb[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hreadO : ∀ p, p < lo.length → ∃ x, lo[p]? = some x :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨i', j', w', lo', hfwd⟩ :=
    intersectFwd_noFail la lb lo (la.length + lb.length + 1) 0 0 0
      (by omega) (by omega) (by omega)
  have hmem := memEvalProgFunc_vecIntersect_ok F la lb lo i' j' w' lo'
    hla64 hlb64 hlo64 hF hreadA hreadB hreadO hcap0 hfwd
  have hlen := (intersectFwd_correct la lb lo hsA hsB hcap0 i' j' w' lo'
    hfwd).2.2
  exact ⟨w', hmem, hlen⟩

/-- Caller-side consequence, proved using only the contract
    plus the `TwoCursor` pack: the oracle prefix taken at the
    returned count has exactly that length. No evaluator,
    memory, or fuel facts appear — the larger proof plugs the
    contract in and reasons about lists. -/
theorem caller_intersect_prefix_length (F : Nat)
    (la lb lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlb64 : lb.length < 2 ^ 64)
    (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + lb.length + 1 ≤ F)
    (hsA : SortedSeg la 0 la.length) (hsB : SortedSeg lb 0 lb.length)
    (hcap0 : min la.length lb.length ≤ lo.length) :
    ∃ w', memEvalProgFunc vecIntersectProg F vecIntersectFunc
      [.stdVecVal la, .stdVecVal lb, .stdVecVal lo] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
      ((intersectOracle la lb).take w').length = w' := by
  obtain ⟨w', heval, hlen⟩ :=
    vec_intersect_contract F la lb lo hla64 hlb64 hlo64 hF hsA hsB hcap0
  refine ⟨w', heval, ?_⟩
  rw [hlen]
  exact take_length_of_le _ _ (Nat.le_refl _)

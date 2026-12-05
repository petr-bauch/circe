/-
Circe.Contracts.VecReverseCopy — stable contract for
`vec_reverse_copy` (caller-record reverse, P2-M17; milestone G, G3).

The kernel proofs (`Circe.Emit.VecReverseCopy`,
`Circe.Transfer.VecReverseCopy`) thread fuel, environments,
layouts, and two memory blocks through ~2,500 lines. Callers
should not re-thread any of that. This module is the public
surface:

- `vec_reverse_copy_contract`: fits leg — the memory run
  returns the source length over the reversed recorded prefix,
  output length unchanged (delegates to the memory-level
  `evalProgFunc_vecReverseCopy_spec_ok`, no new proof);
- `vec_reverse_copy_contract_short`: short leg — a short
  record fails loud (delegates to
  `evalProgFunc_vecReverseCopy_spec_err`);
- `reverseCopyInv` / `reverseCopyInv_entry`: the loop
  invariant in ideal vocabulary and its establishment at the
  `(0, len)` seed (maintenance is the forward loop,
  `valReverseCopyLoop_ok`, never a copy);
- `caller_reverseCopy_prefix_length`: a caller-side
  consequence proved using only the contract plus the
  `TwoCursor` pack.

No new pack: both closings ride `take_length_of_le` (the U3
rule — second use of the pack in this shape, not a third).
-/
import Circe.Transfer.VecReverseCopy
import Circe.Lemmas.TwoCursor

/-- Loop invariant in ideal vocabulary: the write and read
    cursors split the input length, the recorded prefix is the
    reverse of the scanned suffix, record length preserved
    against the caller-supplied length. Maintenance across
    steps is `valReverseCopyLoop_ok`; establishment at the
    seed is `reverseCopyInv_entry` below. -/
def reverseCopyInv (la : List (BitVec 32)) (w j : Nat)
    (lo lo₀ : List (BitVec 32)) : Prop :=
  w + j = la.length ∧ j ≤ la.length ∧
    lo.take w = (la.drop j).reverse ∧
    lo.length = lo₀.length

/-- The `(0, len)` seed establishes the invariant on any input
    and record: the empty prefix is the reverse of the empty
    (fully unscanned) suffix, lengths untouched. -/
theorem reverseCopyInv_entry (la lo : List (BitVec 32)) :
    reverseCopyInv la 0 la.length lo lo := by
  refine ⟨by omega, Nat.le_refl _, ?_, rfl⟩
  simp [List.drop_length]

/-- Stable contract, fits leg: on sufficient fuel with a
    fitting record, the memory run returns the source length
    over the reversed recorded prefix, record length
    unchanged. This is the only theorem callers need for the
    fits case. -/
theorem vec_reverse_copy_contract (F : Nat)
    (la lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hcap : la.length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      memEvalProgFunc vecReverseCopyProg F vecReverseCopyFunc
        [.stdVecVal la, .stdVecVal lo] =
        .ok (.u64 (BitVec.ofNat 64 w')) ∧
      lo'.take w' = la.reverse ∧
      w' = la.length ∧
      lo'.length = lo.length :=
  evalProgFunc_vecReverseCopy_spec_ok F la lo hla64 hlo64 hF hcap

/-- Stable contract, short leg: a short record fails loud on
    the memory layer. -/
theorem vec_reverse_copy_contract_short (F : Nat)
    (la lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hmore : lo.length < la.length) :
    memEvalProgFunc vecReverseCopyProg F vecReverseCopyFunc
      [.stdVecVal la, .stdVecVal lo] =
      .error .AssertFail :=
  evalProgFunc_vecReverseCopy_spec_err F la lo hla64 hlo64 hF hmore

/-- Caller-side consequence, proved using only the contract
    plus the `TwoCursor` pack: the recorded prefix has
    exactly the returned length. No evaluator, memory, or
    fuel facts appear — the larger proof plugs the contract
    in and reasons about lists. -/
theorem caller_reverseCopy_prefix_length (F : Nat)
    (la lo : List (BitVec 32))
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length ≤ F)
    (hcap : la.length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      memEvalProgFunc vecReverseCopyProg F vecReverseCopyFunc
        [.stdVecVal la, .stdVecVal lo] =
        .ok (.u64 (BitVec.ofNat 64 w')) ∧
      (lo'.take w').length = w' := by
  obtain ⟨w', lo', heval, hpref, hwlen, hlen'⟩ :=
    vec_reverse_copy_contract F la lo hla64 hlo64 hF hcap
  refine ⟨w', lo', heval, ?_⟩
  rw [hpref, hwlen, List.length_reverse]

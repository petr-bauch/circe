/-
Circe.Contracts.VecCopyIf — stable contract for `vec_copy_if`
(out-of-place filter, P2-M12; milestone G, G2).

The kernel proofs (`Circe.Emit.VecCopyIf`,
`Circe.Transfer.VecCopyIf`, `Circe.Specs.CopyIf`) thread fuel,
environments, layouts, and two memory blocks through ~2,400
lines. Callers should not re-thread any of that. This module
is the public surface:

- `vec_copy_if_contract`: fits leg — the memory run returns
  the survivor count over the filtered recorded prefix, output
  length unchanged; one theorem, no `Env`/`Mem`/`Layout`/fuel
  in the statement beyond the fuel bound every entry takes;
- `vec_copy_if_contract_short`: short leg — a short record
  fails loud;
- `copyIfInv` / `copyIfInv_entry`: the loop invariant in ideal
  vocabulary and its establishment at the `(0, 0)` seed
  (maintenance is `copyIfFwd_prefix`, never a copy);
- `caller_copyIf_prefix_length`: a caller-side consequence
  proved using only the contract plus the `TwoCursor` pack.

Nothing here changes existing statements: the fits leg replays
the `evalProgFunc_vecCopyIf_spec_ok` closing (forward ok +
`copyIfFwd_prefix` + `copyIfFwd_le`) against the memory entry
`memEvalProgFunc_vecCopyIf_ok`; the short leg pairs
`copyIfFwd_err_of_overflow` with
`memEvalProgFunc_vecCopyIf_err`.
-/
import Circe.Transfer.VecCopyIf
import Circe.Lemmas.TwoCursor

/-- Loop invariant in ideal vocabulary: cursors in range, the
    recorded prefix is the filter of the scanned input prefix,
    record length preserved against the caller-supplied
    length. Maintenance across keep/drop steps is
    `copyIfFwd_prefix`; establishment at the seed is
    `copyIfInv_entry` below. -/
def copyIfInv (la : List (BitVec 32)) (x : BitVec 32) (w r : Nat)
    (lo lo₀ : List (BitVec 32)) : Prop :=
  w ≤ r ∧ r ≤ la.length ∧
    lo.take w = ((la.take r).filter (fun y => (y != x))) ∧
    lo.length = lo₀.length

/-- The `(0, 0)` seed establishes the invariant on any input
    and record: the empty prefix is the filter of the empty
    scan, lengths untouched. -/
theorem copyIfInv_entry (la lo : List (BitVec 32)) (x : BitVec 32) :
    copyIfInv la x 0 0 lo lo := by
  refine ⟨Nat.le_refl _, Nat.zero_le _, ?_, rfl⟩
  simp

/-- Stable contract, fits leg: on sufficient fuel with a
    fitting record, the memory run returns the survivor count
    over the filtered recorded prefix, record length
    unchanged. This is the only theorem callers need for the
    fits case. -/
theorem vec_copy_if_contract (F : Nat)
    (la lo : List (BitVec 32)) (x : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      memEvalProgFunc vecCopyIfProg F vecCopyIfFunc
        [.stdVecVal la, .stdVecVal lo, .i32 x] =
        .ok (.u64 (BitVec.ofNat 64 w')) ∧
      lo'.take w' = la.filter (fun y => (y != x)) ∧
      w' = (la.filter (fun y => (y != x))).length ∧
      lo'.length = lo.length := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  obtain ⟨w', lo', hfwd⟩ := copyIfFwd_ok x la lo la.length 0 0
    (Nat.zero_le _) (by omega) hread (by simp) hcap
  have hmem := memEvalProgFunc_vecCopyIf_ok F la lo x w' lo'
    hla64 hlo64 hF hread hcap hfwd
  obtain ⟨hpref, _hle, hlen⟩ := copyIfFwd_prefix x la lo la.length 0 0 w'
    lo lo' (Nat.zero_le _) (by omega) rfl hread (by simp) hcap
    (by simp) (fun j _ => rfl) hfwd
  have hb := copyIfFwd_le x la lo la.length 0 0 w' lo'
    (Nat.zero_le _) (by omega) hread (by simp) hcap hfwd
  have htw : (lo'.take w').length = w' := by
    rw [List.length_take, Nat.min_eq_left (by omega : w' ≤ lo'.length)]
  have hflen : (lo'.take w').length =
      (la.filter (fun y => (y != x))).length := by rw [hpref]
  exact ⟨w', lo', hmem, hpref, by omega, hlen⟩

/-- Stable contract, short leg: a short record fails loud on
    the memory layer. -/
theorem vec_copy_if_contract_short (F : Nat)
    (la lo : List (BitVec 32)) (x : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hmore : lo.length < (la.filter (fun y => (y != x))).length) :
    memEvalProgFunc vecCopyIfProg F vecCopyIfFunc
      [.stdVecVal la, .stdVecVal lo, .i32 x] =
      .error .AssertFail := by
  have hread : ∀ p, p < la.length → ∃ y, la[p]? = some y :=
    fun p hp => ⟨_, List.getElem?_eq_getElem hp⟩
  have hfwd := copyIfFwd_err_of_overflow x la lo hread hmore
  exact memEvalProgFunc_vecCopyIf_err F la lo x hla64 hlo64 hF hread hfwd

/-- Caller-side consequence, proved using only the contract
    plus the `TwoCursor` pack: the recorded prefix has
    exactly the returned length. No evaluator, memory, or
    fuel facts appear — the larger proof plugs the contract
    in and reasons about lists. -/
theorem caller_copyIf_prefix_length (F : Nat)
    (la lo : List (BitVec 32)) (x : BitVec 32)
    (hla64 : la.length < 2 ^ 64) (hlo64 : lo.length < 2 ^ 64)
    (hF : la.length + 1 ≤ F)
    (hcap : (la.filter (fun y => (y != x))).length ≤ lo.length) :
    ∃ (w' : Nat) (lo' : List (BitVec 32)),
      memEvalProgFunc vecCopyIfProg F vecCopyIfFunc
        [.stdVecVal la, .stdVecVal lo, .i32 x] =
        .ok (.u64 (BitVec.ofNat 64 w')) ∧
      (lo'.take w').length = w' := by
  obtain ⟨w', lo', heval, _hpref, hwlen, hlen'⟩ :=
    vec_copy_if_contract F la lo x hla64 hlo64 hF hcap
  refine ⟨w', lo', heval, ?_⟩
  exact take_length_of_le _ _ (by omega)

/-
Circe.Contracts.ListCopy — stable contract for `list_copy`
(deep copy with per-element `malloc`, P1-copy; milestone G,
G4).

The kernel proofs (`Circe.Emit.ListCopy` over the
`Circe.Mem.LinkedList` kit: `Mark` high-water mark +
`BoundedSeg` bundled bound + `CopyInv`) thread fuel,
environments, allocation, and the chase through ~1,700
lines. Callers should not re-thread any of that. This module
is the public surface:

- `list_copy_contract`: on a fueled segment with allocation
  room, the memory run returns a fresh chain holding the
  input payloads in order while the source chain is
  untouched — destination segment, source preservation,
  freshness at/above the entry mark, and source/destination
  disjointness, in one conjunction;
- `caller_copy_head_fresh`: a caller-side consequence proved
  using only the contract plus the kit constructors — on a
  nonempty source the returned head differs from the source
  head (freshness made observable);
- The invariant is `CopyInv` itself, established by
  `copyEntryInv` and maintained by the `listCopyChase_ok`
  step. This is the one place the facade recipe's "ideal
  vocabulary" bends: the copy invariant is irreducibly about
  allocation state (marks, bounds, tails), so the facade
  names the existing invariant instead of restating it, and
  the contract's exit conjunction is the caller vocabulary.

No new pack and no new kernel work: the chase termination is
the existing `listCopyChase_ok`, the exit facts the existing
`listCopyFwd_correct`.
-/
import Circe.Emit.ListCopy.Entry

/-- Stable contract: on a fueled segment with allocation room
    the memory run returns a fresh destination chain with the
    source payloads in order, the source chain preserved, all
    destination cells at/above the entry high-water mark, and
    the two chains disjoint. This is the only theorem callers
    need — it bundles the chase (`listCopyChase_ok`, via
    `listCopyFwd`) with `listCopyFunc_correct`. -/
theorem list_copy_contract (F : Nat) (m : Mem) (π : Layout)
    (hmark : Mark m)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs₀ : List (BitVec 32))
    (hseg : ListSeg m head vs₀) (hlen : vs₀.length ≤ F)
    (hroom0 : m.next + vs₀.length + 1 < 2 ^ 32) :
    ∃ ρ' m' nh', memEvalStmtFuel F listCopyFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m', π), .returned (.ptrVal nh')) ∧
      ListSeg m' nh' vs₀ ∧ ListSeg m' head vs₀ ∧
      (∀ a, SegMem (m := m') nh' a → m.next ≤ a) ∧
      (∀ a, SegMem (m := m') head a →
        SegMem (m := m') nh' a → False) := by
  have hinv := copyEntryInv hmark hex hseg hlen hroom0
  obtain ⟨mC', nhC', tail', prefC', hC, hinv', hpref'⟩ :=
    listCopyChase_ok F m head head none none [] vs₀ hinv
  have hfwd : listCopyFwd F m head = .ok (mC', nhC') := by
    unfold listCopyFwd
    rw [hC]
  obtain ⟨ρ', heval, hdst, hsrc, hfresh, hdisj⟩ :=
    listCopyFunc_correct F m π hmark hex head vs₀ mC' nhC'
      hseg hlen hroom0 hfwd
  exact ⟨ρ', mC', nhC', heval, hdst, hsrc, hfresh, hdisj⟩

/-- Caller-side consequence, proved using only the contract
    plus the kit constructors: on a nonempty source the
    returned head is a fresh address, observably different
    from the source head. No evaluator, fuel, or forward
    facts appear — the larger proof plugs the contract in
    and reasons about segments. -/
theorem caller_copy_head_fresh (F : Nat) (m : Mem) (π : Layout)
    (hmark : Mark m)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (x : BitVec 32) (xs : List (BitVec 32))
    (hseg : ListSeg m head (x :: xs))
    (hlen : (x :: xs).length ≤ F)
    (hroom0 : m.next + (x :: xs).length + 1 < 2 ^ 32) :
    ∃ ρ' m' nh', memEvalStmtFuel F listCopyFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m', π), .returned (.ptrVal nh')) ∧
      nh' ≠ head := by
  obtain ⟨ρ', m', nh', heval, hdst, hsrc, _, hdisj⟩ :=
    list_copy_contract F m π hmark hex head (x :: xs)
      hseg hlen hroom0
  refine ⟨ρ', m', nh', heval, ?_⟩
  cases hdst with
  | cons hD _ =>
    cases hsrc with
    | cons hS _ =>
      intro heq
      have haa := Option.some.inj heq
      subst haa
      exact hdisj _ (SegMem.here hS) (SegMem.here hD)

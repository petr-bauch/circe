/-
Circe.Contracts.ListMiddle — stable contract for `list_middle`
(two-speed middle chase, G6 priced consumer).

The kernel proofs (`Circe.Emit.ListMiddle` over the
`Circe.Mem.LinkedList` kit) thread fuel, two cursors, the
break, and the spine-ratio invariant through ~1,400 lines.
Callers should not re-thread any of that. This module is the
public surface:

- `list_middle_contract`: on a fueled segment the memory run
  returns the middle suffix (`vs.drop (vs.length / 2)`) with
  memory untouched — one theorem, no `Env` threading beyond
  the existential post-environment every statement-level
  entry carries;
- `listMiddleOuterFwd_ok`: the termination helper the kernel
  never packaged (fuel induction on `ListSeg`, mirroring the
  invariant step for step) — the one piece of new kernel work
  here, kept beside its sole consumer;
- `middleChaseInv` / `middleChaseInv_entry`: the slow-cursor
  chase invariant in ideal vocabulary (segment +
  scanned/suffix split + the speed-ratio bound) with
  establishment at the seed (maintenance is the kernel
  two-speed step; the bounds-threaded exit consequence lives
  in the contract, which is the caller vocabulary);
- `caller_middle_empty_none`: a caller-side consequence
  proved using only the contract plus the kit — the empty
  input answers null.

No new pack and no new kit: the chase, the knots, and the
counts all ride `ListSeg`/`chaseN` (the exit arithmetic is
`omega` over `Nat` division, as in the kernel). `Mem`
appears in the statement (segments are memory facts), but no
`Env` plumbing, fuel arithmetic, or forward equations do —
that is the facade boundary for the list family.
-/
import Circe.Emit.ListMiddle

/-- Termination: a fueled two-speed chase over a segment
    always answers, memory untouched. The kernel proves the
    ratio invariant (`..._invariant`) but never this
    existence; the induction mirrors it step for step
    (segment cons walks under `drop`, link roundtrips). -/
theorem listMiddleOuterFwd_ok (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (vs : List (BitVec 32))
    (slow fast : Option Addr) (k : Nat)
    (hlen : (vs.drop k).length ≤ F)
    (hsegS : ListSeg m slow (vs.drop k))
    (hsegF : ListSeg m fast (vs.drop (2 * k)))
    (hkle : k ≤ vs.length) (h2kle : 2 * k ≤ vs.length) :
    ∃ m' slow' fast',
      listMiddleOuterFwd F m slow fast = .ok (m', slow', fast') ∧
      m' = m := by
  induction F generalizing slow fast k with
  | zero =>
    cases fast with
    | none =>
      exact ⟨m, slow, none, by simp [listMiddleOuterFwd], rfl⟩
    | some a =>
      have hlenK : (vs.drop k).length = vs.length - k :=
        List.length_drop
      have hlen0 : vs.length = 0 := by omega
      have hdrop : vs.drop (2 * k) = [] := by
        have h2 : vs.length ≤ 2 * k := by omega
        exact List.drop_eq_nil_of_le h2
      rw [hdrop] at hsegF
      have hcon : (some a : Option Addr) = none :=
        ListSeg_nil_start hsegF
      cases hcon
  | succ F ih =>
    cases fast with
    | none =>
      exact ⟨m, slow, none, by simp [listMiddleOuterFwd], rfl⟩
    | some a =>
      have hlenK : (vs.drop k).length = vs.length - k :=
        List.length_drop
      have hlen2K : (vs.drop (2 * k)).length =
          vs.length - 2 * k := List.length_drop
      obtain ⟨vF, vsF', tF, nF, hnodeF, htF, hconF⟩ :=
        listSeg_some_cons hsegF
      obtain ⟨tF', heqF⟩ := nodeAt_tag hnodeF
      rw [← heqF] at hnodeF
      have hfb : memFind m a = some _ := hnodeF
      have hmem : memLoad m a tF' 1 = .ok _ :=
        nodeLoadNext hnodeF
      cases hW : addrOfWord (linkWord nF) with
      | none =>
        refine ⟨m, slow, some a,
          by simp only [listMiddleOuterFwd, hfb, hmem, hW],
          rfl⟩
      | some f1 =>
        cases hslow : slow with
        | none =>
          rw [hslow] at hsegS
          have hdropK := listSeg_none_suffix hsegS
          have hlenK0 : (vs.drop k).length = 0 := by
            rw [hdropK]; rfl
          have hlen0 : vs.length = 0 := by omega
          rw [hconF] at hlen2K
          simp only [List.length_cons] at hlen2K
          omega
        | some s =>
          rw [hslow] at hsegS
          obtain ⟨vS, vsS', tS, nS, hnodeS, htS, hconS⟩ :=
            listSeg_some_cons hsegS
          obtain ⟨tS', heqS⟩ := nodeAt_tag hnodeS
          rw [← heqS] at hnodeS
          have hfindS : memFind m s = some _ := hnodeS
          have hmemS : memLoad m s tS' 1 = .ok _ :=
            nodeLoadNext hnodeS
          have hdecF : addrOfWord (linkWord nF) = nF :=
            nodeAt_link_roundtrip hnodeF hex (by
              intro c' hc'
              cases hnxt : nF with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htF)
          have hnF : nF = some f1 := by
            rw [← hdecF, hW]
          subst hnF
          have htailF : vsF' = vs.drop (2 * k + 1) := by
            have h := congrArg (List.drop 1) hconF
            rw [List.drop_drop] at h
            simpa using h.symm
          rw [htailF] at htF
          obtain ⟨vF2, vsF2', tF2, nF2, hnodeF2, htF2,
            hconF2⟩ := listSeg_some_cons htF
          obtain ⟨tF2', heqF2⟩ := nodeAt_tag hnodeF2
          rw [← heqF2] at hnodeF2
          have hfindF : memFind m f1 = some _ := hnodeF2
          have hmemF : memLoad m f1 tF2' 1 = .ok _ :=
            nodeLoadNext hnodeF2
          have hdecS : addrOfWord (linkWord nS) = nS :=
            nodeAt_link_roundtrip hnodeS hex (by
              intro c' hc'
              cases hnxt : nS with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htS)
          have htailS : vsS' = vs.drop (k + 1) := by
            have h := congrArg (List.drop 1) hconS
            rw [List.drop_drop] at h
            simpa using h.symm
          have htailF2 : vsF2' = vs.drop (2 * k + 1 + 1) := by
            have h := congrArg (List.drop 1) hconF2
            rw [List.drop_drop] at h
            simpa using h.symm
          have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
          rw [htailS] at htS
          rw [htailF2, ← h2k] at htF2
          have hlenS : (vs.drop (k + 1)).length ≤ F := by
            have hld : (vs.drop (k + 1)).length =
                vs.length - (k + 1) := List.length_drop
            omega
          have hk_len : k < vs.length := by
            rw [hconS] at hlenK
            simp only [List.length_cons] at hlenK
            omega
          have hlen2k1 : (vs.drop (2 * k + 1)).length =
              vs.length - (2 * k + 1) := List.length_drop
          have h2k_len : 2 * k + 2 ≤ vs.length := by
            rw [hconF2] at hlen2k1
            simp only [List.length_cons] at hlen2k1
            omega
          have hdecF2 : addrOfWord (linkWord nF2) = nF2 :=
            nodeAt_link_roundtrip hnodeF2 hex (by
              intro c' hc'
              cases hnxt : nF2 with
              | none => rw [hnxt] at hc'; cases hc'
              | some c'' =>
                cases hc'
                exact ListSeg_head_alloc htF2)
          obtain ⟨m', slow', fast', hfwd, hm'⟩ :=
            ih nS nF2 (k + 1) hlenS htS
              htF2 (by omega) (by omega)
          refine ⟨m', slow', fast', ?_, hm'⟩
          simp only [listMiddleOuterFwd, hfb, hmem, hW,
            hfindS, hmemS, hdecS, hfindF, hmemF, hdecF2]
          exact hfwd

/-- Slow-cursor chase invariant in ideal vocabulary: the
    cursor pins the unscanned suffix, scanned ++ suffix is the
    whole spine, the counter is the scan length, and the fast
    cursor stays within bounds. Maintenance is the two-speed
    step; establishment at the seed is `middleChaseInv_entry`.
    (The two-speed tracking itself lives in the kernel
    invariant; this names the caller-visible half.) -/
def middleChaseInv (m : Mem) (vs : List (BitVec 32))
    (slow : Option Addr) (k : Nat)
    (scanned suf : List (BitVec 32)) : Prop :=
  ListSeg m slow suf ∧ scanned ++ suf = vs ∧ k = scanned.length ∧
    2 * k ≤ vs.length

/-- The seed establishes the invariant: both cursors at the
    head, nothing scanned, counter zero. -/
theorem middleChaseInv_entry (m : Mem) (vs : List (BitVec 32))
    (head : Option Addr) (hseg : ListSeg m head vs) :
    middleChaseInv m vs head 0 [] vs :=
  ⟨hseg, by simp, rfl, by simp⟩

/-- Stable contract: on a fueled segment the memory run
    returns the middle suffix with memory untouched. This is
    the only theorem callers need — it bundles the
    termination helper with the kernel entry contract. -/
theorem list_middle_contract (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs : List (BitVec 32))
    (hseg : ListSeg m head vs) (hlen : vs.length ≤ F) :
    ∃ ρ' slow', memEvalStmtFuel F listMiddleFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m, π), .returned (.ptrVal slow')) ∧
      ListSeg m slow' (vs.drop (vs.length / 2)) := by
  obtain ⟨mC, slowC, fastC, hfwd, hmC⟩ :=
    listMiddleOuterFwd_ok F m hex vs head head 0
      (by simpa using hlen) hseg hseg (Nat.zero_le _)
      (Nat.zero_le _)
  have hfwd' : listMiddleFwd F m head = .ok (mC, slowC) := by
    simp only [listMiddleFwd, hfwd]
  have hseg' := (listMiddleFwd_correct F m hex head vs mC slowC
    hseg hlen hfwd').2
  obtain ⟨ρ', heval, hm', hseg''⟩ :=
    listMiddleFunc_correct F m π hex head vs mC slowC hseg hlen
      hfwd'
  rw [hmC] at heval
  exact ⟨ρ', slowC, heval, hseg'⟩

/-- Caller-side consequence, proved using only the contract
    plus the kit: the empty input answers null. -/
theorem caller_middle_empty_none (F : Nat) (π : Layout)
    (hex : ∀ x, (memFind emptyMem x).isSome = true →
      x + 1 < 2 ^ 32) :
    ∃ ρ', memEvalStmtFuel F listMiddleFunc.body
      [("head", .ptrVal none)] emptyMem π =
      .ok ((ρ', emptyMem, π), .returned (.ptrVal none)) := by
  have hseg : ListSeg emptyMem none [] := .nil
  have hlen : ([] : List (BitVec 32)).length ≤ F := Nat.zero_le _
  obtain ⟨ρ', slow', heval, hseg'⟩ :=
    list_middle_contract F emptyMem π hex none [] hseg hlen
  have hnil : slow' = none := ListSeg_nil_start hseg'
  rw [hnil] at heval
  exact ⟨ρ', heval⟩

/-
Circe.Contracts.ListLength — stable contract for `list_length`
(read-only traversal, L-ptr2; milestone G, G4).

The kernel proofs (`Circe.Emit.ListLength` over the
`Circe.Mem.LinkedList` kit) thread fuel, environments, and
the chase through ~1,700 lines. Callers should not re-thread
any of that. This module is the public surface:

- `list_length_contract`: on a fueled segment the memory run
  returns the chained count and leaves memory untouched — one
  theorem, no `Env` threading in the statement beyond the
  existential post-environment every statement-level entry
  carries;
- `listLengthOuterFwd_ok`: the termination helper the kernel
  never packaged (fuel induction on `ListSeg`, mirroring
  `listLengthOuterFwd_invariant` step for step) — the one
  piece of new kernel work in G4, kept here beside its sole
  consumer;
- `lengthChaseInv` / `lengthChaseInv_entry` /
  `lengthChaseInv_exit`: the chase invariant in ideal
  vocabulary (segment + scanned/suffix split + counter) with
  establishment at the seed and the exit consequence playing
  the caller-demo role (at `none` the scanned prefix is the
  whole spine, so the count is the spine length).

`Mem` appears in the statement (segments are memory facts),
but no `Env` plumbing, fuel arithmetic, or forward equations
do — that is the facade boundary for the list family.
-/
import Circe.Emit.ListLength

/-- Termination: a fueled segment always chases to `ok`,
    memory untouched, counter advanced by the suffix length.
    The kernel proves the invariant (`..._invariant`) but
    never this existence; the induction mirrors it step for
    step (`nodeAt_parts`, `listSegVals`, `nodeAt_tag`,
    `nodeLoadNext`, `nodeAt_link_roundtrip`). -/
theorem listLengthOuterFwd_ok (F : Nat) (m : Mem)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (cur : Option Addr) (vs : List (BitVec 32)) (n : Nat)
    (hseg : ListSeg m cur vs) (hlen : vs.length ≤ F) :
    ∃ m' n', listLengthOuterFwd F m cur n = .ok (m', n') ∧
      m' = m ∧ n' = n + vs.length := by
  induction F generalizing cur vs n with
  | zero =>
    cases cur with
    | none =>
      cases hseg with
      | nil => exact ⟨m, n, by simp [listLengthOuterFwd], rfl, by simp⟩
    | some a =>
      have hempty : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hempty
      have hcon : (some a : Option Addr) = none :=
        ListSeg_nil_start hseg
      cases hcon
  | succ F ih =>
    cases cur with
    | none =>
      cases hseg with
      | nil => exact ⟨m, n, by simp [listLengthOuterFwd], rfl, by simp⟩
    | some a =>
      cases hseg with
      | cons hnode t2 =>
        obtain ⟨v', nxt, rfl, rfl⟩ := nodeAt_parts hnode
        obtain ⟨vs', rfl⟩ := listSegVals t2
        obtain ⟨t', heq⟩ := nodeAt_tag hnode
        rw [← heq] at hnode
        have hfb : memFind m a = some _ := hnode
        have hmem : memLoad m a t' 1 = .ok _ := nodeLoadNext hnode
        have hdec : addrOfWord (linkWord nxt) = nxt :=
          nodeAt_link_roundtrip hnode hex (by
            intro c' hc'
            cases hnxt : nxt with
            | none => rw [hnxt] at hc'; cases hc'
            | some c'' =>
              cases hc'
              exact ListSeg_head_alloc t2)
        have hlen' : vs'.length ≤ F := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨m', n', hfwd, hm', hn'⟩ :=
          ih nxt vs' (n + 1) t2 hlen'
        refine ⟨m', n', ?_, hm', ?_⟩
        · simp only [listLengthOuterFwd, hfb, hmem, hdec]
          exact hfwd
        · rw [hn']
          simp only [List.length_cons]
          omega

/-- Chase invariant in ideal vocabulary: the cursor still
    pins the unscanned suffix, scanned ++ suffix is the whole
    spine, and the counter is the scanned length. Maintenance
    is the outer-forward step (`listLengthOuterFwd_invariant`
    consequence); establishment is `lengthChaseInv_entry`. -/
def lengthChaseInv (m : Mem) (vs : List (BitVec 32))
    (cur : Option Addr) (n : Nat)
    (scanned suf : List (BitVec 32)) : Prop :=
  ListSeg m cur suf ∧ scanned ++ suf = vs ∧ n = scanned.length

/-- The seed establishes the invariant: cursor at the head,
    nothing scanned, counter zero. -/
theorem lengthChaseInv_entry (m : Mem) (vs : List (BitVec 32))
    (head : Option Addr) (hseg : ListSeg m head vs) :
    lengthChaseInv m vs head 0 [] vs :=
  ⟨hseg, by simp, rfl⟩

/-- Exit consequence (the caller-demo role for the list
    family): at `none` the suffix is empty, so the scanned
    prefix is the whole spine and the counter is its
    length. -/
theorem lengthChaseInv_exit (m : Mem) (vs : List (BitVec 32))
    (n : Nat) (scanned : List (BitVec 32))
    (hinv : lengthChaseInv m vs none n scanned []) :
    scanned = vs ∧ n = vs.length := by
  obtain ⟨hseg, hcat, hn⟩ := hinv
  have _ := ListSeg_nil_start hseg
  simp only [List.append_nil] at hcat
  exact ⟨hcat, by rw [hn, hcat]⟩

/-- Stable contract: on a fueled segment the memory run
    returns the chained count and leaves memory untouched.
    This is the only theorem callers need — it bundles the
    termination helper with `listLengthFunc_correct`. -/
theorem list_length_contract (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (vs : List (BitVec 32))
    (hseg : ListSeg m head vs) (hlen : vs.length ≤ F) :
    ∃ ρ', memEvalStmtFuel F listLengthFunc.body
      [("head", .ptrVal head)] m π =
      .ok ((ρ', m, π), .returned (.u64 (BitVec.ofNat 64 vs.length))) := by
  obtain ⟨m', n', hfwd, hm', hn'⟩ :=
    listLengthOuterFwd_ok F m hex head vs 0 hseg hlen
  have hfwd' : listLengthFwd F m head = .ok (m, vs.length) := by
    simp only [listLengthFwd]
    rw [hm', hn', Nat.zero_add] at hfwd
    exact hfwd
  obtain ⟨ρ', heval, -, -⟩ :=
    listLengthFunc_correct F m π hex head vs m vs.length hseg hlen hfwd'
  exact ⟨ρ', heval⟩

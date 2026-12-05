/-
Circe.Contracts.ListFind — stable contract for `list_find`
(first-match query, P1-find; milestone G, G4).

The kernel proofs (`Circe.Emit.ListFind` over the
`Circe.Mem.LinkedList` kit) thread fuel, environments, and
the chase through ~600 lines. Callers should not re-thread
any of that. This module is the public surface:

- `list_find_contract`: on a fueled segment the memory run
  returns the hit address (with its payload fact) or null
  (with the absence fact) — one theorem, no `Env` threading
  beyond the existential post-environment every
  statement-level entry carries;
- `findChaseInv` / `findChaseInv_entry` / `findChaseInv_exit`:
  the chase invariant in ideal vocabulary (segment +
  scanned/suffix split + needle absent from the scan) with
  establishment at the seed and the exit consequence playing
  the caller-demo role (at `none` the scan is the whole
  spine, so the needle is absent from it).

No new kernel work: the chase termination is the existing
`listFindChase_ok`, maintenance is the `listFindFwd_correct`
induction. `Mem` appears in the statement (segments are
memory facts); no `Env` plumbing, fuel arithmetic, or forward
equations do.
-/
import Circe.Emit.ListFind

/-- Chase invariant in ideal vocabulary: the cursor still pins
    the unscanned suffix, scanned ++ suffix is the whole
    spine, and the needle is absent from the scan.
    Maintenance is the find-chase step (`listFindFwd_correct`
    induction); establishment is `findChaseInv_entry`. -/
def findChaseInv (m : Mem) (vs : List (BitVec 32))
    (cur : Option Addr) (v : BitVec 32)
    (scanned suf : List (BitVec 32)) : Prop :=
  ListSeg m cur suf ∧ scanned ++ suf = vs ∧ v ∉ scanned

/-- The seed establishes the invariant: cursor at the head,
    nothing scanned, absence vacuous. -/
theorem findChaseInv_entry (m : Mem) (vs : List (BitVec 32))
    (head : Option Addr) (v : BitVec 32)
    (hseg : ListSeg m head vs) :
    findChaseInv m vs head v [] vs :=
  ⟨hseg, by simp, by simp⟩

/-- Exit consequence (the caller-demo role for the list
    family): at `none` the suffix is empty, so the scan is
    the whole spine and the needle is absent from it. -/
theorem findChaseInv_exit (m : Mem) (vs : List (BitVec 32))
    (v : BitVec 32) (scanned : List (BitVec 32))
    (hinv : findChaseInv m vs none v scanned []) :
    scanned = vs ∧ v ∉ vs := by
  obtain ⟨hseg, hcat, habs⟩ := hinv
  have _ := ListSeg_nil_start hseg
  simp only [List.append_nil] at hcat
  exact ⟨hcat, by rw [← hcat]; exact habs⟩

/-- Stable contract: on a fueled segment the memory run
    returns the first hit (with its payload pinned to a live
    node) or null (with needle-absence over the spine). This
    is the only theorem callers need — it bundles the chase
    termination (`listFindChase_ok`, via `listFindFwd`) with
    `listFindFunc_correct`. -/
theorem list_find_contract (F : Nat) (m : Mem) (π : Layout)
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (head : Option Addr) (v : BitVec 32) (vs : List (BitVec 32))
    (hseg : ListSeg m head vs) (hlen : vs.length ≤ F) :
    ∃ ρ' hd', memEvalStmtFuel F listFindFunc.body
      [("head", .ptrVal head), ("val", .i32 v)] m π =
      .ok ((ρ', m, π), .returned (.ptrVal hd')) ∧
      (∀ c, hd' = some c → ∃ t n, nodeAt m c t v n) ∧
      (hd' = none → v ∉ vs) := by
  obtain ⟨hd', hC⟩ := listFindChase_ok F m hex v head vs hseg hlen
  have hfwd : listFindFwd F m head v = .ok hd' := by
    simp only [listFindFwd]
    exact hC
  obtain ⟨ρ', heval, hhit, hmiss⟩ :=
    listFindFunc_correct F m π hex head v vs hd' hseg hlen hfwd
  exact ⟨ρ', hd', heval, hhit, hmiss⟩

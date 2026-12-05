/-
Circe.CondFrame — F2 native conditional-framing spike (report-only).

Proves the `alias_cond` disjunctive post natively over `Mem`, reusing
`memFind_memStore_other` per arm, and measures the manual-frame
burden (the plan's MoSeL question). NOT wired to `validate`/`Emit`:
no `Func` is produced, no text is consumed — the F0 addresses and
the branch enter as hypotheses (see `condPost_disjoint` /
`condPost_aliased`). G3 promotes the S0 open contract here
(`condExec` + inversions below): the `Mem` program transfer runs
its closure step against, fed by the S1 `mstore` equations and the
S2 pin facts. The F0 addresses and the branch still enter as
hypotheses — the gate supplies them (S3 verdict branch).

Why not full admission (see `docs/ROADMAP.md` F2 report): (B1) a
triple output `(r, p', q')` is inexpressible — `pmk` builds exactly
a two-field `Point` `structVal` (anything else is `AssertFail`) and
no other struct-building expression exists; (B2) scalar writes
cannot land in `Mem` — no `CStmt` stores scalar blocks (`.vset` is
vector-only, `.assign` is env-only), so a single-output `Func` with
a `Mem`-writing transfer is equally inexpressible. The single-output
read projection (`r = c ? p : q`, choose-shaped) is NOT admitted:
it would silently drop the writes.

Imported by `Test/Driver.lean` for build coverage only (no suite
row — report-only spike). The cell-assertion kit formerly
defined here now lives in `Circe.Mem.Agree` (H1 promotion);
this file consumes it via `import Circe.Mem`.
-/
import Circe.Mem

/- The cell-assertion kit (`cellAt`/`cellsAt`, store/read-back
   lemmas, array-prefix trio) now lives in `Circe.Mem.Agree`
   (promoted from this spike: admitted gallery proofs and
   `htriple_mstore_frame` stand on it). This file keeps the
   report-only `condExec` program that consumes it. -/

/-- Disjoint case (`b ≠ a`, e.g. distinct caller addresses): each arm
    writes its own cell (read back above) and frames the other
    (`memFind_memStore_other`). This is the disjunctive post: both
    arms verified, footprints caller-dependent through `a`/`b`. -/
theorem condPost_disjoint (m m₁ m₂ : Mem) (a b t₁ t₂ : Nat)
    (p q : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (h1 : memStore m a t₁ 0 11 = .ok m₁)
    (h2 : memStore m b t₂ 0 22 = .ok m₂) :
    (cellAt m₁ a t₁ 11 ∧ cellAt m₁ b t₂ q) ∧
    (cellAt m₂ b t₂ 22 ∧ cellAt m₂ a t₁ p) := by
  refine ⟨⟨memFind_cell_store _ _ _ _ _ hp _ h1, ?_⟩,
    ⟨memFind_cell_store _ _ _ _ _ hq _ h2, ?_⟩⟩
  · unfold cellAt
    rw [memFind_memStore_other m m₁ a b t₁ 0 11 h1 hne]
    exact hq
  · unfold cellAt
    rw [memFind_memStore_other m m₂ b a t₂ 0 22 h2 (Ne.symm hne)]
    exact hp

/-- Aliased case (`a = b`, e.g. the caller passes the same variable
    twice): one cell, branch-exclusive sequential update — sound with
    no framing at all. This is the case the `unknown` verdict must
    also cover, and the one a star-conjunction would conflate. -/
theorem condPost_aliased (m m₁ m₂ : Mem) (a t : Nat) (p : BitVec 32)
    (hp : cellAt m a t p)
    (h1 : memStore m a t 0 11 = .ok m₁)
    (h2 : memStore m a t 0 22 = .ok m₂) :
    cellAt m₁ a t 11 ∧ cellAt m₂ a t 22 :=
  ⟨memFind_cell_store _ _ _ _ _ hp _ h1,
   memFind_cell_store _ _ _ _ _ hp _ h2⟩

/-! ## G3 open contract (S0 spike promoted, S3).

A `Mem` program mirroring the cond body (`if (c) *p += 1; *q += 2`)
with the cells addressed by hypotheses. `q` is re-read after the
branch store, so an aliased caller observes `p`'s write — the
phenomenon no pure `(p,q,c)→(p′,q′)` function captures (G2).
Both verdicts invert program equations back to per-cell posts
(`condExec_invert_disjoint` / `condExec_invert_aliased`, the
closure step transfer runs); the executable prototype smoked all
six legs (disjoint add, aliased double-add, overflow errors under
`c=true`, masks under `c=false`).
-/


def loadCell (m : Mem) (a t : Nat) : Except Panic (BitVec 32) :=
  match memFind m a with
  | some ⟨t', true, [v]⟩ => if t' == t then .ok v else .error .AssertFail
  | _ => .error .AssertFail

theorem loadCell_cell (m : Mem) (a t : Nat) (v : BitVec 32)
    (h : cellAt m a t v) : loadCell m a t = .ok v := by
  unfold loadCell cellAt at *
  rw [h]
  simp

/-- Mem program mirroring `alias_cond` (`if (c) *p += 1; *q += 2`)
    with the cells addressed by hypotheses. `q` is re-read after
    the branch store, so an aliased caller observes `p`'s write. -/
def condExec (m : Mem) (a b t₁ t₂ : Nat) (c : Bool) :
    Except Panic Mem := do
  let p ← loadCell m a t₁
  match c with
  | true =>
    let pa ← checkedAddI32 p 1
    let m₁ ← memStore m a t₁ 0 pa
    let q ← loadCell m₁ b t₂
    let qb ← checkedAddI32 q 2
    memStore m₁ b t₂ 0 qb
  | false =>
    let q ← loadCell m b t₂
    let qb ← checkedAddI32 q 2
    memStore m b t₂ 0 qb

theorem loadCell_frame (m m₁ : Mem) (a b t t₂ : Nat) (q v : BitVec 32)
    (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (h : memStore m a t 0 v = .ok m₁) :
    loadCell m₁ b t₂ = .ok q := by
  unfold loadCell cellAt at *
  rw [memFind_memStore_other m m₁ a b t 0 v h hne]
  rw [hq]
  simp

/-- Invert a successful cell load back to the `cellAt` fact. -/
theorem cellAt_of_loadCell (m : Mem) (a t : Nat) (q : BitVec 32)
    (h : loadCell m a t = .ok q) : cellAt m a t q := by
  unfold loadCell at h
  cases hm : memFind m a with
  | none => simp [hm] at h
  | some b =>
    cases b with
    | mk tag live data =>
      cases live with
      | false => simp [hm] at h
      | true =>
        cases data with
        | nil => simp [hm] at h
        | cons v rest =>
          cases rest with
          | nil =>
            cases heq : (tag == t) with
            | false => simp [hm, heq] at h
            | true =>
              simp [hm, heq] at h
              unfold cellAt
              rw [hm]
              simp_all
          | cons _ _ => simp [hm] at h

/-- Disjoint taken-branch: `q` re-read frames across `p`'s store,
    both writes land, the other cell frames. -/
theorem condExec_disjoint_true (m m₁ m' : Mem) (a b t₁ t₂ : Nat)
    (p q pa qb : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (hs1 : memStore m a t₁ 0 pa = .ok m₁)
    (hq1 : loadCell m₁ b t₂ = .ok q)
    (hs2 : memStore m₁ b t₂ 0 qb = .ok m') :
    cellAt m' a t₁ pa ∧ cellAt m' b t₂ qb := by
  have hcell : cellAt m₁ a t₁ pa :=
    memFind_cell_store m a t₁ p pa hp m₁ hs1
  have hqcell : cellAt m₁ b t₂ q := cellAt_of_loadCell _ _ _ _ hq1
  refine ⟨?_, memFind_cell_store m₁ b t₂ q qb hqcell m' hs2⟩
  unfold cellAt
  rw [memFind_memStore_other m₁ m' b a t₂ 0 qb hs2 (Ne.symm hne)]
  exact hcell

/-- Aliased taken-branch: one cell, the re-read observes `p`'s
    write (`q = pa`), the second store wins. -/
theorem condExec_aliased_true (m m₁ m' : Mem) (a b t₁ t₂ : Nat)
    (p q pa qb : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hs1 : memStore m a t₁ 0 pa = .ok m₁)
    (hq1 : loadCell m₁ b t₂ = .ok q)
    (hs2 : memStore m₁ b t₂ 0 qb = .ok m') :
    cellAt m' a t₁ qb := by
  rw [heq] at hq hq1 hs2
  have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
    have h1 := hp
    have h2 := hq
    unfold cellAt at h1 h2
    rw [h1] at h2
    exact (Option.some_inj.mp h2)
  cases hsame
  exact memFind_cell_store m₁ a t₁ _ qb
    (cellAt_of_loadCell _ _ _ _ hq1) m' hs2

/-- Capstone (disjoint): a `condExec` program equation inverts into
    per-cell post facts — the closure step transfer would run. The
    disequality is the gate-supplied `OracleNoalias` fact. -/
theorem condExec_invert_disjoint (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' : Mem) (heq : condExec m a b t₁ t₂ true = .ok m') :
    cellAt m' a t₁ r₁ ∧ cellAt m' b t₂ r₂ := by
  unfold condExec at heq
  rw [loadCell_cell m a t₁ p hp] at heq
  simp only [Bind.bind, Except.bind] at heq
  rw [hp1] at heq
  simp only [Bind.bind, Except.bind] at heq
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heq
  | ok m₁ =>
    rw [hsto] at heq
    simp only [Bind.bind, Except.bind] at heq
    have hq1 : loadCell m₁ b t₂ = .ok q :=
      loadCell_frame m m₁ a b t₁ t₂ q r₁ hq hne hsto
    rw [hq1] at heq
    simp only [Bind.bind, Except.bind] at heq
    rw [hq2] at heq
    simp only [Bind.bind, Except.bind] at heq
    exact condExec_disjoint_true m m₁ m' a b t₁ t₂ p q r₁ r₂
      hp hq hne hsto hq1 heq

/-- Capstone (aliased): the re-read observes `p`'s write, so the
    second addition runs on the stored value, not the stale `q` —
    transfer evaluates it in order (`hpa2`). The shared address
    identifies the tags first (`hsame`), then the second store wins. -/
theorem condExec_invert_aliased (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m' : Mem) (heqE : condExec m a b t₁ t₂ true = .ok m') :
    cellAt m' a t₁ r₂ := by
  unfold condExec at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hcell : cellAt m₁ a t₁ r₁ :=
      memFind_cell_store m a t₁ p r₁ hp m₁ hsto
    have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
      have h1 := hp
      have h2 := hq
      unfold cellAt at h1 h2
      rw [heq] at h2
      rw [h1] at h2
      exact (Option.some_inj.mp h2)
    cases hsame
    have hq1 : loadCell m₁ b t₁ = .ok r₁ := by
      rw [heq]
      exact loadCell_cell m₁ a t₁ r₁ hcell
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hpa2] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [heq] at heqE
    exact memFind_cell_store m₁ a t₁ r₁ r₂ hcell m' heqE

/-! ## Two conditional writers (`alias_cond2`): native attempt.

The second writer is conditional too, so the frame after the first
store ("`q` untouched") is invalid exactly when the pair aliases
*and* the `d` arm fires — a c × d × alias interaction where
`alias_cond` had a single conditional arm. The checkpoint below
runs the native path first (policy: native before Iris); the two
`condPost` facts compose only existing lemmas, and the two TT
inversions are the legs where framing actually bites. -/

/-- Mem program mirroring `alias_cond2` (`if (c) *p += 1;
    if (d) *q += 2`), with both branch flags as data. -/
def condExec2 (m : Mem) (a b t₁ t₂ : Nat) (c d : Bool) :
    Except Panic Mem := do
  let p ← loadCell m a t₁
  match c with
  | true =>
    let pa ← checkedAddI32 p 1
    let m₁ ← memStore m a t₁ 0 pa
    let q ← loadCell m₁ b t₂
    match d with
    | true =>
      let qb ← checkedAddI32 q 2
      memStore m₁ b t₂ 0 qb
    | false => pure m₁
  | false =>
    let q ← loadCell m b t₂
    match d with
    | true =>
      let qb ← checkedAddI32 q 2
      memStore m b t₂ 0 qb
    | false => pure m

/-- Native frame fact, disjoint pair, both arms fired: the existing
    `loadCell_frame` + `condExec_disjoint_true` kit composes
    unchanged — the second conditional store is just another framed
    `memStore` once its re-read is pinned. -/
theorem condPost_aliasCond2_disjoint (m m₁ m₂ : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (h1 : memStore m a t₁ 0 r₁ = .ok m₁)
    (h2 : memStore m₁ b t₂ 0 r₂ = .ok m₂) :
    (cellAt m₁ a t₁ r₁ ∧ cellAt m₁ b t₂ q) ∧
    (cellAt m₂ a t₁ r₁ ∧ cellAt m₂ b t₂ r₂) := by
  have hq1 : loadCell m₁ b t₂ = .ok q :=
    loadCell_frame m m₁ a b t₁ t₂ q r₁ hq hne h1
  exact ⟨⟨memFind_cell_store m a t₁ p r₁ hp m₁ h1,
    cellAt_of_loadCell _ _ _ _ hq1⟩,
    condExec_disjoint_true m m₁ m₂ a b t₁ t₂ p q r₁ r₂
      hp hq hne h1 hq1 h2⟩

/-- Native frame fact, disjoint pair, only the first arm fired: the
    first component of `condPost_aliasCond2_disjoint`, standalone (no
    second store to discharge). -/
theorem condPost_aliasCond2_disjoint_TF (m m₁ : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (h1 : memStore m a t₁ 0 r₁ = .ok m₁) :
    cellAt m₁ a t₁ r₁ ∧ cellAt m₁ b t₂ q :=
  ⟨memFind_cell_store m a t₁ p r₁ hp m₁ h1,
   cellAt_of_loadCell _ _ _ _
    (loadCell_frame m m₁ a b t₁ t₂ q r₁ hq hne h1)⟩

/-- Native frame fact, disjoint pair, only the second arm fired: the
    mirror image — the first cell frames over a store at `b`. -/
theorem condPost_aliasCond2_disjoint_FT (m m₂ : Mem) (a b t₁ t₂ : Nat)
    (p q r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (h2 : memStore m b t₂ 0 r₂ = .ok m₂) :
    cellAt m₂ a t₁ p ∧ cellAt m₂ b t₂ r₂ :=
  ⟨cellAt_of_loadCell _ _ _ _
     (loadCell_frame m m₂ b a t₂ t₁ p r₂ hp (Ne.symm hne) h2),
   memFind_cell_store m b t₂ q r₂ hq m₂ h2⟩

/-- Native frame fact, aliased pair, both arms fired: read-back only,
    no framing involved. -/
theorem condPost_aliasCond2_aliased (m m₁ m₂ : Mem) (a t : Nat)
    (p r₁ r₂ : BitVec 32)
    (hp : cellAt m a t p)
    (h1 : memStore m a t 0 r₁ = .ok m₁)
    (h2 : memStore m₁ a t 0 r₂ = .ok m₂) :
    cellAt m₁ a t r₁ ∧ cellAt m₂ a t r₂ :=
  ⟨memFind_cell_store m a t p r₁ hp m₁ h1,
   memFind_cell_store m₁ a t r₁ r₂
     (memFind_cell_store m a t p r₁ hp m₁ h1) m₂ h2⟩

/-- Checkpoint inversion (disjoint, both arms fired): program
    equation back to per-cell posts, through the native frame fact
    only — no Iris premises. -/
theorem condExec2_invert_disjoint_TT (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' : Mem) (heqE : condExec2 m a b t₁ t₂ true true = .ok m') :
    cellAt m' a t₁ r₁ ∧ cellAt m' b t₂ r₂ := by
  unfold condExec2 at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hq1 : loadCell m₁ b t₂ = .ok q :=
      loadCell_frame m m₁ a b t₁ t₂ q r₁ hq hne hsto
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hq2] at heqE
    dsimp only at heqE
    cases hsto2 : memStore m₁ b t₂ 0 r₂ with
    | error e => simp [hsto2] at heqE
    | ok m₂ =>
      rw [hsto2] at heqE
      have hmm : m₂ = m' := by injection heqE
      subst hmm
      exact (condPost_aliasCond2_disjoint m m₁ m₂ a b t₁ t₂ p q
        r₁ r₂ hp hq hne hsto hsto2).2

/-- Checkpoint inversion (aliased, both arms fired): the re-read
    observes the first write (`q` position reads `r₁`), the second
    store wins — natively, via read-back. -/
theorem condExec2_invert_aliased_TT (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m' : Mem) (heqE : condExec2 m a b t₁ t₂ true true = .ok m') :
    cellAt m' a t₁ r₂ := by
  unfold condExec2 at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hcell : cellAt m₁ a t₁ r₁ :=
      memFind_cell_store m a t₁ p r₁ hp m₁ hsto
    have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
      have h1 := hp
      have h2 := hq
      unfold cellAt at h1 h2
      rw [heq] at h2
      rw [h1] at h2
      exact (Option.some_inj.mp h2)
    cases hsame
    have hq1 : loadCell m₁ b t₁ = .ok r₁ := by
      rw [heq]
      exact loadCell_cell m₁ a t₁ r₁ hcell
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hpa2] at heqE
    dsimp only at heqE
    rw [heq] at heqE
    exact memFind_cell_store m₁ a t₁ r₁ r₂ hcell m' heqE

/-! ## Two unconditional writers (`alias_both`, U1): the missing guard
    combination.

Beside `alias_cond` (second arm unconditional) and `alias_cond2`
(two conditional arms): both arms always fire, so the `q` re-read
after the first store observes `p`'s write exactly when the pair
aliases. The kit composes unchanged — no new `Mem` lemmas were
needed (the G6-middle precedent): the disjoint inversion frames
via `loadCell_frame`, the aliased inversion reads back. -/

/-- Mem program mirroring `alias_both` (`*p += 1; *q += 2`), both
    stores unconditional, with the cells addressed by hypotheses. -/
def condExecBoth (m : Mem) (a b t₁ t₂ : Nat) :
    Except Panic Mem := do
  let p ← loadCell m a t₁
  let pa ← checkedAddI32 p 1
  let m₁ ← memStore m a t₁ 0 pa
  let q ← loadCell m₁ b t₂
  let qb ← checkedAddI32 q 2
  memStore m₁ b t₂ 0 qb

/-- Inversion (disjoint): both stores land, the re-read frames
    across the first store — the same `loadCell_frame` +
    `condExec_disjoint_true` composition as the conditional pair,
    with no branch equations to discharge. -/
theorem condExecBoth_invert_disjoint (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (hne : b ≠ a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (m' : Mem) (heqE : condExecBoth m a b t₁ t₂ = .ok m') :
    cellAt m' a t₁ r₁ ∧ cellAt m' b t₂ r₂ := by
  unfold condExecBoth at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hq1 : loadCell m₁ b t₂ = .ok q :=
      loadCell_frame m m₁ a b t₁ t₂ q r₁ hq hne hsto
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hq2] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    exact condExec_disjoint_true m m₁ m' a b t₁ t₂ p q r₁ r₂
      hp hq hne hsto hq1 heqE

/-- Inversion (aliased): the re-read observes the first write, so
    the second addition runs on the stored value and the second
    store wins — via `condExec_aliased_true`. -/
theorem condExecBoth_invert_aliased (m : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q) (heq : b = a)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (m' : Mem) (heqE : condExecBoth m a b t₁ t₂ = .ok m') :
    cellAt m' a t₁ r₂ := by
  unfold condExecBoth at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 r₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hcell : cellAt m₁ a t₁ r₁ :=
      memFind_cell_store m a t₁ p r₁ hp m₁ hsto
    have hsame : (⟨t₁, true, [p]⟩ : Block) = ⟨t₂, true, [q]⟩ := by
      have h1 := hp
      have h2 := hq
      unfold cellAt at h1 h2
      rw [heq] at h2
      rw [h1] at h2
      exact (Option.some_inj.mp h2)
    cases hsame
    have hq1 : loadCell m₁ b t₁ = .ok r₁ := by
      rw [heq]
      exact loadCell_cell m₁ a t₁ r₁ hcell
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hpa2] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [heq] at heqE
    exact memFind_cell_store m₁ a t₁ r₁ r₂ hcell m' heqE

/-! ## Three unconditional writers (U2 escalation probe): native
    attempt first, per pillar-4 policy.

Three may-alias cells (`*p += 1; *q += 2; *r += 3`) stress the
framing combinatorics the two-writer kit never exercises: two
intermediate frames per leg, and a pairwise case split
(all-distinct / one pair / all-equal) at the gate. The probe below
runs the native path — read-backs plus `memFind_memStore_other`
frames, no Iris premises. Verdict: NO ESCALATION (both inversions
below close natively; `store_frame_cellAtI` non-firing, recorded
per policy, not forced). -/

/-- Native frame fact, all-distinct triple: each store lands, the
    other two cells frame across it. -/
theorem condPost_both3_disjoint (m m₁ m₂ m₃ : Mem)
    (a b c t₁ t₂ t₃ : Nat)
    (p q r s₁ s₂ s₃ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q)
    (hr : cellAt m c t₃ r)
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b)
    (h1 : memStore m a t₁ 0 s₁ = .ok m₁)
    (h2 : memStore m₁ b t₂ 0 s₂ = .ok m₂)
    (h3 : memStore m₂ c t₃ 0 s₃ = .ok m₃) :
    cellAt m₃ a t₁ s₁ ∧ cellAt m₃ b t₂ s₂ ∧
      cellAt m₃ c t₃ s₃ := by
  have ha1 : cellAt m₁ a t₁ s₁ :=
    memFind_cell_store m a t₁ p s₁ hp m₁ h1
  have hb0 : cellAt m₁ b t₂ q := by
    unfold cellAt
    rw [memFind_memStore_other m m₁ a b t₁ 0 s₁ h1 hab]
    exact hq
  have hc0 : cellAt m₁ c t₃ r := by
    unfold cellAt
    rw [memFind_memStore_other m m₁ a c t₁ 0 s₁ h1 hac]
    exact hr
  have hb2 : cellAt m₂ b t₂ s₂ :=
    memFind_cell_store m₁ b t₂ q s₂ hb0 m₂ h2
  have ha2 : cellAt m₂ a t₁ s₁ := by
    unfold cellAt
    rw [memFind_memStore_other m₁ m₂ b a t₂ 0 s₂ h2
      (Ne.symm hab)]
    exact ha1
  have hc2 : cellAt m₂ c t₃ r := by
    unfold cellAt
    rw [memFind_memStore_other m₁ m₂ b c t₂ 0 s₂ h2 hbc]
    exact hc0
  refine ⟨?_, ?_, memFind_cell_store m₂ c t₃ r s₃ hc2 m₃ h3⟩
  · unfold cellAt
    rw [memFind_memStore_other m₂ m₃ c a t₃ 0 s₃ h3
      (Ne.symm hac)]
    exact ha2
  · unfold cellAt
    rw [memFind_memStore_other m₂ m₃ c b t₃ 0 s₃ h3
      (Ne.symm hbc)]
    exact hb2

/-- Native frame fact, fully-aliased triple: one cell, sequential
    read-backs, no framing involved. -/
theorem condPost_both3_aliased (m m₁ m₂ m₃ : Mem) (a t : Nat)
    (p s₁ s₂ s₃ : BitVec 32)
    (hp : cellAt m a t p)
    (h1 : memStore m a t 0 s₁ = .ok m₁)
    (h2 : memStore m₁ a t 0 s₂ = .ok m₂)
    (h3 : memStore m₂ a t 0 s₃ = .ok m₃) :
    cellAt m₁ a t s₁ ∧ cellAt m₂ a t s₂ ∧
      cellAt m₃ a t s₃ :=
  ⟨memFind_cell_store m a t p s₁ hp m₁ h1,
   memFind_cell_store m₁ a t s₁ s₂
     (memFind_cell_store m a t p s₁ hp m₁ h1) m₂ h2,
   memFind_cell_store m₂ a t s₂ s₃
     (memFind_cell_store m₁ a t s₁ s₂
       (memFind_cell_store m a t p s₁ hp m₁ h1) m₂ h2) m₃ h3⟩

/-- Mem program mirroring three unconditional writes
    (`*p += 1; *q += 2; *r += 3`). -/
def condExec3 (m : Mem) (a b c t₁ t₂ t₃ : Nat) :
    Except Panic Mem := do
  let p ← loadCell m a t₁
  let pa ← checkedAddI32 p 1
  let m₁ ← memStore m a t₁ 0 pa
  let q ← loadCell m₁ b t₂
  let qb ← checkedAddI32 q 2
  let m₂ ← memStore m₁ b t₂ 0 qb
  let r ← loadCell m₂ c t₃
  let rc ← checkedAddI32 r 3
  memStore m₂ c t₃ 0 rc

/-- Checkpoint inversion (all-distinct): program equation back to
    per-cell posts, through the native frame fact only. -/
theorem condExec3_invert_disjoint (m : Mem) (a b c t₁ t₂ t₃ : Nat)
    (p q r s₁ s₂ s₃ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q)
    (hr : cellAt m c t₃ r)
    (hab : b ≠ a) (hac : c ≠ a) (hbc : c ≠ b)
    (hp1 : checkedAddI32 p 1 = .ok s₁)
    (hq2 : checkedAddI32 q 2 = .ok s₂)
    (hr3 : checkedAddI32 r 3 = .ok s₃)
    (m' : Mem) (heqE : condExec3 m a b c t₁ t₂ t₃ = .ok m') :
    cellAt m' a t₁ s₁ ∧ cellAt m' b t₂ s₂ ∧
      cellAt m' c t₃ s₃ := by
  unfold condExec3 at heqE
  rw [loadCell_cell m a t₁ p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t₁ 0 s₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hq1 : loadCell m₁ b t₂ = .ok q :=
      loadCell_frame m m₁ a b t₁ t₂ q s₁ hq hab hsto
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hq2] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    cases hsto2 : memStore m₁ b t₂ 0 s₂ with
    | error e => simp [hsto2] at heqE
    | ok m₂ =>
      rw [hsto2] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      have hr1 : loadCell m₂ c t₃ = .ok r := by
        have hc1 : cellAt m₁ c t₃ r := by
          unfold cellAt
          rw [memFind_memStore_other m m₁ a c t₁ 0 s₁ hsto hac]
          exact hr
        have hc2 : cellAt m₂ c t₃ r := by
          unfold cellAt
          rw [memFind_memStore_other m₁ m₂ b c t₂ 0 s₂ hsto2 hbc]
          exact hc1
        exact loadCell_cell m₂ c t₃ r hc2
      rw [hr1] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      rw [hr3] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      cases hsto3 : memStore m₂ c t₃ 0 s₃ with
      | error e => simp [hsto3] at heqE
      | ok m₃ =>
        rw [hsto3] at heqE
        have hmm : m₃ = m' := by injection heqE
        subst hmm
        exact condPost_both3_disjoint m m₁ m₂ m₃ a b c t₁ t₂ t₃
          p q r s₁ s₂ s₃ hp hq hr hab hac hbc hsto hsto2 hsto3

/-- Checkpoint inversion (fully aliased): the re-reads observe the
    prior writes, the last store wins — natively, via read-back. -/
theorem condExec3_invert_aliased (m : Mem) (a t : Nat)
    (p s₁ s₂ s₃ : BitVec 32)
    (hp : cellAt m a t p)
    (hp1 : checkedAddI32 p 1 = .ok s₁)
    (hs2 : checkedAddI32 s₁ 2 = .ok s₂)
    (hs3 : checkedAddI32 s₂ 3 = .ok s₃)
    (m' : Mem) (heqE : condExec3 m a a a t t t = .ok m') :
    cellAt m' a t s₃ := by
  unfold condExec3 at heqE
  rw [loadCell_cell m a t p hp] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  rw [hp1] at heqE
  simp only [Bind.bind, Except.bind] at heqE
  cases hsto : memStore m a t 0 s₁ with
  | error e => simp [hsto] at heqE
  | ok m₁ =>
    rw [hsto] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    have hcell1 : cellAt m₁ a t s₁ :=
      memFind_cell_store m a t p s₁ hp m₁ hsto
    have hq1 : loadCell m₁ a t = .ok s₁ :=
      loadCell_cell m₁ a t s₁ hcell1
    rw [hq1] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    rw [hs2] at heqE
    simp only [Bind.bind, Except.bind] at heqE
    cases hsto2 : memStore m₁ a t 0 s₂ with
    | error e => simp [hsto2] at heqE
    | ok m₂ =>
      rw [hsto2] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      have hcell2 : cellAt m₂ a t s₂ :=
        memFind_cell_store m₁ a t s₁ s₂ hcell1 m₂ hsto2
      have hr1 : loadCell m₂ a t = .ok s₂ :=
        loadCell_cell m₂ a t s₂ hcell2
      rw [hr1] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      rw [hs3] at heqE
      simp only [Bind.bind, Except.bind] at heqE
      exact memFind_cell_store m₂ a t s₂ s₃ hcell2 m' heqE

/-! ## Caller-level case split (U3): the may-alias contract as the
    caller observes it.

A caller passes two addresses; `decide (a = b)` selects the leg.
Both verdicts are proved — never assumed: the disjoint leg frames
through `condExecBoth_invert_disjoint`, the aliased leg reads back
through `condExecBoth_invert_aliased`. This is the statement a
caller-side proof discharges; the Diff harness runs both legs
executably (pinned entry vs shared-cell caller `Mem`). -/

/-- Caller case split over the unconditional pair: the shared-cell
    leg reads back the second store, the disjoint leg keeps both
    words. -/
theorem aliasCaller_both_split (m m' : Mem) (a b t₁ t₂ : Nat)
    (p q r₁ r₂ : BitVec 32)
    (hp : cellAt m a t₁ p) (hq : cellAt m b t₂ q)
    (hp1 : checkedAddI32 p 1 = .ok r₁)
    (hq2 : checkedAddI32 q 2 = .ok r₂)
    (hpa2 : checkedAddI32 r₁ 2 = .ok r₂)
    (heqE : condExecBoth m a b t₁ t₂ = .ok m') :
    (b = a → cellAt m' a t₁ r₂) ∧
      (b ≠ a → cellAt m' a t₁ r₁ ∧ cellAt m' b t₂ r₂) :=
  ⟨fun heq => condExecBoth_invert_aliased m a b t₁ t₂ p q r₁ r₂
      hp hq heq hp1 hpa2 m' heqE,
   fun hne => condExecBoth_invert_disjoint m a b t₁ t₂ p q r₁ r₂
      hp hq hne hp1 hq2 m' heqE⟩

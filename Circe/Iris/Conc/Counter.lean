/-
Circe.Iris.Conc.Counter — milestone C, slice C-c2: shared-counter
invariant + preservation under one synchronised increment.

Ghost design (full ownership, no fractions): `γc` tracks the counter
value, `γl` mirrors the mutex (`true` = free). The invariant owns
both ghosts outright; threads hold nothing between steps — every
atomic step opens the invariant, performs its exclusive update, and
closes. Directionality (which update a step performs) is meta-level:
`concHeadStep` decides, and the lemmas below justify each arm's ghost
update; the coupling "ghost value = `memLoad` value" travels as pure
premises/conclusions (the adequacy direction), proved natively.

What this file does NOT do (priced remainder, C-d2): lift these
per-step justifications to a schedule induction over `concOutcomes`
(that needs the admitted corpus + gate to fix the thread programs),
and instantiate `Language`/`StateInterp` (not needed — adequacy runs
through the coupled pure facts, not through WP).
-/
import Iris.Instances.Lib.Invariants
import Iris.Instances.Lib.GhostVar
import Circe.Conc.Model

open Iris BI ProofMode

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  [GhostVarG GF (BitVec 32)] [GhostVarG GF Bool]

local bi (IProp GF)

namespace Circe.Iris.Conc

/-- Shared counter invariant: full ghost ownership of the value plus
    the free/held bit. -/
abbrev counterInv (γc γl : GName) : IProp GF :=
  iprop(∃ v : BitVec 32, ∃ b : Bool, (γc ↪VAR v) ∗ (γl ↪VAR b))

/-- IProp points-to for the counter cell: full ghost ownership of its
    value (the adequacy direction couples this to `memLoad`
    natively — see `conc_store_inv`). -/
abbrev cellI (γ : GName) (v : BitVec 32) : IProp GF :=
  iprop(γ ↪VAR v)

/-- Frame rule: a ghost update preserves an arbitrary frame. -/
theorem cellI_frame (R : IProp GF) (γ : GName) (a b : BitVec 32) :
    ((cellI (GF := GF) γ a) ∗ R) ⊢ |={⊤}=> ((cellI γ b) ∗ R) := by
  iintro ⟨Hc, HR⟩
  imod (ghost_var_update b γ a) $$ Hc with Hc'
  imodintro
  unfold cellI
  iframe Hc' HR

/-- Allocation: fresh ghosts for the initial value + free lock, moved
    under the invariant. The native coupling (`memLoad` reads `v0`)
    enters as a pure premise and is returned untouched. -/
theorem counter_alloc (N : Namespace) (m : Mem) (v0 : BitVec 32)
    (hm : memLoad m 0 0 0 = .ok v0) :
    ⊢ |={⊤}=> ∃ γc γl : GName,
      (inv N (counterInv (GF := GF) γc γl)) ∗
        ⌜memLoad m 0 0 0 = .ok v0⌝ := by
  imod (ghost_var_alloc (A := BitVec 32) v0) with ⟨%γc, Hc⟩
  imod (ghost_var_alloc (A := Bool) true) with ⟨%γl, Hl⟩
  imod (inv_alloc N ⊤ (counterInv γc γl)) $$ [Hc Hl] with #Hinv
  · inext
    iexists v0, true
    iframe
  imodintro
  iexists γc, γl
  iframe Hinv
  ipureintro
  exact hm

/-- Atomic load under the open invariant: ghost untouched, native
    read-back carried through. -/
theorem conc_load_inv (N : Namespace) (γc γl : GName)
    (m : Mem) (v : BitVec 32) (hm : memLoad m 0 0 0 = .ok v) :
    (inv N (counterInv (GF := GF) γc γl)) ⊢
      |={⊤}=> ((inv N (counterInv γc γl)) ∗ ⌜memLoad m 0 0 0 = .ok v⌝) := by
  iintro #Hinv
  iinv Hinv with ⟨%v0, %b, >Hc, >Hl⟩ Hclose
  imod Hclose $$ [Hc Hl] with -
  · inext
    iexists v0, b
    iframe
  imodintro
  iframe Hinv
  ipureintro
  exact hm

/-- Atomic store under the open invariant: ghost updated to the
    stored value, native read-back coupled. -/
theorem conc_store_inv (N : Namespace) (γc γl : GName)
    (m m' : Mem) (v : BitVec 32)
    (hc : cellAt m 0 0 v)
    (hs : memStore m 0 0 0 (v + 1) = .ok m') :
    (inv N (counterInv (GF := GF) γc γl)) ⊢
      |={⊤}=> ((inv N (counterInv γc γl)) ∗
        ⌜memLoad m' 0 0 0 = .ok (v + 1)⌝) := by
  have hload : memLoad m' 0 0 0 = .ok (v + 1) := by
    have hcell := memFind_cell_store m 0 0 v (v + 1) hc m' hs
    unfold cellAt at hcell
    exact memLoad_hit m' 0 0 0 ⟨0, true, [v + 1]⟩ (v + 1) hcell rfl rfl rfl
  iintro #Hinv
  iinv Hinv with ⟨%v0, %b, >Hc, >Hl⟩ Hclose
  imod (ghost_var_update (v + 1) γc v0) $$ Hc with Hc'
  imod Hclose $$ [Hc' Hl] with -
  · inext
    iexists (v + 1), b
    iframe
  imodintro
  iframe Hinv
  ipureintro
  exact hload

/-- Lock acquire: flip the ghost bit true → false. The meta side
    (holder `none` → `some k`) is enforced by `concStepThread`'s lock
    arm; this lemma justifies the ghost half. -/
theorem conc_lock_inv (N : Namespace) (γc γl : GName) :
    (inv N (counterInv (GF := GF) γc γl)) ⊢
      |={⊤}=> (inv N (counterInv γc γl)) := by
  iintro #Hinv
  iinv Hinv with ⟨%v, %b, >Hc, >Hl⟩ Hclose
  imod (ghost_var_update false γl b) $$ Hl with Hl'
  imod Hclose $$ [Hc Hl'] with -
  · inext
    iexists v, false
    iframe
  imodintro
  iassumption

/-- Lock release: flip the ghost bit false → true. -/
theorem conc_unlock_inv (N : Namespace) (γc γl : GName) :
    (inv N (counterInv (GF := GF) γc γl)) ⊢
      |={⊤}=> (inv N (counterInv γc γl)) := by
  iintro #Hinv
  iinv Hinv with ⟨%v, %b, >Hc, >Hl⟩ Hclose
  imod (ghost_var_update true γl b) $$ Hl with Hl'
  imod Hclose $$ [Hc Hl'] with -
  · inext
    iexists v, true
    iframe
  imodintro
  iassumption

/-- One synchronised increment preserves the invariant: open once,
    drive the exact ghost update sequence of
    `lock; load; incr; store; unlock` (the load/incr touch no ghost),
    close once. The native legs (`memLoad`/`cellAt`/`memStore`) enter
    as pure premises; the coupled read-back is the conclusion. -/
theorem guarded_incr_preserves (N : Namespace) (γc γl : GName)
    (m m' : Mem) (v : BitVec 32)
    (hm : memLoad m 0 0 0 = .ok v)
    (hc : cellAt m 0 0 v)
    (hs : memStore m 0 0 0 (v + 1) = .ok m') :
    (inv N (counterInv (GF := GF) γc γl)) ⊢
      |={⊤}=> ((inv N (counterInv γc γl)) ∗
        ⌜memLoad m' 0 0 0 = .ok (v + 1)⌝) := by
  have hload : memLoad m' 0 0 0 = .ok (v + 1) := by
    have hcell := memFind_cell_store m 0 0 v (v + 1) hc m' hs
    unfold cellAt at hcell
    exact memLoad_hit m' 0 0 0 ⟨0, true, [v + 1]⟩ (v + 1) hcell rfl rfl rfl
  iintro #Hinv
  iinv Hinv with ⟨%v0, %b0, >Hc, >Hl⟩ Hclose
  imod (ghost_var_update false γl b0) $$ Hl with Hl1
  imod (ghost_var_update (v + 1) γc v0) $$ Hc with Hc'
  imod (ghost_var_update true γl false) $$ Hl1 with Hl'
  imod Hclose $$ [Hc' Hl'] with -
  · inext
    iexists (v + 1), true
    iframe
  imodintro
  iframe Hinv
  ipureintro
  exact hload

#print axioms guarded_incr_preserves
#print axioms counter_alloc

/-- Serial end-to-end: allocate the invariant, then preserve it across
    two sequential critical sections (`v → v + 1 → v + 1 + 1`). The
    native legs thread the cell value; each Iris step covers one body.
    This is the composition every schedule refines to (critical
    sections never overlap — the lock holder is exclusive). -/
theorem guarded_twice_preserves (N : Namespace)
    (m m1 m2 : Mem) (v : BitVec 32)
    (hm : memLoad m 0 0 0 = .ok v)
    (hc : cellAt m 0 0 v)
    (hs1 : memStore m 0 0 0 (v + 1) = .ok m1)
    (hs2 : memStore m1 0 0 0 (v + 1 + 1) = .ok m2) :
    ⊢ |={⊤}=> ∃ γc γl : GName,
      (inv N (counterInv γc γl)) ∗
        ⌜memLoad m2 0 0 0 = .ok (v + 1 + 1)⌝ := by
  have hc1 : cellAt m1 0 0 (v + 1) :=
    memFind_cell_store m 0 0 v (v + 1) hc m1 hs1
  have hm1 : memLoad m1 0 0 0 = .ok (v + 1) := by
    have hfind : memFind m1 0 = some ⟨0, true, [v + 1]⟩ := hc1
    exact memLoad_hit m1 0 0 0 ⟨0, true, [v + 1]⟩ (v + 1) hfind rfl rfl rfl
  imod (counter_alloc N m v hm) with ⟨%γc, %γl, Hinv, Hhm⟩
  imod (guarded_incr_preserves N γc γl m m1 v hm hc hs1) $$ Hinv with
    ⟨Hinv1, Hm1⟩
  imod (guarded_incr_preserves N γc γl m1 m2 (v + 1) hm1 hc1 hs2) $$ Hinv1 with
    ⟨Hinv2, Hm2⟩
  imodintro
  iexists γc, γl
  iframe Hinv2
  iassumption

#print axioms guarded_twice_preserves

end Circe.Iris.Conc

/-
Circe.Contracts.VecDijkstra.Labels — pure shortest-path characterisation.

Moved verbatim from `Circe.Contracts.VecDijkstra` (line-budget split;
see `docs/OVERVIEW.md`): `DPath` paths with `Nat` cost, `Option`-valued
labels, the three conditions (`src` zero, edge closure, tight decreasing
predecessor), the lower bound, attainment, and the characterisation, plus
the small `BitVec 32` bridge lemmas. No `Env`, `Mem`, or fuel.
-/
import Circe.Emit.VecDijkstra.Entry

namespace DijkstraKernel

/-- A path from `u` to `v` over the weight matrix `w`
    (`w a b = 0` means no edge). -/
inductive DPath (w : Nat → Nat → Nat) : Nat → Nat → Type where
  | nil (v : Nat) : DPath w v v
  | cons {u v x : Nat} (p : DPath w u v) (h : w v x ≠ 0) : DPath w u x

/-- Path cost: the sum of the edge weights. -/
def DPath.cost {w : Nat → Nat → Nat} {u v : Nat} : DPath w u v → Nat
  | .nil _ => 0
  | @DPath.cons _ _ v x p _ => p.cost + w v x

/-- The three characterisation conditions, over `Option Nat` labels
    (`none` = unreachable). `n` bounds the vertices of interest. -/
structure IsShortestLabels (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (prev : Nat → Nat) (src : Nat) : Prop where
  atSrc : dist src = some 0
  edgeClosed : ∀ u v du, dist u = some du → w u v ≠ 0 →
    ∃ dv, dist v = some dv ∧ dv ≤ du + w u v
  tightPred : ∀ v, v ≠ src → ∀ dv, dist v = some dv →
    ∃ du, dist (prev v) = some du ∧ du + w (prev v) v = dv ∧ du < dv

/-- Forward propagation: every vertex of a path from `src` is
    reached, with label at most the prefix cost. -/
theorem path_labels_bounded (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (prev : Nat → Nat) (src : Nat)
    (h : IsShortestLabels w dist prev src)
    {u v : Nat} (p : DPath w u v) (hu : u = src) :
    ∃ dv, dist v = some dv ∧ dv ≤ p.cost := by
  subst hu
  induction p with
  | nil =>
    exact ⟨0, h.atSrc, Nat.le_refl 0⟩
  | cons q he ih =>
    obtain ⟨du, hdu, hle⟩ := ih
    obtain ⟨dv, hdv, hbound⟩ := h.edgeClosed _ _ du hdu he
    exact ⟨dv, hdv, Nat.le_trans hbound (Nat.add_le_add_right hle _)⟩

/-- Lower bound: every reached label beats no path cost — i.e. the
    label is at most every `src`-rooted path cost. -/
theorem label_le_cost (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (prev : Nat → Nat) (src : Nat)
    (h : IsShortestLabels w dist prev src)
    {v : Nat} {dv : Nat} (hdv : dist v = some dv)
    (p : DPath w src v) : dv ≤ p.cost := by
  obtain ⟨dv', hdv', hle⟩ := path_labels_bounded w dist prev src h p rfl
  have heq : dv = dv' := Option.some_inj.mp (hdv.symm.trans hdv')
  subst heq
  exact hle

/-- Attainment: every reached label is realized by a `prev`-chain
    path of exactly that cost. Strong induction on the label; the
    tight predecessor is strictly smaller, and its edge weight is
    forced positive by tightness. -/
theorem label_attained (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (prev : Nat → Nat) (src : Nat)
    (h : IsShortestLabels w dist prev src)
    {v dv : Nat} (hdv : dist v = some dv) :
    ∃ p : DPath w src v, p.cost = dv := by
  induction dv using Nat.strongRecOn generalizing v with
  | _ dv ih =>
    by_cases hsv : v = src
    · subst hsv
      rw [h.atSrc] at hdv
      have heq : dv = 0 := Option.some_inj.mp hdv.symm
      subst heq
      exact ⟨.nil _, rfl⟩
    · obtain ⟨du, hdu, htight, hlt⟩ := h.tightPred v hsv dv hdv
      obtain ⟨p, hp⟩ := ih du hlt hdu
      have hne : w (prev v) v ≠ 0 := by omega
      exact ⟨.cons p hne, by simp [DPath.cost, hp, htight]⟩

/-- Characterisation: labels satisfying the three conditions are
    exactly the shortest-path labels. Every reached label is both a
    lower bound on all path costs and attained by a `prev`-chain;
    unreachable vertices admit no path. -/
theorem dijkstra_characterisation (w : Nat → Nat → Nat)
    (dist : Nat → Option Nat) (prev : Nat → Nat) (src : Nat)
    (h : IsShortestLabels w dist prev src) :
    (∀ v dv, dist v = some dv →
      (∀ p : DPath w src v, dv ≤ p.cost) ∧
      (∃ p : DPath w src v, p.cost = dv)) ∧
    (∀ v, dist v = none → ∀ _ : DPath w src v, False) := by
  refine ⟨fun v dv hdv => ⟨fun p => label_le_cost w dist prev src h hdv p,
    label_attained w dist prev src h hdv⟩, ?_⟩
  intro v hnone p
  -- Forward propagation along `p` forces `dist v` finite.
  obtain ⟨dv, hdv, _⟩ := path_labels_bounded w dist prev src h p rfl
  rw [hnone] at hdv
  cases hdv

/-- `slt` is Nat `<` below `2^31` (all reached labels and `INF`
    satisfy this). -/
theorem bv_slt_toNat {a b : BitVec 32}
    (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    (a.slt b) = decide (a.toNat < b.toNat) := by
  have haI : a.toInt = (a.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hbI : b.toInt = (b.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  show decide (a.toInt < b.toInt) = _
  rw [haI, hbI]
  simp only [Int.ofNat_lt]

/-- BitVec add is Nat `+` when the sum fits in 32 bits. -/
theorem bv_add_toNat {a b : BitVec 32}
    (hsum : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum]

/-- The sentinels and small literals as Nats. -/
theorem dijkstraInf_nat : dijkstraInf.toNat = 1000000000 := by decide
theorem dijkstraNegOne_nat : dijkstraNegOne.toNat = 2 ^ 32 - 1 := by decide
theorem dijkstraInf_lt_2p31 : dijkstraInf.toNat < 2 ^ 31 := by decide

end DijkstraKernel

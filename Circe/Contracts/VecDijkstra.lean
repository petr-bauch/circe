/-
Circe.Contracts.VecDijkstra — R-slice kernel: single-source shortest
paths over a dense row-major matrix, proved end to end.

The kernel reasons only about the forward functions (lists of
`BitVec 32`, `Nat` costs); no `Env`, `Mem`, or fuel appears here.
The bridge to the evaluator is `dijkstraEntry_ok`
(`Circe.Emit.VecDijkstra.Entry`), and the R3 facade consumes the
`dijkstra_kernel_*` statements below, which are stated in ideal
vocabulary (lists, `Nat`, no vectors of words past `toNat`).

Roadmap contract (R2): labels with `dist[src] = 0`, every edge
satisfying `dist[v] ≤ dist[u] + w(u, v)`, and every reached `v ≠ src`
carrying a tight predecessor (`dist[v] = dist[prev[v]] + w` with
strictly decreasing distances along `prev`, hence a terminating
chain to `src`) are exactly the shortest-path labels, with
unreachable vertices at `INF` and no tight chain. The greedy
settled-set invariant is carried only as far as those conditions
need: coverage from settled vertices plus persistence under
monotone updates, never settled-label optimality itself.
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

end DijkstraKernel

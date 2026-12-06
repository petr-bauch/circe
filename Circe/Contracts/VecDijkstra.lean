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

/-- Select forward spec: on success, either nothing changed, or
    `u'` is an unsettled index attaining the new finite best. Fuel
    induction; the miss legs contradict `hfwd`. -/
theorem dijkstraSelectFwd_spec (F : Nat) (doneL distL : List (BitVec 32))
    (n u i : BitVec 64) (best : BitVec 32)
    (hdistlen : distL.length = n.toNat) (hdonelen : doneL.length = n.toNat)
    (hbest : best.toNat ≤ dijkstraInf.toNat)
    (hdist : ∀ v : Nat, v < n.toNat →
      ∃ d : BitVec 32, distL[v]? = some d ∧ d.toNat ≤ dijkstraInf.toNat)
    (u' : BitVec 64) (best' : BitVec 32) (i' : BitVec 64)
    (hfwd : dijkstraSelectFwd F doneL distL n u i best = .ok (u', best', i')) :
    best'.toNat ≤ dijkstraInf.toNat ∧
      ((u' = u ∧ best' = best) ∨
        (u'.toNat < n.toNat ∧ doneL[u'.toNat]? = some (BitVec.ofNat 32 0) ∧
          distL[u'.toNat]? = some best' ∧
          best'.toNat < dijkstraInf.toNat)) := by
  induction F generalizing u i best u' best' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hult] at hfwd
      nomatch hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨hbest, Or.inl ⟨rfl, rfl⟩⟩
  | succ F ih =>
    by_cases hult : i.ult n = true
    · have hlt : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      have hlenI : i.toNat < doneL.length := by
        rw [hdonelen]; exact hlt
      have hlenI' : i.toNat < distL.length := by
        rw [hdistlen]; exact hlt
      match hgetD : doneL[i.toNat]? with
      | none =>
        have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
            .error .AssertFail := by
          simp only [dijkstraSelectFwd, hult, hgetD, ite_true]
        rw [hcon] at hfwd
        nomatch hfwd
      | some d =>
        by_cases hdeq : (d == (BitVec.ofNat 32 0)) = true
        · have hdeqT : (d == (BitVec.ofNat 32 0)) = true := hdeq
          match hgetX : distL[i.toNat]? with
          | none =>
            have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                .error .AssertFail := by
              simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                ite_true, ite_false]
            rw [hcon] at hfwd
            nomatch hfwd
          | some x =>
            by_cases hslt : (x.slt best) = true
            · have hsltT : (x.slt best) = true := hslt
              match hgetY : distL[i.toNat]? with
              | none =>
                have hcontra : (some x) = (none : Option (BitVec 32)) :=
                  hgetX.symm.trans hgetY
                cases hcontra
              | some _y =>
                have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                    dijkstraSelectFwd F doneL distL n i (i + 1) x := by
                  simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                    hsltT, hgetY, ite_true, ite_false]
                rw [hfwd1] at hfwd
                have hxb : x.toNat ≤ dijkstraInf.toNat := by
                  obtain ⟨d', hd', hle⟩ := hdist i.toNat hlt
                  rw [hgetX] at hd'
                  injection hd' with hdx
                  exact hdx ▸ hle
                have hih := ih i (i + 1) x hxb u' best' i' hfwd
                refine ⟨hih.1, ?_⟩
                rcases hih.2 with h | ⟨hlt2, hdone2, hdx2, hfin2⟩
                · -- No later hit: this hit stands.
                  obtain ⟨hu', hb'⟩ := h
                  have hd0 : d = BitVec.ofNat 32 0 := by simpa using hdeqT
                  have hsltN : x.toNat < best.toNat := by
                    have h1 : x.toNat < 2 ^ 31 := by
                      calc x.toNat ≤ dijkstraInf.toNat := hxb
                        _ < 2 ^ 31 := dijkstraInf_lt_2p31
                    have h2 : best.toNat < 2 ^ 31 := by
                      calc best.toNat ≤ dijkstraInf.toNat := hbest
                        _ < 2 ^ 31 := dijkstraInf_lt_2p31
                    have h3 := bv_slt_toNat h1 h2
                    rw [hsltT] at h3
                    exact of_decide_eq_true h3.symm
                  have hltx : x.toNat < dijkstraInf.toNat := by
                    calc x.toNat < best.toNat := hsltN
                      _ ≤ dijkstraInf.toNat := hbest
                  right
                  rw [hu', hb']
                  exact ⟨hlt, by rw [hgetD, hd0], hgetX, hltx⟩
                · -- Later hit: it stands.
                  right
                  exact ⟨hlt2, hdone2, hdx2, hfin2⟩
            · -- `slt` false: same `(u, best)`, IH lifts directly.
              have hsltF : (x.slt best) = false := Bool.eq_false_of_ne_true hslt
              have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                  dijkstraSelectFwd F doneL distL n u (i + 1) best := by
                simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                  hsltF, Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              have hih := ih u (i + 1) best hbest u' best' i' hfwd
              refine ⟨hih.1, ?_⟩
              rcases hih.2 with h | ⟨hlt2, hdone2, hdx2, hfin2⟩
              · exact Or.inl h
              · exact Or.inr ⟨hlt2, hdone2, hdx2, hfin2⟩
        · -- `done` nonzero: same `(u, best)`, IH lifts directly.
          have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hdeq
          have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
              dijkstraSelectFwd F doneL distL n u (i + 1) best := by
            simp only [dijkstraSelectFwd, hult, hgetD, hdeqF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          have hih := ih u (i + 1) best hbest u' best' i' hfwd
          refine ⟨hih.1, ?_⟩
          rcases hih.2 with h | ⟨hlt2, hdone2, hdx2, hfin2⟩
          · exact Or.inl h
          · exact Or.inr ⟨hlt2, hdone2, hdx2, hfin2⟩
    · -- Loop exit: everything unchanged.
      have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraSelectFwd (F + 1) doneL distL n u i best =
          .ok (u, best, i) := by
        simp only [dijkstraSelectFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨hbest, Or.inl ⟨rfl, rfl⟩⟩

/-- Select minimality: on success, `best'` lower-bounds every
    unsettled label scanned, and the scan covered `[0, n)`. Fuel
    induction; needs the scanned-prefix hypothesis `hmin`
    (vacuous at loop entry `i = 0`). -/
theorem dijkstraSelectFwd_min (F : Nat) (doneL distL : List (BitVec 32))
    (n u i : BitVec 64) (best : BitVec 32)
    (hdistlen : distL.length = n.toNat) (hdonelen : doneL.length = n.toNat)
    (hbest : best.toNat ≤ dijkstraInf.toNat)
    (hdist : ∀ v : Nat, v < n.toNat →
      ∃ d : BitVec 32, distL[v]? = some d ∧ d.toNat ≤ dijkstraInf.toNat)
    (hmin : ∀ t dt, t < i.toNat → t < n.toNat →
      doneL[t]? = some (BitVec.ofNat 32 0) → distL[t]? = some dt →
      best.toNat ≤ dt.toNat)
    (u' : BitVec 64) (best' : BitVec 32) (i' : BitVec 64)
    (hfwd : dijkstraSelectFwd F doneL distL n u i best = .ok (u', best', i')) :
    (∀ t dt, t < i'.toNat → t < n.toNat →
      doneL[t]? = some (BitVec.ofNat 32 0) → distL[t]? = some dt →
      best'.toNat ≤ dt.toNat) ∧
    n.toNat ≤ i'.toNat := by
  induction F generalizing u i best u' best' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hult] at hfwd
      nomatch hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hunfold : dijkstraSelectFwd 0 doneL distL n u i best =
          (if i.ult n then .error .AssertFail
            else .ok (u, best, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      have hnge : ¬ i.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      exact ⟨hmin, by omega⟩
  | succ F ih =>
    have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
    by_cases hult : i.ult n = true
    · have hlt : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      have hplus : (i + 1).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega)]
      have hlenI : i.toNat < doneL.length := by
        rw [hdonelen]; exact hlt
      have hlenI' : i.toNat < distL.length := by
        rw [hdistlen]; exact hlt
      match hgetD : doneL[i.toNat]? with
      | none =>
        have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
            .error .AssertFail := by
          simp only [dijkstraSelectFwd, hult, hgetD, ite_true]
        rw [hcon] at hfwd
        nomatch hfwd
      | some d =>
        by_cases hdeq : (d == (BitVec.ofNat 32 0)) = true
        · have hdeqT : (d == (BitVec.ofNat 32 0)) = true := hdeq
          match hgetX : distL[i.toNat]? with
          | none =>
            have hcon : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                .error .AssertFail := by
              simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                ite_true, ite_false]
            rw [hcon] at hfwd
            nomatch hfwd
          | some x =>
            by_cases hslt : (x.slt best) = true
            · have hsltT : (x.slt best) = true := hslt
              match hgetY : distL[i.toNat]? with
              | none =>
                have hcontra : (some x) = (none : Option (BitVec 32)) :=
                  hgetX.symm.trans hgetY
                cases hcontra
              | some _y =>
                have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                    dijkstraSelectFwd F doneL distL n i (i + 1) x := by
                  simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                    hsltT, hgetY, ite_true, ite_false]
                rw [hfwd1] at hfwd
                have hxb : x.toNat ≤ dijkstraInf.toNat := by
                  obtain ⟨d', hd', hle⟩ := hdist i.toNat hlt
                  rw [hgetX] at hd'
                  injection hd' with hdx
                  exact hdx ▸ hle
                have hsltN : x.toNat < best.toNat := by
                  have h1 : x.toNat < 2 ^ 31 := by
                    calc x.toNat ≤ dijkstraInf.toNat := hxb
                      _ < 2 ^ 31 := dijkstraInf_lt_2p31
                  have h2 : best.toNat < 2 ^ 31 := by
                    calc best.toNat ≤ dijkstraInf.toNat := hbest
                      _ < 2 ^ 31 := dijkstraInf_lt_2p31
                  have h3 := bv_slt_toNat h1 h2
                  rw [hsltT] at h3
                  exact of_decide_eq_true h3.symm
                have hminS : ∀ t dt, t < (i + 1).toNat → t < n.toNat →
                    doneL[t]? = some (BitVec.ofNat 32 0) →
                    distL[t]? = some dt → x.toNat ≤ dt.toNat := by
                  intro t dt ht1 ht2 hd hx
                  rw [hplus] at ht1
                  rcases (by omega : t < i.toNat ∨ t = i.toNat) with h | h
                  · have hb := hmin t dt h ht2 hd hx
                    omega
                  · subst h
                    rw [hgetX] at hx
                    injection hx with hdx
                    subst hdx
                    exact Nat.le_refl _
                exact ih i (i + 1) x hxb hminS u' best' i' hfwd
            · -- `slt` false: `best` still lower-bounds the prefix.
              have hsltF : (x.slt best) = false := Bool.eq_false_of_ne_true hslt
              have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
                  dijkstraSelectFwd F doneL distL n u (i + 1) best := by
                simp only [dijkstraSelectFwd, hult, hgetD, hdeqT, hgetX,
                  hsltF, Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              have hle : best.toNat ≤ x.toNat := by
                have h1 : x.toNat < 2 ^ 31 := by
                  obtain ⟨d', hd', hle'⟩ := hdist i.toNat hlt
                  rw [hgetX] at hd'
                  injection hd' with hdx
                  calc x.toNat ≤ dijkstraInf.toNat := hdx ▸ hle'
                    _ < 2 ^ 31 := dijkstraInf_lt_2p31
                have h2 : best.toNat < 2 ^ 31 := by
                  calc best.toNat ≤ dijkstraInf.toNat := hbest
                    _ < 2 ^ 31 := dijkstraInf_lt_2p31
                have h3 := bv_slt_toNat h1 h2
                rw [hsltF] at h3
                have hne : ¬ x.toNat < best.toNat := of_decide_eq_false h3.symm
                omega
              have hminS : ∀ t dt, t < (i + 1).toNat → t < n.toNat →
                  doneL[t]? = some (BitVec.ofNat 32 0) →
                  distL[t]? = some dt → best.toNat ≤ dt.toNat := by
                intro t dt ht1 ht2 hd hx
                rw [hplus] at ht1
                by_cases hti : t = i.toNat
                · subst hti
                  rw [hgetX] at hx
                  injection hx with hdx
                  subst hdx
                  exact hle
                · exact hmin t dt (by omega) ht2 hd hx
              exact ih u (i + 1) best hbest hminS u' best' i' hfwd
        · -- `done` nonzero: prefix bound lifts directly.
          have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hdeq
          have hfwd1 : dijkstraSelectFwd (F + 1) doneL distL n u i best =
              dijkstraSelectFwd F doneL distL n u (i + 1) best := by
            simp only [dijkstraSelectFwd, hult, hgetD, hdeqF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          have hminS : ∀ t dt, t < (i + 1).toNat → t < n.toNat →
              doneL[t]? = some (BitVec.ofNat 32 0) →
              distL[t]? = some dt → best.toNat ≤ dt.toNat := by
            intro t dt ht1 ht2 hd hx
            rw [hplus] at ht1
            by_cases hti : t = i.toNat
            · subst hti
              rw [hgetD] at hd
              injection hd with hdz
              exact absurd hdz (ne_of_beq_false hdeqF)
            · exact hmin t dt (by omega) ht2 hd hx
          exact ih u (i + 1) best hbest hminS u' best' i' hfwd
    · -- Loop exit: prefix hypothesis is the conclusion.
      have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraSelectFwd (F + 1) doneL distL n u i best =
          .ok (u, best, i) := by
        simp only [dijkstraSelectFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (u, best, i) = (u', best', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      have hnge : ¬ i.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      exact ⟨hmin, by omega⟩

/-- Successful `checkedAddI32` is Nat `+` below `2^31` (needs the
    entry discipline: `du ≤ INF`, `w ≤ 99`). -/
theorem checkedAdd_nd_eq {du w nd : BitVec 32}
    (h : checkedAddI32 du w = .ok nd)
    (hdu : du.toNat ≤ dijkstraInf.toNat) (hw : w.toNat ≤ 99) :
    du.toNat + w.toNat = nd.toNat ∧ nd.toNat < 2 ^ 31 := by
  have hrng := checkedAddI32_ok_implies_range du w nd h
  have hval := checkedAddI32_ok_value du w nd h
  have hdu31 : du.toNat < 2 ^ 31 := by
    calc du.toNat ≤ dijkstraInf.toNat := hdu
      _ < 2 ^ 31 := dijkstraInf_lt_2p31
  have hduI : du.toInt = (du.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hwI : w.toInt = (w.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hsum31 : du.toNat + w.toNat < 2 ^ 31 := by
    have h1 : (int32Min : Int) ≤ du.toNat + w.toNat := by
      rw [← hduI, ← hwI]; exact hrng.1
    have h2 : (du.toNat : Int) + w.toNat ≤ int32Max := by
      rw [← hduI, ← hwI]; exact hrng.2
    simp only [int32Min, int32Max] at h1 h2
    omega
  have heq : du.toNat + w.toNat = nd.toNat := by
    rw [hval, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by calc du.toNat + w.toNat < 2 ^ 31 := hsum31
        _ ≤ 2 ^ 32 := by omega)]
  exact ⟨heq, by omega⟩

/-- Init forward spec: on success, lengths are preserved, the prefix
    below `i` is untouched, and `[i, i')` holds the uniform writes.
    Fuel induction generalizing the cursor and lists. -/
theorem dijkstraInitFwd_spec (F : Nat) (distL prevL doneL : List (BitVec 32))
    (n i : BitVec 64)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (distL' prevL' doneL' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraInitFwd F distL prevL doneL n i =
      .ok (distL', prevL', doneL', i')) :
    distL'.length = n.toNat ∧ prevL'.length = n.toNat ∧
      doneL'.length = n.toNat ∧
    (∀ x, x < i.toNat →
      distL'[x]? = distL[x]? ∧ prevL'[x]? = prevL[x]? ∧
        doneL'[x]? = doneL[x]?) ∧
    (∀ x, i.toNat ≤ x → x < i'.toNat → x < n.toNat ∧
      distL'[x]? = some dijkstraInf ∧
      prevL'[x]? = some dijkstraNegOne ∧
      doneL'[x]? = some (BitVec.ofNat 32 0)) := by
  induction F generalizing i distL prevL doneL distL' prevL' doneL' i' with
  | zero =>
    by_cases hult : i.ult n = true
    · have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      rw [hunfold, hult] at hfwd
      nomatch hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
          (if i.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, i)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h4 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      exact ⟨hdistlen, hprevlen, hdonelen,
        fun x _ => ⟨rfl, rfl, rfl⟩,
        fun x h1 h2 => absurd (by omega : x < i.toNat) (by omega)⟩
  | succ F ih =>
    have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
    by_cases hult : i.ult n = true
    · have hlt : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      have hplus : (i + 1).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega)]
      have hlenD : i.toNat < distL.length := by rw [hdistlen]; exact hlt
      have hlenP : i.toNat < prevL.length := by rw [hprevlen]; exact hlt
      have hlenO : i.toNat < doneL.length := by rw [hdonelen]; exact hlt
      match hgetD : distL[i.toNat]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hgetD
        omega
      | some _ =>
        match hgetP : prevL[i.toNat]? with
        | none =>
          rw [List.getElem?_eq_none_iff] at hgetP
          omega
        | some _ =>
          match hgetO : doneL[i.toNat]? with
          | none =>
            rw [List.getElem?_eq_none_iff] at hgetO
            omega
          | some _ =>
            have hfwd1 : dijkstraInitFwd (F + 1) distL prevL doneL n i =
                dijkstraInitFwd F (distL.set i.toNat dijkstraInf)
                  (prevL.set i.toNat dijkstraNegOne)
                  (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1) := by
              simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO, ite_true]
            rw [hfwd1] at hfwd
            have hlenD' : (distL.set i.toNat dijkstraInf).length = n.toNat := by
              rw [List.length_set]; exact hdistlen
            have hlenP' : (prevL.set i.toNat dijkstraNegOne).length =
                n.toNat := by
              rw [List.length_set]; exact hprevlen
            have hlenO' : (doneL.set i.toNat (BitVec.ofNat 32 0)).length =
                n.toNat := by
              rw [List.length_set]; exact hdonelen
            -- NB: reverted items enter `ih` in theorem-binder order
            -- (lists, then cursor), not `generalizing`-list order.
            have hih := ih (distL.set i.toNat dijkstraInf)
              (prevL.set i.toNat dijkstraNegOne)
              (doneL.set i.toNat (BitVec.ofNat 32 0)) (i + 1)
              hlenD' hlenP' hlenO' distL' prevL' doneL' i' hfwd
            obtain ⟨hlenD2, hlenP2, hlenO2, hpre, hpost⟩ := hih
            refine ⟨hlenD2, hlenP2, hlenO2, ?_, ?_⟩
            · -- Prefix: this step frames off-index, IH covers the rest.
              intro x hx
              have hne : i.toNat ≠ x := by omega
              have hlt1 : x < (i + 1).toNat := by omega
              obtain ⟨hd, hp, ho⟩ := hpre x hlt1
              simp only [List.getElem?_set_ne hne] at hd hp ho
              exact ⟨hd, hp, ho⟩
            · -- Initialized range: `i` itself plus the IH suffix.
              intro x hlo hhi
              by_cases hxi : x = i.toNat
              · subst hxi
                have hlt1 : i.toNat < (i + 1).toNat := by omega
                obtain ⟨hd, hp, ho⟩ := hpre i.toNat hlt1
                simp only [List.getElem?_set_self hlenD,
                  List.getElem?_set_self hlenP,
                  List.getElem?_set_self hlenO] at hd hp ho
                exact ⟨by omega, hd, hp, ho⟩
              · exact hpost x (by omega) hhi
    · -- Loop exit: prefix is everything, suffix vacuous.
      have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraInitFwd (F + 1) distL prevL doneL n i =
          .ok (distL, prevL, doneL, i) := by
        simp only [dijkstraInitFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h4 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      exact ⟨hdistlen, hprevlen, hdonelen,
        fun x _ => ⟨rfl, rfl, rfl⟩,
        fun x h1 h2 => absurd (by omega : x < i.toNat) (by omega)⟩

/-- Relax forward spec: on success, lengths are preserved, indices
    below `v` are untouched, labels only decrease, each index is
    either untouched or strictly improved with a tight decreasing
    predecessor, and settled indices are frozen. Fuel induction
    generalizing the cursor and the two written lists (`ih` takes
    them in theorem-binder order: lists, then cursor). -/
theorem dijkstraRelaxFwd_spec (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n u v : BitVec 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hn : n.toNat ≤ 64) (hu : u.toNat < n.toNat)
    (hU : doneL[u.toNat]? ≠ some (BitVec.ofNat 32 0))
    (hbound : ∀ (x : Nat) (d : BitVec 32),
      distL[x]? = some d → d.toNat ≤ dijkstraInf.toNat)
    (hwdisc : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = (BitVec.ofNat 32 0) ∨ (1 ≤ w.toNat ∧ w.toNat ≤ 99))
    (distL' prevL' : List (BitVec 32)) (v' : BitVec 64)
    (hfwd : dijkstraRelaxFwd F mL distL prevL doneL n u v =
      .ok (distL', prevL', v')) :
    distL'.length = n.toNat ∧ prevL'.length = n.toNat ∧
    (∀ x, x < v.toNat →
      distL'[x]? = distL[x]? ∧ prevL'[x]? = prevL[x]?) ∧
    (∀ (x : Nat) (d d' : BitVec 32), x < n.toNat → distL[x]? = some d →
      distL'[x]? = some d' → d'.toNat ≤ d.toNat) ∧
    (∀ x, x < n.toNat →
      (distL'[x]? = distL[x]? ∧ prevL'[x]? = prevL[x]?) ∨
      (∃ (old : BitVec 32) (du : BitVec 32) (nd : BitVec 32)
        (w : BitVec 32),
        distL[x]? = some old ∧ distL[u.toNat]? = some du ∧
        mL[u.toNat * n.toNat + x]? = some w ∧ w ≠ (BitVec.ofNat 32 0) ∧
        checkedAddI32 du w = .ok nd ∧ nd.toNat < old.toNat ∧
        distL'[x]? = some nd ∧ prevL'[x]? = some (BitVec.ofNat 32 u.toNat) ∧
        du.toNat + w.toNat = nd.toNat ∧ du.toNat < nd.toNat)) ∧
    (∀ x, x < n.toNat → doneL[x]? ≠ some (BitVec.ofNat 32 0) →
      distL'[x]? = distL[x]? ∧ prevL'[x]? = prevL[x]?) ∧
    (∀ (x : Nat) (old du w nd : BitVec 32), v.toNat ≤ x → x < n.toNat →
      distL[x]? = some old → distL[u.toNat]? = some du →
      mL[u.toNat * n.toNat + x]? = some w → w ≠ (BitVec.ofNat 32 0) →
      doneL[x]? = some (BitVec.ofNat 32 0) → du ≠ dijkstraInf →
      checkedAddI32 du w = .ok nd → (nd.slt old) = true →
      distL'[x]? = some nd ∧
        prevL'[x]? = some (BitVec.ofNat 32 u.toNat)) := by
  induction F generalizing v distL prevL distL' prevL' v' with
  | zero =>
    by_cases hult : v.ult n = true
    · have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      rw [hunfold, hult] at hfwd
      nomatch hfwd
    · have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      have hunfold : dijkstraRelaxFwd 0 mL distL prevL doneL n u v =
          (if v.ult n then .error .AssertFail
            else .ok (distL, prevL, v)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      refine ⟨hdistlen, hprevlen, fun x _ => ⟨rfl, rfl⟩, ?_,
        fun x _ => Or.inl ⟨rfl, rfl⟩, fun x _ _ => ⟨rfl, rfl⟩, ?_⟩
      intro x d d' _ h1 h2
      have h : d = d' := Option.some_inj.mp (h1.symm.trans h2)
      subst h
      exact Nat.le_refl _
      -- Firing needs `v ≤ x < n`, impossible past the exit.
      intro x _ _ _ _ hvx hxn _ _ _ _ _ _ _ _
      have hnge : ¬ v.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      exact absurd (show v.toNat < n.toNat by omega) hnge
  | succ F ih =>
    have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
    by_cases hult : v.ult n = true
    · have hlt : v.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      have hplus : (v + 1).toNat = v.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega)]
      have huv1 : u.toNat * n.toNat < 2 ^ 64 := by
        have e1 : u.toNat ≤ 63 := by omega
        calc u.toNat * n.toNat ≤ 63 * 64 := Nat.mul_le_mul e1 hn
          _ < 2 ^ 64 := by decide
      have hsmall : u.toNat * n.toNat + v.toNat < 2 ^ 64 := by
        have e1 : u.toNat ≤ 63 := by omega
        have e2 : v.toNat ≤ 63 := by omega
        calc u.toNat * n.toNat + v.toNat ≤ 63 * 64 + 63 :=
            Nat.add_le_add (Nat.mul_le_mul e1 hn) e2
          _ < 2 ^ 64 := by decide
      have huv : (u * n + v).toNat = u.toNat * n.toNat + v.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt huv1,
          Nat.mod_eq_of_lt hsmall]
      match hgetM : mL[(u * n + v).toNat]? with
      | none =>
        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
            .error .AssertFail := by
          simp only [dijkstraRelaxFwd, hult, hgetM, ite_true, ite_false]
        rw [hcon] at hfwd
        nomatch hfwd
      | some w =>
        by_cases hweq : (w != (BitVec.ofNat 32 0)) = true
        · have hweqT : (w != (BitVec.ofNat 32 0)) = true := hweq
          match hgetO : doneL[v.toNat]? with
          | none =>
            have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                .error .AssertFail := by
              simp only [dijkstraRelaxFwd, hult, hgetM, hweqT, hgetO,
                ite_true, ite_false]
            rw [hcon] at hfwd
            nomatch hfwd
          | some d =>
            by_cases hdeq : (d == (BitVec.ofNat 32 0)) = true
            · have hdeqT : (d == (BitVec.ofNat 32 0)) = true := hdeq
              match hgetU : distL[u.toNat]? with
              | none =>
                have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                    .error .AssertFail := by
                  simp only [dijkstraRelaxFwd, hult, hgetM, hweqT, hgetO,
                    hdeqT, hgetU, ite_true, ite_false]
                rw [hcon] at hfwd
                nomatch hfwd
              | some du =>
                by_cases hune : (du != dijkstraInf) = true
                · have huneT : (du != dijkstraInf) = true := hune
                  match hgetU2 : distL[u.toNat]? with
                  | none =>
                    have hcontra : (some du) = (none : Option (BitVec 32)) :=
                      hgetU.symm.trans hgetU2
                    cases hcontra
                  | some du2 =>
                    -- `hgetU` rewrites both `dist[u]` matches, so normalize
                    -- follow-on reads to the first value `du`.
                    have hdu2 : du = du2 :=
                      Option.some_inj.mp (hgetU.symm.trans hgetU2)
                    match hchk : checkedAddI32 du2 w with
                    | .error e =>
                      have hchkErr : checkedAddI32 du w = .error e := by
                        rw [hdu2]; exact hchk
                      have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                          n u v = .error e := by
                        simp only [dijkstraRelaxFwd, hult, hgetM, hweqT, hgetO,
                          hdeqT, hgetU, huneT, hgetU2, hchkErr,
                          ite_true, ite_false]
                      rw [hcon] at hfwd
                      nomatch hfwd
                    | .ok nd =>
                      have hchk' : checkedAddI32 du w = .ok nd := by
                        rw [hdu2]; exact hchk
                      match hgetV : distL[v.toNat]? with
                      | none =>
                        have hcon : dijkstraRelaxFwd (F + 1) mL distL prevL
                            doneL n u v = .error .AssertFail := by
                          simp only [dijkstraRelaxFwd, hult, hgetM, hweqT,
                            hgetO, hdeqT, hgetU, huneT, hgetU2, hchk', hgetV,
                            ite_true, ite_false]
                        rw [hcon] at hfwd
                        nomatch hfwd
                      | some dv =>
                        by_cases hslt : (nd.slt dv) = true
                        · -- Update leg: strict improvement at `v`.
                          have hsltT : (nd.slt dv) = true := hslt
                          match hgetV2 : distL[v.toNat]? with
                          | none =>
                            have hcontra : (some dv) =
                                (none : Option (BitVec 32)) :=
                              hgetV.symm.trans hgetV2
                            cases hcontra
                          | some _dv2 =>
                            match hgetP : prevL[v.toNat]? with
                            | none =>
                              have hcon : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v = .error .AssertFail := by
                                simp only [dijkstraRelaxFwd, hult, hgetM,
                                  hweqT, hgetO, hdeqT, hgetU, huneT, hgetU2,
                                  hchk', hgetV, hsltT, hgetV2, hgetP,
                                  ite_true, ite_false]
                              rw [hcon] at hfwd
                              nomatch hfwd
                            | some _pv =>
                              have hd0 : d = BitVec.ofNat 32 0 :=
                                beq_iff_eq.mp hdeqT
                              -- The updated index differs from settled `u`.
                              have hneUV : v.toNat ≠ u.toNat := by
                                intro heq
                                exact hU (by rw [← heq, hgetO, hd0])
                              have hwne : w ≠ (BitVec.ofNat 32 0) :=
                                bne_iff_ne.mp hweqT
                              have hw99 : w.toNat ≤ 99 := by
                                rcases hwdisc ((u * n + v).toNat) w hgetM
                                  with h0 | ⟨_, h99⟩
                                · exact absurd h0 hwne
                                · exact h99
                              have hduB : du.toNat ≤ dijkstraInf.toNat :=
                                hbound u.toNat du hgetU
                              obtain ⟨heqND, hltND31⟩ :=
                                checkedAdd_nd_eq hchk' hduB hw99
                              have hwpos : 1 ≤ w.toNat := by
                                have hne0 : w.toNat ≠ 0 := by
                                  intro h0
                                  apply hwne
                                  have h1 : w.toNat =
                                      (BitVec.ofNat 32 0).toNat := by
                                    rw [h0]; decide
                                  exact BitVec.eq_of_toNat_eq h1
                                omega
                              have hdvB : dv.toNat ≤ dijkstraInf.toNat :=
                                hbound v.toNat dv hgetV
                              have hDV31 : dv.toNat < 2 ^ 31 := by
                                calc dv.toNat ≤ dijkstraInf.toNat := hdvB
                                  _ < 2 ^ 31 := dijkstraInf_lt_2p31
                              have hsltN : nd.toNat < dv.toNat := by
                                have h3 := bv_slt_toNat hltND31 hDV31
                                rw [hsltT] at h3
                                exact of_decide_eq_true h3.symm
                              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL
                                  prevL doneL n u v =
                                  dijkstraRelaxFwd F mL
                                    (distL.set v.toNat nd)
                                    (prevL.set v.toNat
                                      (BitVec.ofNat 32 u.toNat))
                                    doneL n u (v + 1) := by
                                simp only [dijkstraRelaxFwd, hult, hgetM,
                                  hweqT, hgetO, hdeqT, hgetU, huneT, hgetU2,
                                  hchk', hgetV, hsltT, hgetV2, hgetP,
                                  ite_true, ite_false]
                              rw [hfwd1] at hfwd
                              have hlenD' : (distL.set v.toNat nd).length =
                                  n.toNat := by
                                rw [List.length_set]; exact hdistlen
                              have hlenP' : (prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat)).length =
                                  n.toNat := by
                                rw [List.length_set]; exact hprevlen
                              have hlenV : v.toNat < distL.length := by
                                rw [hdistlen]; exact hlt
                              have hlenPV : v.toNat < prevL.length := by
                                rw [hprevlen]; exact hlt
                              have hbound' : ∀ (x : Nat) (d : BitVec 32),
                                  (distL.set v.toNat nd)[x]? = some d →
                                  d.toNat ≤ dijkstraInf.toNat := by
                                intro x d hx
                                by_cases hxv : x = v.toNat
                                · subst hxv
                                  simp only
                                    [List.getElem?_set_self hlenV] at hx
                                  have hdd : d.toNat = nd.toNat :=
                                    congrArg BitVec.toNat
                                      (Option.some_inj.mp hx.symm)
                                  rw [hdd]
                                  exact Nat.le_trans
                                    (Nat.le_of_lt hsltN) hdvB
                                · have hne : v.toNat ≠ x := by omega
                                  simp only
                                    [List.getElem?_set_ne hne] at hx
                                  exact hbound x d hx
                              have hih := ih (distL.set v.toNat nd)
                                (prevL.set v.toNat
                                  (BitVec.ofNat 32 u.toNat)) (v + 1)
                                hlenD' hlenP' hbound'
                                distL' prevL' v' hfwd
                              obtain ⟨hlenD2, hlenP2, hpre, hmono, hdisj,
                                hfrz, hIHC⟩ := hih
                              refine ⟨hlenD2, hlenP2, ?_, ?_, ?_, ?_, ?_⟩
                              · -- Prefix: frame this step, IH the rest.
                                intro x hx
                                have hlt1 : x < (v + 1).toNat := by omega
                                obtain ⟨hd, hp⟩ := hpre x hlt1
                                have hne : v.toNat ≠ x := by omega
                                simp only
                                  [List.getElem?_set_ne hne] at hd hp
                                exact ⟨hd, hp⟩
                              · -- Monotone: chain IH below this step.
                                intro x d d' hx hget hget'
                                by_cases hxv : x = v.toNat
                                · subst hxv
                                  have hself :
                                      (distL.set v.toNat nd)[v.toNat]? =
                                        some nd :=
                                    List.getElem?_set_self hlenV
                                  have hle1 :=
                                    hmono v.toNat nd d' hlt hself hget'
                                  have hdd : dv = d :=
                                    Option.some_inj.mp
                                      (hgetV.symm.trans hget)
                                  have hddN : dv.toNat = d.toNat :=
                                    congrArg BitVec.toNat hdd
                                  omega
                                · have hne : v.toNat ≠ x := by omega
                                  have hfr :
                                      (distL.set v.toNat nd)[x]? =
                                        distL[x]? :=
                                    List.getElem?_set_ne hne
                                  exact hmono x d d' hx
                                    (by rw [hfr]; exact hget) hget'
                              · -- Disjunction: past frames, future defers.
                                intro x hx
                                by_cases hxv : x = v.toNat
                                · -- Current index: the update stands.
                                  subst hxv
                                  have hmML :
                                      mL[u.toNat * n.toNat + v.toNat]? =
                                        some w := by
                                    rw [← huv]; exact hgetM
                                  have hlt1 : v.toNat < (v + 1).toNat := by
                                    omega
                                  obtain ⟨hdP, hpP⟩ :=
                                    hpre v.toNat hlt1
                                  simp only
                                    [List.getElem?_set_self hlenV] at hdP
                                  simp only
                                    [List.getElem?_set_self hlenPV] at hpP
                                  have hduLT : du.toNat < nd.toNat := by
                                    omega
                                  -- The `hgetU` match rewrote the goal's
                                  -- `distL[u]?` to `some du`, so the
                                  -- predecessor component closes by `rfl`.
                                  exact Or.inr ⟨dv, du, nd, w, hgetV, rfl,
                                    hmML, hwne, hchk', hsltN, hdP, hpP,
                                    heqND, hduLT⟩
                                · by_cases hltxv : x < v.toNat
                                  · -- Past index: untouched.
                                    left
                                    have hlt1 : x < (v + 1).toNat := by
                                      omega
                                    obtain ⟨hd, hp⟩ := hpre x hlt1
                                    have hne : v.toNat ≠ x := by omega
                                    simp only
                                      [List.getElem?_set_ne hne] at hd hp
                                    exact ⟨hd, hp⟩
                                  · -- Future index: defer to IH.
                                    rcases hdisj x hx with h | h
                                    · left
                                      obtain ⟨hd, hp⟩ := h
                                      have hne : v.toNat ≠ x := by omega
                                      have hfrD :
                                          (distL.set v.toNat nd)[x]? =
                                            distL[x]? :=
                                        List.getElem?_set_ne hne
                                      have hfrP :
                                          (prevL.set v.toNat
                                            (BitVec.ofNat 32 u.toNat))[x]? =
                                            prevL[x]? :=
                                        List.getElem?_set_ne hne
                                      rw [hfrD] at hd
                                      rw [hfrP] at hp
                                      exact ⟨hd, hp⟩
                                    · right
                                      obtain ⟨oldm, dum, ndm, wm, holdm,
                                        hdum, hwm, hwne', hchkm, hltm,
                                        houtm, houtpm, heqm, hltm2⟩ := h
                                      have hfrU :
                                          (distL.set v.toNat nd)[u.toNat]? =
                                            distL[u.toNat]? :=
                                        List.getElem?_set_ne hneUV
                                      rw [hfrU] at hdum
                                      have hddU : dum = du :=
                                        Option.some_inj.mp
                                          (hdum.symm.trans hgetU)
                                      have hne : v.toNat ≠ x := by omega
                                      have hfrD :
                                          (distL.set v.toNat nd)[x]? =
                                            distL[x]? :=
                                        List.getElem?_set_ne hne
                                      rw [hfrD] at holdm
                                      exact ⟨oldm, dum, ndm, wm, holdm,
                                        congrArg some hddU.symm, hwm, hwne',
                                        hchkm, hltm, houtm, houtpm, heqm,
                                        hltm2⟩
                              · -- Frozen: settled skips the update gates.
                                intro x hx hne0
                                by_cases hxv : x = v.toNat
                                · subst hxv
                                  exact absurd
                                    (show doneL[v.toNat]? =
                                      some (BitVec.ofNat 32 0) from by
                                      rw [hgetO, hd0]) hne0
                                · have hne : v.toNat ≠ x := by omega
                                  have hfrD :
                                      (distL.set v.toNat nd)[x]? =
                                        distL[x]? :=
                                    List.getElem?_set_ne hne
                                  have hfrP :
                                      (prevL.set v.toNat
                                        (BitVec.ofNat 32 u.toNat))[x]? =
                                        prevL[x]? :=
                                    List.getElem?_set_ne hne
                                  obtain ⟨hd, hp⟩ := hfrz x hx hne0
                                  rw [hfrD] at hd
                                  rw [hfrP] at hp
                                  exact ⟨hd, hp⟩
                              · -- Firing inputs match the update values.
                                intro x oldI duI wI ndI hvx hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
                                by_cases hjx : v.toNat = x
                                · subst hjx
                                  have eDU : du = duI := Option.some_inj.mp hxU
                                  have eW : wI = w := by
                                    rw [← huv] at hxM
                                    exact Option.some_inj.mp (hxM.symm.trans hgetM)
                                  have hndEq : ndI = nd := by
                                    rw [← eDU, eW] at hxChk
                                    have hchkU : checkedAddI32 du w = .ok nd := by
                                      have h := hchk
                                      rw [← hdu2] at h
                                      exact h
                                    have h := hxChk.symm.trans hchkU
                                    injection h
                                  have hlt1 : v.toNat < (v + 1).toNat := by omega
                                  obtain ⟨hdP, hpP⟩ := hpre v.toNat hlt1
                                  rw [hndEq]
                                  simp only [List.getElem?_set_self hlenV] at hdP
                                  simp only [List.getElem?_set_self hlenPV] at hpP
                                  exact ⟨hdP, hpP⟩
                                · have hle : (v + 1).toNat ≤ x := by omega
                                  have hmidU : (distL.set v.toNat nd)[u.toNat]? =
                                      distL[u.toNat]? :=
                                    -- The update fires at `v ≠ u` (`hneUV`),
                                    -- so `u` is untouched.
                                    List.getElem?_set_ne hneUV
                                  have eDU : du = duI := Option.some_inj.mp hxU
                                  have hne : v.toNat ≠ x := by omega
                                  have hfrX : (distL.set v.toNat nd)[x]? =
                                      distL[x]? :=
                                    List.getElem?_set_ne hne
                                  exact hIHC x oldI duI wI ndI hle hxn
                                    (by rw [hfrX]; exact hxOld)
                                    (by rw [hmidU, ← eDU]; exact hgetU)
                                    hxM hxne hxDone hxUne hxChk hxSlt
                        · -- `slt` false: same lists, IH lifts directly.
                          have hsltF : (nd.slt dv) = false :=
                            Bool.eq_false_of_ne_true hslt
                          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL
                              doneL n u v =
                              dijkstraRelaxFwd F mL distL prevL doneL n u
                                (v + 1) := by
                            simp only [dijkstraRelaxFwd, hult, hgetM, hweqT,
                              hgetO, hdeqT, hgetU, huneT, hgetU2, hchk', hgetV,
                              hsltF, Bool.false_eq_true, ite_true, ite_false]
                          rw [hfwd1] at hfwd
                          -- Restore the goal form rewritten by the `hgetU`
                          -- match, then narrow the IH prefix to `v`.
                          rw [← hgetU]
                          have hih := ih distL prevL (v + 1) hdistlen hprevlen
                            hbound distL' prevL' v' hfwd
                          obtain ⟨hlenD2, hlenP2, hpre, hmono, hdisj,
                            hfrz, hIHC⟩ := hih
                          refine ⟨hlenD2, hlenP2, ?_, hmono, hdisj, hfrz, ?_⟩
                          intro x hx
                          exact hpre x (by omega)
                          · -- Firing inputs force the update (contra: skip leg).
                            intro x oldI duI wI ndI hvx hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
                            by_cases hjx : v.toNat = x
                            · subst hjx
                              have eDU : du = duI :=
                                Option.some_inj.mp (hgetU.symm.trans hxU)
                              have eW : wI = w := by
                                rw [← huv] at hxM
                                exact Option.some_inj.mp (hxM.symm.trans hgetM)
                              have holdV : oldI = dv := Option.some_inj.mp (hxOld.symm.trans hgetV)
                              have eND : ndI = nd := by
                                have eDU2 : duI = du2 := eDU.symm.trans hdu2
                                rw [eDU2, eW] at hxChk
                                have h := hxChk.symm.trans hchk
                                injection h
                              rw [eND, holdV] at hxSlt
                              rw [hsltF] at hxSlt
                              nomatch hxSlt
                            · have hle : (v + 1).toNat ≤ x := by omega
                              exact hIHC x oldI duI wI ndI hle hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
                · -- `du` is `INF`: same lists, IH lifts directly.
                  have huneF : (du != dijkstraInf) = false :=
                    Bool.eq_false_of_ne_true hune
                  have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL
                      n u v =
                      dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
                    simp only [dijkstraRelaxFwd, hult, hgetM, hweqT, hgetO,
                      hdeqT, hgetU, huneF, Bool.false_eq_true,
                      ite_true, ite_false]
                  rw [hfwd1] at hfwd
                  rw [← hgetU]
                  have hih := ih distL prevL (v + 1) hdistlen hprevlen
                    hbound distL' prevL' v' hfwd
                  obtain ⟨hlenD2, hlenP2, hpre, hmono, hdisj, hfrz, hIHC⟩ := hih
                  refine ⟨hlenD2, hlenP2, ?_, hmono, hdisj, hfrz, ?_⟩
                  intro x hx
                  exact hpre x (by omega)
                  · -- Firing inputs force the update (contra: skip leg).
                    intro x oldI duI wI ndI hvx hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
                    by_cases hjx : v.toNat = x
                    · subst hjx
                      have eDU : du = duI :=
                        Option.some_inj.mp (hgetU.symm.trans hxU)
                      rw [← eDU] at hxUne
                      exact absurd (by simpa using huneF) hxUne
                    · have hle : (v + 1).toNat ≤ x := by omega
                      exact hIHC x oldI duI wI ndI hle hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
            · -- `done` nonzero: same lists, IH lifts directly.
              have hdeqF : (d == (BitVec.ofNat 32 0)) = false :=
                Bool.eq_false_of_ne_true hdeq
              have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
                  dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
                simp only [dijkstraRelaxFwd, hult, hgetM, hweqT, hgetO, hdeqF,
                  Bool.false_eq_true, ite_true, ite_false]
              rw [hfwd1] at hfwd
              have hih := ih distL prevL (v + 1) hdistlen hprevlen
                hbound distL' prevL' v' hfwd
              obtain ⟨hlenD2, hlenP2, hpre, hmono, hdisj, hfrz, hIHC⟩ := hih
              refine ⟨hlenD2, hlenP2, ?_, hmono, hdisj, hfrz, ?_⟩
              intro x hx
              exact hpre x (by omega)
              · -- Firing inputs force the update (contra: skip leg).
                intro x oldI duI wI ndI hvx hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
                by_cases hjx : v.toNat = x
                · subst hjx
                  have h00 : (BitVec.ofNat 32 0) = d :=
                    Option.some_inj.mp (hxDone.symm.trans hgetO)
                  rw [← h00] at hdeqF
                  simp at hdeqF
                · have hle : (v + 1).toNat ≤ x := by omega
                  exact hIHC x oldI duI wI ndI hle hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
        · -- `w = 0`: same lists, IH lifts directly.
          have hweqF : (w != (BitVec.ofNat 32 0)) = false :=
            Bool.eq_false_of_ne_true hweq
          have hfwd1 : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
              dijkstraRelaxFwd F mL distL prevL doneL n u (v + 1) := by
            simp only [dijkstraRelaxFwd, hult, hgetM, hweqF,
              Bool.false_eq_true, ite_true, ite_false]
          rw [hfwd1] at hfwd
          have hih := ih distL prevL (v + 1) hdistlen hprevlen
            hbound distL' prevL' v' hfwd
          obtain ⟨hlenD2, hlenP2, hpre, hmono, hdisj, hfrz, hIHC⟩ := hih
          refine ⟨hlenD2, hlenP2, ?_, hmono, hdisj, hfrz, ?_⟩
          intro x hx
          exact hpre x (by omega)
          · -- Firing inputs force the update (contra: skip leg).
            intro x oldI duI wI ndI hvx hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
            by_cases hjx : v.toNat = x
            · subst hjx
              rw [← huv] at hxM
              have hww : wI = w := Option.some_inj.mp (hxM.symm.trans hgetM)
              rw [hww] at hxne
              exact absurd (by simpa using hweqF) hxne
            · have hle : (v + 1).toNat ≤ x := by omega
              exact hIHC x oldI duI wI ndI hle hxn hxOld hxU hxM hxne hxDone hxUne hxChk hxSlt
    · -- Loop exit: everything unchanged.
      have hultF : (v.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraRelaxFwd (F + 1) mL distL prevL doneL n u v =
          .ok (distL, prevL, v) := by
        simp only [dijkstraRelaxFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h3 : (distL, prevL, v) = (distL', prevL', v') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      refine ⟨hdistlen, hprevlen, fun x _ => ⟨rfl, rfl⟩, ?_,
        fun x _ => Or.inl ⟨rfl, rfl⟩, fun x _ _ => ⟨rfl, rfl⟩, ?_⟩
      intro x d d' _ h1 h2
      have h : d = d' := Option.some_inj.mp (h1.symm.trans h2)
      subst h
      exact Nat.le_refl _
      -- Firing needs `v ≤ x < n`, impossible past the exit.
      intro x _ _ _ _ hvx hxn _ _ _ _ _ _ _ _
      have hnge : ¬ v.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      exact absurd (show v.toNat < n.toNat by omega) hnge

/-- Setting an index from predicate-false to predicate-true grows the
    filter by one. -/
theorem filter_set_one {l : List (BitVec 32)} {i : Nat} {a : BitVec 32}
    (hi : i < l.length)
    (hold : ∀ x, l[i]? = some x → (x == (BitVec.ofNat 32 1)) = false)
    (hnew : (a == (BitVec.ofNat 32 1)) = true) :
    ((l.set i a).filter (· == (BitVec.ofNat 32 1))).length =
      (l.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    match hi' : i with
    | 0 =>
      have hset : (y :: ys).set 0 a = a :: ys := rfl
      have hy0 : (y :: ys)[0]? = some y := rfl
      have holdy : (y == (BitVec.ofNat 32 1)) = false := hold y (by rw [hy0])
      have e1 : ((a :: ys).filter (· == (BitVec.ofNat 32 1))).length =
          (ys.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
        simp [List.filter_cons, hnew]
      have e2 : ((y :: ys).filter (· == (BitVec.ofNat 32 1))).length =
          (ys.filter (· == (BitVec.ofNat 32 1))).length := by
        simp [List.filter_cons, holdy]
      rw [hset, e1, e2]
    | i + 1 =>
      have hset : (y :: ys).set (i + 1) a = y :: ys.set i a := rfl
      have hget : (y :: ys)[i + 1]? = ys[i]? := rfl
      have hiT : i < ys.length := by simp at hi; omega
      have holdT : ∀ x, ys[i]? = some x →
          (x == (BitVec.ofNat 32 1)) = false := by
        intro x hx
        exact hold x (by rw [hget]; exact hx)
      have hih := ih hiT holdT
      rw [hset]
      by_cases hpy : (y == (BitVec.ofNat 32 1)) = true
      · have e1 : ((y :: ys.set i a).filter
            (· == (BitVec.ofNat 32 1))).length =
            ((ys.set i a).filter (· == (BitVec.ofNat 32 1))).length + 1 := by
          simp [List.filter_cons, hpy]
        have e2 : ((y :: ys).filter
            (· == (BitVec.ofNat 32 1))).length =
            (ys.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
          simp [List.filter_cons, hpy]
        omega
      · have e1 : ((y :: ys.set i a).filter
            (· == (BitVec.ofNat 32 1))).length =
            ((ys.set i a).filter (· == (BitVec.ofNat 32 1))).length := by
          simp [List.filter_cons, hpy]
        have e2 : ((y :: ys).filter
            (· == (BitVec.ofNat 32 1))).length =
            (ys.filter (· == (BitVec.ofNat 32 1))).length := by
          simp [List.filter_cons, hpy]
        omega

/-- A filter that keeps everything witnesses the predicate everywhere. -/
theorem filter_all_of_length_eq {l : List (BitVec 32)}
    {p : BitVec 32 → Bool}
    (h : (l.filter p).length = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    have hle := List.length_filter_le p ys
    by_cases hpy : p y = true
    · have h1 : ((y :: ys).filter p).length =
          (ys.filter p).length + 1 := by
        simp [List.filter_cons, hpy]
      have h3 : (ys.filter p).length = ys.length := by
        simp at h; omega
      intro x hx
      simp at hx
      rcases hx with rfl | hmem
      · exact hpy
      · exact ih h3 x hmem
    · have h1 : ((y :: ys).filter p).length =
          (ys.filter p).length := by
        simp [List.filter_cons, hpy]
      simp at h
      have hF : False := by omega
      exact hF.elim

/-- Settled-set invariant at outer-loop head. All clauses are over
    `BitVec 32` reads; `n`/`src`/`mL` never change. `settled` counts
    the `done = 1` entries. -/
def DijkstraInv (mL distL prevL doneL : List (BitVec 32))
    (n src settled : BitVec 64) : Prop :=
  distL.length = n.toNat ∧ prevL.length = n.toNat ∧ doneL.length = n.toNat ∧
  mL.length = n.toNat * n.toNat ∧
  src.toNat < n.toNat ∧
  distL[src.toNat]? = some (BitVec.ofNat 32 0) ∧
  (∀ (x : Nat) (d : BitVec 32),
    distL[x]? = some d → d.toNat ≤ dijkstraInf.toNat) ∧
  (∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
    w = (BitVec.ofNat 32 0) ∨ (1 ≤ w.toNat ∧ w.toNat ≤ 99)) ∧
  (∀ x, x < n.toNat → doneL[x]? = some (BitVec.ofNat 32 0) ∨
    doneL[x]? = some (BitVec.ofNat 32 1)) ∧
  (∀ s t ds dt, s < n.toNat → t < n.toNat →
    doneL[s]? = some (BitVec.ofNat 32 1) →
    doneL[t]? = some (BitVec.ofNat 32 0) →
    distL[s]? = some ds → distL[t]? = some dt → ds.toNat ≤ dt.toNat) ∧
  (∀ s ds, s < n.toNat → doneL[s]? = some (BitVec.ofNat 32 1) →
    distL[s]? = some ds → ∀ v, v < n.toNat → ∀ w, mL[s * n.toNat + v]? =
      some w → w ≠ (BitVec.ofNat 32 0) → ∃ dv, distL[v]? = some dv ∧
      dv.toNat ≤ ds.toNat + w.toNat) ∧
  (∀ v dv, v < n.toNat → v ≠ src.toNat → doneL[v]? = some (BitVec.ofNat 32 1) →
    distL[v]? = some dv →
    dv ≠ dijkstraInf → ∃ p du w, prevL[v]? = some p ∧ p.toNat < n.toNat ∧
    distL[p.toNat]? = some du ∧ mL[p.toNat * n.toNat + v]? = some w ∧
    du.toNat + w.toNat = dv.toNat ∧ du.toNat < dv.toNat) ∧
  (∀ v dv, v < n.toNat → v ≠ src.toNat → doneL[v]? = some (BitVec.ofNat 32 0) →
    distL[v]? = some dv →
    dv ≠ dijkstraInf → ∃ s du w, s < n.toNat ∧
    doneL[s]? = some (BitVec.ofNat 32 1) ∧ distL[s]? = some du ∧
    prevL[v]? = some (BitVec.ofNat 32 s) ∧
    mL[s * n.toNat + v]? = some w ∧
    du.toNat + w.toNat = dv.toNat ∧ du.toNat < dv.toNat) ∧
  (∀ (s : Nat) (ds : BitVec 32), doneL[s]? = some (BitVec.ofNat 32 1) →
    distL[s]? = some ds →
    ds.toNat ≤ 99 * (doneL.filter (· == (BitVec.ofNat 32 1))).length) ∧
  settled.toNat = (doneL.filter (· == (BitVec.ofNat 32 1))).length

/-- One outer round preserves the invariant: settling the minimal
    unsettled vertex and relaxing from it maintains lengths, bounds,
    `src`, the settled/unsettled order, coverage, tight predecessors,
    and the settled count. -/
theorem dijkstraRound_invariant (mL distL prevL doneL : List (BitVec 32))
    (n src settled u' : BitVec 64) (best' : BitVec 32)
    (distR prevR : List (BitVec 32))
    (hInv : DijkstraInv mL distL prevL doneL n src settled)
    (hn64 : n.toNat ≤ 64) (hltS : settled.toNat < n.toNat)
    (hu' : u'.toNat < n.toNat)
    (hdone0 : doneL[u'.toNat]? = some (BitVec.ofNat 32 0))
    (hdistU : distL[u'.toNat]? = some best')
    (hfin : best'.toNat < dijkstraInf.toNat)
    (hminN : ∀ t dt, t < n.toNat → doneL[t]? = some (BitVec.ofNat 32 0) →
      distL[t]? = some dt → best'.toNat ≤ dt.toNat)
    (hR : distR.length = n.toNat ∧ prevR.length = n.toNat ∧
      (∀ x, x < (0 : BitVec 64).toNat → distR[x]? = distL[x]? ∧
        prevR[x]? = prevL[x]?) ∧
      (∀ (x : Nat) (d d' : BitVec 32), x < n.toNat →
        distL[x]? = some d → distR[x]? = some d' → d'.toNat ≤ d.toNat) ∧
      (∀ x, x < n.toNat →
        (distR[x]? = distL[x]? ∧ prevR[x]? = prevL[x]?) ∨
        (∃ (old : BitVec 32) (du : BitVec 32) (nd : BitVec 32)
          (w : BitVec 32),
          distL[x]? = some old ∧ distL[u'.toNat]? = some du ∧
          mL[u'.toNat * n.toNat + x]? = some w ∧ w ≠ (BitVec.ofNat 32 0) ∧
          checkedAddI32 du w = .ok nd ∧ nd.toNat < old.toNat ∧
          distR[x]? = some nd ∧
          prevR[x]? = some (BitVec.ofNat 32 u'.toNat) ∧
          du.toNat + w.toNat = nd.toNat ∧ du.toNat < nd.toNat)) ∧
      (∀ x, x < n.toNat →
        (doneL.set u'.toNat (BitVec.ofNat 32 1))[x]? ≠ some (BitVec.ofNat 32 0) →
        distR[x]? = distL[x]? ∧ prevR[x]? = prevL[x]?) ∧
      (∀ (x : Nat) (old du w nd : BitVec 32), (0 : BitVec 64).toNat ≤ x →
        x < n.toNat → distL[x]? = some old →
        distL[u'.toNat]? = some du →
        mL[u'.toNat * n.toNat + x]? = some w → w ≠ (BitVec.ofNat 32 0) →
        (doneL.set u'.toNat (BitVec.ofNat 32 1))[x]? =
          some (BitVec.ofNat 32 0) → du ≠ dijkstraInf →
        checkedAddI32 du w = .ok nd → (nd.slt old) = true →
        distR[x]? = some nd ∧
          prevR[x]? = some (BitVec.ofNat 32 u'.toNat))) :
    DijkstraInv mL distR prevR (doneL.set u'.toNat (BitVec.ofNat 32 1))
      n src (settled + 1) := by
  obtain ⟨hlenD, hlenP, hlenO, hmlen, hsrcB, hsrc, hbnd, hwd, h01, hord,
    hcov, htightS, htightU, hsmall, hcount⟩ := hInv
  obtain ⟨hlenRD, hlenRP, hpreR, hmonoR, hdisjR, hfrzR, hfireR⟩ := hR
  have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
  have hz : (0 : BitVec 64).toNat = 0 := by decide
  have hexD : ∀ x, x < n.toNat → ∃ d, distL[x]? = some d ∧
      d.toNat ≤ dijkstraInf.toNat := by
    intro x hx
    have hlt : x < distL.length := by rw [hlenD]; exact hx
    exact ⟨_, List.getElem?_eq_getElem hlt,
      hbnd _ _ (List.getElem?_eq_getElem hlt)⟩
  have hplusS : (settled + 1).toNat = settled.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have hset1 : (doneL.set u'.toNat (BitVec.ofNat 32 1))[u'.toNat]? =
      some (BitVec.ofNat 32 1) :=
    List.getElem?_set_self (by rw [hlenO]; exact hu')
  have hUne0 : (doneL.set u'.toNat
      (BitVec.ofNat 32 1))[u'.toNat]? ≠ some (BitVec.ofNat 32 0) := by
    rw [hset1]
    decide
  have hfzU : distR[u'.toNat]? = distL[u'.toNat]? := (hfrzR u'.toNat hu' hUne0).1
  have hdistRU : distR[u'.toNat]? = some best' := by
    rw [hfzU]; exact hdistU
  refine ⟨hlenRD, hlenRP, ?_, hmlen, hsrcB, ?_, ?_, hwd, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- Lengths survive the `settle` write.
    rw [List.length_set]; exact hlenO
  · -- `src` is never improved (`nd < 0` is impossible).
    rcases hdisjR src.toNat hsrcB with h | h
    · obtain ⟨h1, _⟩ := h
      rw [h1]; exact hsrc
    · obtain ⟨old, du, nd, w, hold, hduR, hmw, hwne, hchk, hlt, hout,
        houtP, heq, hlt2⟩ := h
      have h0 : (BitVec.ofNat 32 0) = old :=
        Option.some_inj.mp (hsrc.symm.trans hold)
      exfalso
      have h0N : old.toNat = 0 := congrArg BitVec.toNat h0.symm
      omega
  · -- Bounds: relax only decreases.
    intro x d hx
    by_cases hxn : x < n.toNat
    · obtain ⟨d0, hd0, hb0⟩ := hexD x hxn
      exact Nat.le_trans (hmonoR x d0 d hxn hd0 hx) hb0
    · have hnone : distR[x]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [hlenRD]; omega)
      rw [hnone] at hx
      nomatch hx
  · -- Every index is `0` or `1`.
    intro x hx
    by_cases hxu : x = u'.toNat
    · subst hxu
      right
      exact List.getElem?_set_self (by rw [hlenO]; exact hu')
    · have hfr : (doneL.set u'.toNat (BitVec.ofNat 32 1))[x]? =
          doneL[x]? :=
        List.getElem?_set_ne (by omega)
      rcases h01 x hx with h | h
      · left
        rw [hfr]; exact h
      · right
        rw [hfr]; exact h
  · -- Settled labels stay below unsettled ones.
    intro s t ds dt hs ht hs1 ht0 hsD htD
    by_cases htu : t = u'.toNat
    · subst htu
      have hcontra : (BitVec.ofNat 32 1) = (BitVec.ofNat 32 0) := by
        have h := ht0
        rw [hset1] at h
        exact Option.some_inj.mp h
      exact absurd hcontra (by decide)
    · have hfrT : (doneL.set u'.toNat (BitVec.ofNat 32 1))[t]? =
          doneL[t]? :=
        List.getElem?_set_ne (by omega)
      rw [hfrT] at ht0
      rcases hdisjR t ht with h | h
      · -- `t` untouched: minimality and the head order.
        obtain ⟨hdT, _⟩ := h
        rw [hdT] at htD
        by_cases hsu : s = u'.toNat
        · subst hsu
          rw [hfzU] at hsD
          have hdsB : ds = best' :=
            Option.some_inj.mp (hsD.symm.trans hdistU)
          have hle := hminN t dt ht ht0 htD
          rw [hdsB]
          exact hle
        · have hne0 : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
              some (BitVec.ofNat 32 0) := by
            rw [hs1]
            decide
          have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
              doneL[s]? :=
            List.getElem?_set_ne (by omega)
          have hs1h : doneL[s]? = some (BitVec.ofNat 32 1) :=
            hfrS.symm.trans hs1
          have hfzS := (hfrzR s hs hne0).1
          rw [hfzS] at hsD
          exact hord s t ds dt hs ht hs1h ht0 hsD htD
      · -- `t` improved: the update stays above every settled label.
        obtain ⟨oldm, dum, ndm, wm, holdm, hdum, hwm, hwne', hchkm, hltm,
          houtm, houtpm, heqm, hltm2⟩ := h
        have hndD : ndm = dt := Option.some_inj.mp (houtm.symm.trans htD)
        by_cases hsu : s = u'.toNat
        · subst hsu
          have hdsB : ds = best' := by
            rw [hfzU] at hsD
            exact Option.some_inj.mp (hsD.symm.trans hdistU)
          have hdutB : dum = best' :=
            Option.some_inj.mp (hdum.symm.trans hdistU)
          rw [hdsB, ← hndD, ← heqm, ← hdutB]
          exact Nat.le_add_right _ _
        · have hne0 : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
              some (BitVec.ofNat 32 0) := by
            rw [hs1]
            decide
          have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
              doneL[s]? :=
            List.getElem?_set_ne (by omega)
          have hs1h : doneL[s]? = some (BitVec.ofNat 32 1) :=
            hfrS.symm.trans hs1
          have hfzS := (hfrzR s hs hne0).1
          rw [hfzS] at hsD
          have hkey : ds.toNat ≤ best'.toNat :=
            hord s u'.toNat ds best' hs hu' hs1h hdone0 hsD hdistU
          have hdutB : dum = best' :=
            Option.some_inj.mp (hdum.symm.trans hdistU)
          have hdutBN : dum.toNat = best'.toNat := congrArg BitVec.toNat hdutB
          rw [← hndD, ← heqm]
          omega
  · -- Coverage from settled vertices.
    intro s ds hs hs1 hsD v hv w hmw hwne
    by_cases hsu : s = u'.toNat
    · -- New coverage: re-trace the relax scan at `v`.
      subst hsu
      rw [hfzU] at hsD
      have hdsB : ds = best' := Option.some_inj.mp (hsD.symm.trans hdistU)
      have h31 : dijkstraInf.toNat < 2 ^ 31 := dijkstraInf_lt_2p31
      have hI9 : dijkstraInf.toNat = 1000000000 := dijkstraInf_nat
      by_cases heqV : v = u'.toNat
      · -- Same vertex: the new settled label is exactly `best'`.
        rw [heqV]
        exact ⟨best', hdistRU, by rw [hdsB]; exact Nat.le_add_right _ _⟩
      · -- Different vertex: `done` is frozen, re-trace the scan at `v`.
        have hneV : u'.toNat ≠ v := fun h => heqV h.symm
        have hfrV : (doneL.set u'.toNat (BitVec.ofNat 32 1))[v]? =
          doneL[v]? :=
        List.getElem?_set_ne hneV
        have hidxB : u'.toNat * n.toNat + v < mL.length := by
            rw [hmlen]
            have e1 : u'.toNat + 1 ≤ n.toNat := by omega
            calc u'.toNat * n.toNat + v
                < (u'.toNat + 1) * n.toNat := by
                  have h1 : (u'.toNat + 1) * n.toNat =
                      u'.toNat * n.toNat + n.toNat := by
                    rw [Nat.add_mul, Nat.one_mul]
                  omega
              _ ≤ n.toNat * n.toNat := Nat.mul_le_mul e1 (Nat.le_refl _)
        match hgetMv : mL[u'.toNat * n.toNat + v]? with
        | none =>
          have hle := List.getElem?_eq_none_iff.mp hgetMv
          omega
        | some wv =>
          have hww : wv = w := Option.some_inj.mp (hgetMv.symm.trans hmw)
          by_cases hweq : (wv != (BitVec.ofNat 32 0)) = true
          · have hweqT : (wv != (BitVec.ofNat 32 0)) = true := hweq
            have hwne' : wv ≠ (BitVec.ofNat 32 0) := bne_iff_ne.mp hweqT
            match hgetOv : doneL[v]? with
            | none =>
              have hle := List.getElem?_eq_none_iff.mp hgetOv
              rw [hlenO] at hle
              omega
            | some d₀ =>
              by_cases hdeq : (d₀ == (BitVec.ofNat 32 0)) = true
              · have hdeqT : (d₀ == (BitVec.ofNat 32 0)) = true := hdeq
                have hd0 : d₀ = BitVec.ofNat 32 0 := beq_iff_eq.mp hdeqT
                match hgetUv : distL[u'.toNat]? with
                | none =>
                  have hle := List.getElem?_eq_none_iff.mp hgetUv
                  rw [hlenD] at hle
                  omega
                | some du_rt =>
                  have hduRt : du_rt = best' :=
                    Option.some_inj.mp (hgetUv.symm.trans hdistU)
                  by_cases hune : (du_rt != dijkstraInf) = true
                  · have huneT : (du_rt != dijkstraInf) = true := hune
                    match hchkV : checkedAddI32 du_rt wv with
                    | .error _ =>
                      -- Overflow is impossible under the discipline.
                      have hduB : du_rt.toNat ≤ dijkstraInf.toNat :=
                        hbnd _ _ hgetUv
                      have hw99 : wv.toNat ≤ 99 := by
                        rcases hwd _ _ hgetMv with h0 | ⟨_, h99⟩
                        · exact absurd h0 hwne'
                        · exact h99
                      have hduI : du_rt.toInt = (du_rt.toNat : Int) :=
                        BitVec.toInt_eq_toNat_of_lt (by omega)
                      have hwI : wv.toInt = (wv.toNat : Int) :=
                        BitVec.toInt_eq_toNat_of_lt (by omega)
                      have hrg : inInt32Range (du_rt.toInt + wv.toInt) =
                          true := by
                        rw [inInt32Range_iff, hduI, hwI]
                        show (-(2 ^ 31) : Int) ≤ _ ∧ _ ≤ (2 ^ 31 - 1 : Int)
                        omega
                      have hok := checkedAddI32_ok _ _ hrg
                      rw [hok] at hchkV
                      nomatch hchkV
                    | .ok nd =>
                      have hduB : du_rt.toNat ≤ dijkstraInf.toNat :=
                        hbnd _ _ hgetUv
                      have hw99 : wv.toNat ≤ 99 := by
                        rcases hwd _ _ hgetMv with h0 | ⟨_, h99⟩
                        · exact absurd h0 hwne'
                        · exact h99
                      have heqND := (checkedAdd_nd_eq hchkV hduB hw99).1
                      match hgetVv : distL[v]? with
                      | none =>
                        have hle := List.getElem?_eq_none_iff.mp hgetVv
                        rw [hlenD] at hle
                        omega
                      | some oldV =>
                        by_cases hslt : (nd.slt oldV) = true
                        · -- Firing: the exact value via the spec.
                          have hsltT : (nd.slt oldV) = true := hslt
                          have hdone0V : doneL[v]? =
                              some (BitVec.ofNat 32 0) := by
                            rw [← hd0]; exact hgetOv
                          have hdone0V' :
                              (doneL.set u'.toNat (BitVec.ofNat 32 1))[v]? =
                              some (BitVec.ofNat 32 0) := by
                            rw [hfrV]; exact hdone0V
                          have hduNe : du_rt ≠ dijkstraInf :=
                            bne_iff_ne.mp huneT
                          have hzle : (0 : BitVec 64).toNat ≤ v := by
                            rw [hz]; exact Nat.zero_le _
                          have hNatM : mL[u'.toNat * n.toNat + v]? =
                              some wv :=
                            hgetMv
                          obtain ⟨hdF, -⟩ := hfireR v oldV du_rt wv nd hzle
                            hv hgetVv hgetUv hNatM hwne' hdone0V' hduNe hchkV
                            hsltT
                          exact ⟨nd, hdF, by
                            rw [← heqND, hduRt, hww, hdsB]
                            omega⟩
                        · -- No improvement: monotone plus the head bound.
                          have hsltF : (nd.slt oldV) = false :=
                            Bool.eq_false_of_ne_true hslt
                          have hltR : v < distR.length := by
                            rw [hlenRD]; exact hv
                          obtain ⟨dv1, hdv1⟩ : ∃ d, distR[v]? = some d :=
                            ⟨_, List.getElem?_eq_getElem hltR⟩
                          have hle1 := hmonoR v oldV dv1 hv hgetVv hdv1
                          have hOV31 : oldV.toNat < 2 ^ 31 := by
                            have h1 := hbnd _ _ hgetVv
                            have h2 := dijkstraInf_lt_2p31
                            omega
                          have hND31 : nd.toNat < 2 ^ 31 :=
                            (checkedAdd_nd_eq hchkV hduB hw99).2
                          have h3 := bv_slt_toNat hND31 hOV31
                          rw [hsltF] at h3
                          have hnge : ¬ nd.toNat < oldV.toNat :=
                            of_decide_eq_false h3.symm
                          have hle2 : oldV.toNat ≤ nd.toNat := by omega
                          have hduN : du_rt.toNat = best'.toNat :=
                            congrArg BitVec.toNat hduRt
                          have hwN : wv.toNat = w.toNat :=
                            congrArg BitVec.toNat hww
                          have hdsN : ds.toNat = best'.toNat :=
                            congrArg BitVec.toNat hdsB
                          exact ⟨dv1, hdv1, by omega⟩
                  · -- `du` is `INF`: contradicts the hit.
                    have huneF : (du_rt != dijkstraInf) = false :=
                      Bool.eq_false_of_ne_true hune
                    have hduI : du_rt = dijkstraInf := by simpa using huneF
                    have hBI : best' = dijkstraInf := hduRt.symm.trans hduI
                    have hBIN : best'.toNat = dijkstraInf.toNat :=
                      congrArg BitVec.toNat hBI
                    omega
              · -- `done` nonzero: settled, use the order.
                have hne0 : d₀ ≠ (BitVec.ofNat 32 0) := by
                  intro h0
                  rw [h0] at hdeq
                  simp at hdeq
                have hdone1v : doneL[v]? =
                    some (BitVec.ofNat 32 1) := by
                  rcases h01 v hv with h | h
                  · have hdd : d₀ = BitVec.ofNat 32 0 :=
                      Option.some_inj.mp (hgetOv.symm.trans h)
                    exact absurd hdd hne0
                  · exact h
                obtain ⟨dv0, hdv0, _⟩ := hexD v hv
                have hkey : dv0.toNat ≤ best'.toNat :=
                  hord v u'.toNat dv0 best' hv hu' hdone1v hdone0 hdv0 hdistU
                have hltR : v < distR.length := by
                  rw [hlenRD]; exact hv
                obtain ⟨dvR, hdvR⟩ : ∃ d, distR[v]? = some d :=
                  ⟨_, List.getElem?_eq_getElem hltR⟩
                have hmR := hmonoR v dv0 dvR hv hdv0 hdvR
                have hdsBN : ds.toNat = best'.toNat := congrArg BitVec.toNat hdsB
                exact ⟨dvR, hdvR, by omega⟩
          · -- `w = 0`: contradicts the edge premise.
            have hweqF : (wv != (BitVec.ofNat 32 0)) = false :=
              Bool.eq_false_of_ne_true hweq
            have hw0 : wv = BitVec.ofNat 32 0 := by simpa using hweqF
            rw [hww] at hw0
            exact absurd hw0 hwne
    · -- Old coverage persists by monotonicity.
      have hne0 : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
          some (BitVec.ofNat 32 0) := by
        rw [hs1]
        decide
      have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
          doneL[s]? :=
        List.getElem?_set_ne (by omega)
      have hs1h : doneL[s]? = some (BitVec.ofNat 32 1) :=
        hfrS.symm.trans hs1
      have hfzS := (hfrzR s hs hne0).1
      rw [hfzS] at hsD
      have hltR : v < distR.length := by
        rw [hlenRD]; exact hv
      obtain ⟨dv1, hdv1⟩ : ∃ d, distR[v]? = some d :=
        ⟨_, List.getElem?_eq_getElem hltR⟩
      obtain ⟨dv0, hdv0, hle0⟩ := hcov s ds hs hs1h hsD v hv w hmw hwne
      have hmR := hmonoR v dv0 dv1 hv hdv0 hdv1
      exact ⟨dv1, hdv1, Nat.le_trans hmR hle0⟩
  · -- Settled labels keep tight predecessors.
    intro v dv hv hneV hs1 hdv hfin
    by_cases hsv : v = u'.toNat
    · -- Newly settled: the head `tightU` supplies the predecessor.
      subst hsv
      have hfinB : best' ≠ dijkstraInf := by
        intro hcon
        have hBIN : best'.toNat = dijkstraInf.toNat := congrArg BitVec.toNat hcon
        omega
      obtain ⟨s, du, w, hsLt, hs1, hsD, hps, hmw, heq, hlt⟩ :=
        htightU u'.toNat best' hu' hneV hdone0 hdistU hfinB
      have hneSU : s ≠ u'.toNat := by
        intro hcon
        rw [hcon, hdone0] at hs1
        simp at hs1
      have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
          doneL[s]? :=
        List.getElem?_set_ne (by omega)
      have hneS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
          some (BitVec.ofNat 32 0) := by
        rw [hfrS, hs1]
        decide
      have hfzS := (hfrzR s hsLt hneS).1
      have hfzP := (hfrzR u'.toNat hu' hUne0).2
      have hdvB : dv = best' := Option.some_inj.mp (hdv.symm.trans hdistRU)
      have hsN : (BitVec.ofNat 32 s).toNat = s := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have h1 := BitVec.isLt n; omega)
      refine ⟨BitVec.ofNat 32 s, du, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfzP]; exact hps
      · rw [hsN]; exact hsLt
      · rw [hsN, hfzS]; exact hsD
      · simp only [hsN]
        exact hmw
      · rw [hdvB]; exact heq
      · rw [hdvB]; exact hlt
    · -- Old settled: predecessors cannot improve past the key bound.
      have hfrV : (doneL.set u'.toNat (BitVec.ofNat 32 1))[v]? =
          doneL[v]? :=
        List.getElem?_set_ne (by omega)
      have hs1h : doneL[v]? = some (BitVec.ofNat 32 1) := by
        rw [← hfrV]; exact hs1
      have hfzV := (hfrzR v hv (by rw [hs1]; decide)).1
      have hfzVP := (hfrzR v hv (by rw [hs1]; decide)).2
      rw [hfzV] at hdv
      obtain ⟨p, du, w, hpP, hpLt, hduP, hmwP, heqP, hltP⟩ :=
        htightS v dv hv hneV hs1h hdv hfin
      rcases hdisjR p.toNat hpLt with h | h
      · -- Predecessor frozen: tightness persists.
        obtain ⟨hdP, _⟩ := h
        exact ⟨p, du, w, by rw [hfzVP]; exact hpP, hpLt,
          by rw [hdP]; exact hduP, hmwP, heqP, hltP⟩
      · -- Predecessor improved: contradicts the key bound.
        obtain ⟨oldm, dum, ndm, wm, holdm, hdum, hwm, hwne', hchkm, hltm,
          houtm, houtpm, heqm, hltm2⟩ := h
        have holdD : oldm = du := Option.some_inj.mp (holdm.symm.trans hduP)
        have hduM : dum = best' := Option.some_inj.mp (hdum.symm.trans hdistU)
        have hkey : dv.toNat ≤ best'.toNat :=
          hord v u'.toNat dv best' hv hu' hs1h hdone0 hdv hdistU
        have hduN : dum.toNat = best'.toNat := congrArg BitVec.toNat hduM
        have holdN : oldm.toNat = du.toNat := congrArg BitVec.toNat holdD
        exfalso
        omega
  · -- Unsettled finite labels stay tightly chained to settled ones.
    intro v dv hv hneV hdone0V hdv hfin
    have hnev : v ≠ u'.toNat := by
      intro hcon
      rw [hcon, hset1] at hdone0V
      simp at hdone0V
    have hfrV : (doneL.set u'.toNat (BitVec.ofNat 32 1))[v]? =
        doneL[v]? :=
      List.getElem?_set_ne (by omega)
    rw [hfrV] at hdone0V
    rcases hdisjR v hv with h | h
    · -- Untouched: the head chain persists (settled sources frozen).
      obtain ⟨hdV, hpV⟩ := h
      rw [hdV] at hdv
      obtain ⟨s, du, w, hsLt, hs1, hsD, hps, hmw, heq, hlt⟩ :=
        htightU v dv hv hneV hdone0V hdv hfin
      have hneSU : s ≠ u'.toNat := by
        intro hcon
        rw [hcon, hdone0] at hs1
        simp at hs1
      have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
          doneL[s]? :=
        List.getElem?_set_ne (by omega)
      have hneS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
          some (BitVec.ofNat 32 0) := by
        rw [hfrS, hs1]
        decide
      have hfzS := (hfrzR s hsLt hneS).1
      exact ⟨s, du, w, hsLt, by rw [hfrS]; exact hs1,
        by rw [hfzS]; exact hsD, by rw [hpV]; exact hps, hmw, heq, hlt⟩
    · -- Updated: the firing source is settled with tight values.
      obtain ⟨oldm, dum, ndm, wm, holdm, hdum, hwm, hwne', hchkm, hltm,
        houtm, houtpm, heqm, hltm2⟩ := h
      have hduM : dum = best' := Option.some_inj.mp (hdum.symm.trans hdistU)
      have hndD : ndm = dv := Option.some_inj.mp (houtm.symm.trans hdv)
      have heq' : best'.toNat + wm.toNat = dv.toNat := by
        rw [← hduM, ← hndD]; exact heqm
      have hlt' : best'.toNat < dv.toNat := by
        rw [← hduM, ← hndD]; exact hltm2
      exact ⟨u'.toNat, best', wm, hu', hset1, hdistRU, houtpm, hwm, heq',
        hlt'⟩
  · -- Settled labels stay small (bounded by `99` per settled vertex).
    intro s ds hs1 hsD
    by_cases hsu : s = u'.toNat
    · subst hsu
      rw [hfzU] at hsD
      have hdsB : ds = best' := Option.some_inj.mp (hsD.symm.trans hdistU)
      by_cases heq : u'.toNat = src.toNat
      · -- `src` itself: label `0`.
        have hdistU' : distL[src.toNat]? = some best' := by
          rw [heq] at hdistU
          exact hdistU
        have hbest0 : best' = BitVec.ofNat 32 0 :=
          Option.some_inj.mp (hdistU'.symm.trans hsrc)
        have hz0 : (BitVec.ofNat 32 0).toNat = 0 := by decide
        rw [hdsB, hbest0, hz0]
        exact Nat.zero_le _
      · have hfinB : best' ≠ dijkstraInf := by
          intro hcon
          have hBIN : best'.toNat = dijkstraInf.toNat := congrArg BitVec.toNat hcon
          omega
        obtain ⟨sv, duv, wv, hsLt, hs1v, hsDv, hpsv, hmwv, heqv, hltv⟩ :=
          htightU u'.toNat best' hu' heq hdone0 hdistU hfinB
        have hsmallS := hsmall sv duv hs1v hsDv
        have hwne : wv ≠ (BitVec.ofNat 32 0) := by
          intro hcon
          have hz0 : (BitVec.ofNat 32 0).toNat = 0 := by decide
          have h1 : duv.toNat = best'.toNat := by
            rw [hcon, hz0] at heqv
            omega
          omega
        have hw99 : wv.toNat ≤ 99 := by
          rcases hwd _ _ hmwv with h0 | ⟨_, h99⟩
          · exact absurd h0 hwne
          · exact h99
        have hflt : ((doneL.set u'.toNat (BitVec.ofNat 32 1)).filter
            (· == (BitVec.ofNat 32 1))).length =
            (doneL.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
          apply filter_set_one
          · rw [hlenO]; exact hu'
          · intro x hx
            rw [hdone0] at hx
            injection hx with h
            rw [← h]
            decide
          · decide
        rw [hdsB, ← heqv, hflt]
        omega
    · have hne0 : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? ≠
        some (BitVec.ofNat 32 0) := by
        rw [hs1]
        decide
      have hfrS : (doneL.set u'.toNat (BitVec.ofNat 32 1))[s]? =
          doneL[s]? :=
        List.getElem?_set_ne (by omega)
      have hs1h : doneL[s]? = some (BitVec.ofNat 32 1) := hfrS.symm.trans hs1
      have hs : s < n.toNat := by
        rw [← hlenO]; exact dijkstraGetElem_some_lt hs1h
      have hfzS := (hfrzR s hs hne0).1
      rw [hfzS] at hsD
      have hle := hsmall s ds hs1h hsD
      have hflt : ((doneL.set u'.toNat (BitVec.ofNat 32 1)).filter
          (· == (BitVec.ofNat 32 1))).length =
          (doneL.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
        apply filter_set_one
        · rw [hlenO]; exact hu'
        · intro x hx
          rw [hdone0] at hx
          injection hx with h
          rw [← h]
          decide
        · decide
      rw [hflt]
      omega
  · -- `settled` tracks the `done = 1` entries.
    have hflt : ((doneL.set u'.toNat (BitVec.ofNat 32 1)).filter
        (· == (BitVec.ofNat 32 1))).length =
        (doneL.filter (· == (BitVec.ofNat 32 1))).length + 1 := by
      apply filter_set_one
      · rw [hlenO]; exact hu'
      · intro x hx
        rw [hdone0] at hx
        injection hx with h
        rw [← h]
        decide
      · decide
    rw [hplusS, hflt, hcount]

/-- Outer-loop fuel induction: the settled-set invariant is preserved,
    and every finite label is settled at exit. -/
theorem dijkstraOuterFwd_invariant (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n src settled : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hInv : DijkstraInv mL distL prevL doneL n src settled)
    (distL' prevL' doneL' : List (BitVec 32)) (settled' : BitVec 64)
    (hfwd : dijkstraOuterFwd F mL distL prevL doneL n settled =
      .ok (distL', prevL', doneL', settled')) :
    DijkstraInv mL distL' prevL' doneL' n src settled' ∧
    (∀ v, v < n.toNat → ∀ dv, distL'[v]? = some dv →
      dv.toNat < dijkstraInf.toNat →
      doneL'[v]? = some (BitVec.ofNat 32 1)) := by
  induction F generalizing distL prevL doneL settled
      distL' prevL' doneL' settled' with
  | zero =>
    by_cases hult : settled.ult n = true
    · have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      rw [hunfold, hult] at hfwd
      nomatch hfwd
    · have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      have hunfold : dijkstraOuterFwd 0 mL distL prevL doneL n settled =
          (if settled.ult n then .error .AssertFail
            else .ok (distL, prevL, doneL, settled)) := rfl
      rw [hunfold, hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h4 : (distL, prevL, doneL, settled) =
          (distL', prevL', doneL', settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      refine ⟨hInv, ?_⟩
      -- Exit via counting: `settled ≥ n` forces every entry settled.
      intro v hv dv hdv hfin
      have hnge : ¬ settled.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      obtain ⟨hlenD, hlenP, hlenO, hmlen, hsrcB, hsrc, hbnd, hwd, h01, hord,
        hcov, htightS, htightU, _, hcount⟩ := hInv
      have hle : (doneL.filter (· == (BitVec.ofNat 32 1))).length ≤
          n.toNat := by
        calc (doneL.filter (· == (BitVec.ofNat 32 1))).length ≤
            doneL.length := List.length_filter_le _ _
          _ = n.toNat := hlenO
      have hcountN : (doneL.filter (· == (BitVec.ofNat 32 1))).length =
          n.toNat := by
        omega
      have hall : ∀ x ∈ doneL, (x == (BitVec.ofNat 32 1)) = true := by
        have hlenEq : (doneL.filter (· == (BitVec.ofNat 32 1))).length =
            doneL.length := by
          rw [hcountN, hlenO]
        exact filter_all_of_length_eq hlenEq
      have hmem : doneL[v] ∈ doneL :=
        List.getElem_mem (by rw [hlenO]; exact hv)
      have hdone1 : (doneL[v] == (BitVec.ofNat 32 1)) = true := hall _ hmem
      have hget : doneL[v]? = some doneL[v] :=
        List.getElem?_eq_getElem (by rw [hlenO]; exact hv)
      rw [hget]
      have h1 : doneL[v] = BitVec.ofNat 32 1 := beq_iff_eq.mp hdone1
      rw [h1]
  | succ F ih =>
    have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
    have hInvC := hInv
    by_cases hult : settled.ult n = true
    · have hltS : settled.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      obtain ⟨hlenD, hlenP, hlenO, hmlen, hsrcB, hsrc, hbnd, hwd, h01, hord,
        hcov, htightS, htightU, _, hcount⟩ := hInv
      have hexD : ∀ x, x < n.toNat → ∃ d, distL[x]? = some d ∧
          d.toNat ≤ dijkstraInf.toNat := by
        intro x hx
        have hlt : x < distL.length := by rw [hlenD]; exact hx
        exact ⟨_, List.getElem?_eq_getElem hlt,
          hbnd _ _ (List.getElem?_eq_getElem hlt)⟩
      have hz : (0 : BitVec 64).toNat = 0 := by decide
      have hminV : ∀ t dt, t < (0 : BitVec 64).toNat → t < n.toNat →
          doneL[t]? = some (BitVec.ofNat 32 0) → distL[t]? = some dt →
          dijkstraInf.toNat ≤ dt.toNat := by
        intro t dt ht1 _ _ _
        rw [hz] at ht1
        omega
      match hsel : dijkstraSelectFwd F doneL distL n n 0 dijkstraInf with
      | .error e =>
        have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
            .error e := by
          simp only [dijkstraOuterFwd, hult, hsel, ite_true, ite_false]
        rw [hcon] at hfwd
        nomatch hfwd
      | .ok (u', best', i') =>
        obtain ⟨hbestB, hdisjS⟩ := dijkstraSelectFwd_spec F doneL distL
          n n 0 dijkstraInf hlenD hlenO (Nat.le_refl _) hexD u' best' i' hsel
        obtain ⟨hminFull, hexit⟩ := dijkstraSelectFwd_min F doneL distL
          n n 0 dijkstraInf hlenD hlenO (Nat.le_refl _) hexD hminV
          u' best' i' hsel
        by_cases hbrk : (u' == n || best' == dijkstraInf) = true
        · -- Break: no reachable vertex remains.
          have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
              .ok (distL, prevL, doneL, settled) := by
            simp only [dijkstraOuterFwd, hult, hsel, hbrk,
              ite_true, ite_false]
          rw [hfw] at hfwd
          have h4 : (distL, prevL, doneL, settled) =
              (distL', prevL', doneL', settled') := by
            injection hfwd
          simp only [Prod.mk.injEq] at h4
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
          refine ⟨hInvC, ?_⟩
          -- No hit: every unsettled label is `INF`.
          have hnhit : ¬ (u'.toNat < n.toNat ∧
              doneL[u'.toNat]? = some (BitVec.ofNat 32 0) ∧
              distL[u'.toNat]? = some best' ∧
              best'.toNat < dijkstraInf.toNat) := by
            rintro ⟨hltU, _, _, hfin'⟩
            have hneU : u' ≠ n := by
              intro hcon
              rw [hcon] at hltU
              omega
            have hUf : (u' == n) = false :=
              Bool.eq_false_of_ne_true
                (fun h => absurd (beq_iff_eq.mp h) hneU)
            have hneB : best' ≠ dijkstraInf := by
              intro hcon
              rw [hcon] at hfin'
              simp at hfin'
            have hBf : (best' == dijkstraInf) = false :=
              Bool.eq_false_of_ne_true
                (fun h => absurd (beq_iff_eq.mp h) hneB)
            rw [hUf, hBf] at hbrk
            simp at hbrk
          rcases hdisjS with h | h
          · obtain ⟨hu'n, hbest'⟩ := h
            intro v hv dv hdv hfin
            rcases h01 v hv with h0 | h1
            · exfalso
              have hle := hminFull v dv (by omega) hv h0 hdv
              rw [hbest'] at hle
              omega
            · exact h1
          · exact absurd h hnhit
        · -- Settle, relax, and recurse.
          have hbrkF : (u' == n || best' == dijkstraInf) = false :=
            Bool.eq_false_of_ne_true hbrk
          have hhit : u'.toNat < n.toNat ∧
              doneL[u'.toNat]? = some (BitVec.ofNat 32 0) ∧
              distL[u'.toNat]? = some best' ∧
              best'.toNat < dijkstraInf.toNat := by
            rcases hdisjS with h | h
            · exfalso
              rw [h.1, h.2] at hbrkF
              simp at hbrkF
            · exact h
          obtain ⟨hu', hdone0, hdistU, hfin⟩ := hhit
          have hset : dijkstraSettleFwd doneL u' settled =
              .ok ((doneL.set u'.toNat (BitVec.ofNat 32 1)),
                settled + 1) := by
            simp only [dijkstraSettleFwd, hdone0]
          have hlenO' : (doneL.set u'.toNat
              (BitVec.ofNat 32 1)).length = n.toNat := by
            rw [List.length_set]; exact hlenO
          have hset1 : (doneL.set u'.toNat
              (BitVec.ofNat 32 1))[u'.toNat]? =
              some (BitVec.ofNat 32 1) :=
            List.getElem?_set_self (by rw [hlenO]; exact hu')
          have hU : (doneL.set u'.toNat (BitVec.ofNat 32 1))[u'.toNat]? ≠
              some (BitVec.ofNat 32 0) := by
            rw [hset1]
            decide
          have hminN : ∀ t dt, t < n.toNat →
              doneL[t]? = some (BitVec.ofNat 32 0) →
              distL[t]? = some dt → best'.toNat ≤ dt.toNat := by
            intro t dt ht hd hx
            exact hminFull t dt (by omega) ht hd hx
          match hrelax : dijkstraRelaxFwd F mL distL prevL
              (doneL.set u'.toNat (BitVec.ofNat 32 1)) n u' 0 with
          | .error e =>
            have hcon : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                n settled = .error e := by
              simp only [dijkstraOuterFwd, hult, hsel, hbrkF, hset, hrelax,
                Bool.false_eq_true, ite_true, ite_false]
            rw [hcon] at hfwd
            nomatch hfwd
          | .ok (distR, prevR, _) =>
            have houter1 : dijkstraOuterFwd (F + 1) mL distL prevL doneL
                n settled =
                dijkstraOuterFwd F mL distR prevR
                  (doneL.set u'.toNat (BitVec.ofNat 32 1)) n
                  (settled + 1) := by
              simp only [dijkstraOuterFwd, hult, hsel, hbrkF, hset, hrelax,
                Bool.false_eq_true, ite_true, ite_false]
            rw [houter1] at hfwd
            obtain ⟨hlenRD, hlenRP, hpreR, hmonoR, hdisjR, hfrzR, hfireR⟩ :=
              dijkstraRelaxFwd_spec F mL distL prevL
                (doneL.set u'.toNat (BitVec.ofNat 32 1)) n u' 0
                hmlen hlenD hlenP hlenO' hn64 hu' hU hbnd hwd
                distR prevR _ hrelax
            have hInv' :=
              dijkstraRound_invariant mL distL prevL doneL n src settled
                u' best' distR prevR hInvC hn64 hltS hu' hdone0 hdistU hfin
                hminN ⟨hlenRD, hlenRP, hpreR, hmonoR, hdisjR, hfrzR, hfireR⟩
            exact ih distR prevR (doneL.set u'.toNat (BitVec.ofNat 32 1))
              (settled + 1) hInv' distL' prevL' doneL' settled' hfwd
    · -- Loop exit: everything unchanged.
      have hultF : (settled.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraOuterFwd (F + 1) mL distL prevL doneL n settled =
          .ok (distL, prevL, doneL, settled) := by
        simp only [dijkstraOuterFwd, hult, Bool.false_eq_true,
          ite_true, ite_false]
      rw [hfw] at hfwd
      have h4 : (distL, prevL, doneL, settled) =
          (distL', prevL', doneL', settled') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      refine ⟨hInvC, ?_⟩
      intro v hv dv hdv hfin
      have hnge : ¬ settled.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      obtain ⟨hlenD, hlenP, hlenO, hmlen, hsrcB, hsrc, hbnd, hwd, h01, hord,
        hcov, htightS, htightU, _, hcount⟩ := hInv
      have hle : (doneL.filter (· == (BitVec.ofNat 32 1))).length ≤
          n.toNat := by
        calc (doneL.filter (· == (BitVec.ofNat 32 1))).length ≤
            doneL.length := List.length_filter_le _ _
          _ = n.toNat := hlenO
      have hcountN : (doneL.filter (· == (BitVec.ofNat 32 1))).length =
          n.toNat := by
        omega
      have hall : ∀ x ∈ doneL, (x == (BitVec.ofNat 32 1)) = true := by
        have hlenEq : (doneL.filter (· == (BitVec.ofNat 32 1))).length =
            doneL.length := by
          rw [hcountN, hlenO]
        exact filter_all_of_length_eq hlenEq
      have hmem : doneL[v] ∈ doneL :=
        List.getElem_mem (by rw [hlenO]; exact hv)
      have hdone1 : (doneL[v] == (BitVec.ofNat 32 1)) = true := hall _ hmem
      have hget : doneL[v]? = some doneL[v] :=
        List.getElem?_eq_getElem (by rw [hlenO]; exact hv)
      rw [hget]
      have h1 : doneL[v] = BitVec.ofNat 32 1 := beq_iff_eq.mp hdone1
      rw [h1]

/-- Init always runs to `n`: a successful run forces the index to `n`. -/
theorem dijkstraInitFwd_exit (F : Nat) (distL prevL doneL : List (BitVec 32))
    (n i : BitVec 64) (hle : i.toNat ≤ n.toNat)
    (distL' prevL' doneL' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraInitFwd F distL prevL doneL n i =
      .ok (distL', prevL', doneL', i')) :
    i'.toNat = n.toNat := by
  induction F generalizing i distL prevL doneL distL' prevL' doneL' i' with
  | zero =>
    have hunfold : dijkstraInitFwd 0 distL prevL doneL n i =
        (if i.ult n then .error .AssertFail
          else .ok (distL, prevL, doneL, i)) := rfl
    rw [hunfold] at hfwd
    by_cases hult : i.ult n = true
    · rw [hult] at hfwd
      nomatch hfwd
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      rw [hultF] at hfwd
      simp only [Bool.false_eq_true, ite_true, ite_false] at hfwd
      have h4 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      have hnge : ¬ i.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      omega
  | succ F ih =>
    by_cases hult : i.ult n = true
    · have hlt : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hult
      have h1n : n.toNat < 2 ^ 64 := BitVec.isLt n
      have hplus : (i + 1).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 by decide,
          Nat.mod_eq_of_lt (by omega)]
      match hgetD : distL[i.toNat]?, hgetP : prevL[i.toNat]?,
          hgetO : doneL[i.toNat]? with
      | none, _, _ =>
        simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
          ite_true] at hfwd
        nomatch hfwd
      | some _, none, _ =>
        simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
          ite_true] at hfwd
        nomatch hfwd
      | some _, some _, none =>
        simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
          ite_true] at hfwd
        nomatch hfwd
      | some _, some _, some _ =>
        have hfwd1 : dijkstraInitFwd F (distL.set i.toNat dijkstraInf)
            (prevL.set i.toNat dijkstraNegOne)
            (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1) =
            .ok (distL', prevL', doneL', i') := by
          simp only [dijkstraInitFwd, hult, hgetD, hgetP, hgetO,
            ite_true] at hfwd
          exact hfwd
        have hle1 : (i + 1).toNat ≤ n.toNat := by omega
        exact ih _ _ _ _ hle1 _ _ _ _ hfwd1
    · have hultF : (i.ult n) = false := Bool.eq_false_of_ne_true hult
      have hfw : dijkstraInitFwd (F + 1) distL prevL doneL n i =
          .ok (distL, prevL, doneL, i) := by
        simp only [dijkstraInitFwd, hult, Bool.false_eq_true, ite_true,
          ite_false]
      rw [hfw] at hfwd
      have h4 : (distL, prevL, doneL, i) = (distL', prevL', doneL', i') := by
        injection hfwd
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      have hnge : ¬ i.toNat < n.toNat := by
        rw [← BitVec.ult_iff_toNat_lt]
        simp [hultF]
      omega

/-- Ideal weight matrix over `Nat`: the guarded cell value inside the
    `n × n` range, `0` (no edge) outside it. -/
def dijkstraW (mL : List (BitVec 32)) (n : BitVec 64) (a b : Nat) : Nat :=
  if a < n.toNat ∧ b < n.toNat then
    ((mL[a * n.toNat + b]?).map BitVec.toNat).getD 0
  else 0

/-- Ideal labels: `INF` becomes `none` (unreachable). -/
def dijkstraDistO (distL : List (BitVec 32)) (v : Nat) : Option Nat :=
  match distL[v]? with
  | some d => if d = dijkstraInf then none else some d.toNat
  | none => none

/-- Ideal predecessors. -/
def dijkstraPrevO (prevL : List (BitVec 32)) (v : Nat) : Nat :=
  ((prevL[v]?).map BitVec.toNat).getD 0

/-- Ideal-matrix read inside the range. -/
theorem dijkstraW_eq (mL : List (BitVec 32)) (n : BitVec 64) (a b : Nat)
    (w : BitVec 32) (ha : a < n.toNat) (hb : b < n.toNat)
    (hmw : mL[a * n.toNat + b]? = some w) :
    dijkstraW mL n a b = w.toNat := by
  unfold dijkstraW
  rw [if_pos ⟨ha, hb⟩, hmw]
  rfl

/-- Ideal-label unfolding: `some` iff the cell holds a finite value. -/
theorem dijkstraDistO_some (distL : List (BitVec 32)) (v dv : Nat) :
    dijkstraDistO distL v = some dv ↔
    ∃ d, distL[v]? = some d ∧ d ≠ dijkstraInf ∧ d.toNat = dv := by
  unfold dijkstraDistO
  cases h : distL[v]? with
  | none =>
    constructor
    · intro hc
      cases hc
    · rintro ⟨d, hd, _, _⟩
      cases hd
  | some d =>
    by_cases hd : d = dijkstraInf
    · constructor
      · intro hc
        simp only [h, hd, ite_true] at hc
        cases hc
      · rintro ⟨d', hd', hne, _⟩
        have heq : d = d' := Option.some_inj.mp hd'
        subst heq
        exact absurd hd hne
    · constructor
      · intro hc
        simp only [h, hd, ite_false] at hc
        exact ⟨d, rfl, hd, Option.some_inj.mp hc⟩
      · rintro ⟨d', hd', _, heq⟩
        have heq2 : d' = d := Option.some_inj.mp hd'.symm
        subst heq2
        simp only [hd, ite_false, heq]

/-- Ideal-predecessor unfolding. -/
theorem dijkstraPrevO_eq (prevL : List (BitVec 32)) (v : Nat)
    (p : BitVec 32) (hp : prevL[v]? = some p) :
    dijkstraPrevO prevL v = p.toNat := by
  unfold dijkstraPrevO
  rw [hp]
  rfl

/-- Kernel labels: init + seed + outer exit yields the three
    characterisation conditions in ideal vocabulary. -/
theorem dijkstra_kernel_labels (F : Nat)
    (mL distL prevL doneL : List (BitVec 32)) (n src : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src.toNat < n.toNat)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F distL prevL doneL n 0 =
      .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n 0 =
      .ok (dist3, prev3, done3, settled3)) :
    IsShortestLabels (dijkstraW mL n) (dijkstraDistO dist3)
      (dijkstraPrevO prev3) src.toNat := by
  have hz0_64 : (0 : BitVec 64).toNat = 0 := by decide
  have hz0_32 : (BitVec.ofNat 32 0).toNat = 0 := by decide
  have hI9 : dijkstraInf.toNat = 1000000000 := dijkstraInf_nat
  -- Init ran to `n`, so every index below `n` is initialized.
  have hexit : i1.toNat = n.toNat :=
    dijkstraInitFwd_exit F distL prevL doneL n 0
      (by rw [hz0_64]; exact Nat.zero_le _) dist1 prev1 done1 i1 hinit
  obtain ⟨hlenD1, hlenP1, hlenO1, _, hpost1⟩ :=
    dijkstraInitFwd_spec F distL prevL doneL n 0 hdistlen hprevlen hdonelen
      dist1 prev1 done1 i1 hinit
  have hfull : ∀ x, x < n.toNat → dist1[x]? = some dijkstraInf ∧
      prev1[x]? = some dijkstraNegOne ∧
      done1[x]? = some (BitVec.ofNat 32 0) := by
    intro x hx
    have hxi : x < i1.toNat := by omega
    obtain ⟨_, hd, hp, ho⟩ := hpost1 x (by omega) hxi
    exact ⟨hd, hp, ho⟩
  -- Seed facts.
  have hlenD2 : (dist1.set src.toNat (BitVec.ofNat 32 0)).length = n.toNat := by
    rw [List.length_set]; exact hlenD1
  have hlenP2 : (prev1.set src.toNat dijkstraNegOne).length = n.toNat := by
    rw [List.length_set]; exact hlenP1
  have hseedD : (dist1.set src.toNat (BitVec.ofNat 32 0))[src.toNat]? =
      some (BitVec.ofNat 32 0) :=
    List.getElem?_set_self (by rw [hlenD1]; exact hsrc)
  -- Base invariant: everything is vacuous except lengths, `src`,
  -- bounds, weights, and the settled count.
  have hbase : DijkstraInv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n src 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Lengths.
      exact hlenD2
    · exact hlenP2
    · exact hlenO1
    · -- Matrix length.
      exact hmlen
    · -- `src` in range.
      exact hsrc
    · -- Seed label.
      exact hseedD
    · -- Bounds: seeded `0` or initialized `INF`.
      intro x d hd
      by_cases hxs : x = src.toNat
      · subst hxs
        rw [hseedD] at hd
        have hd0 : d = BitVec.ofNat 32 0 := (Option.some_inj.mp hd).symm
        subst hd0
        omega
      · have hfr : (dist1.set src.toNat (BitVec.ofNat 32 0))[x]? =
            dist1[x]? :=
          List.getElem?_set_ne (fun h => hxs h.symm)
        rw [hfr] at hd
        by_cases hx : x < n.toNat
        · obtain ⟨hd1, _, _⟩ := hfull x hx
          rw [hd1] at hd
          have : d = dijkstraInf := (Option.some_inj.mp hd).symm
          subst this
          exact Nat.le_refl _
        · have hnone : dist1[x]? = none :=
            List.getElem?_eq_none_iff.mpr (by omega)
          rw [hnone] at hd
          cases hd
    · -- Weights.
      exact hw
    · -- All `done` are `0`.
      intro x hx
      left
      exact (hfull x hx).2.2
    · -- Order: no settled vertex yet.
      intro s t ds dt hs ht hs1 ht0 hsd htd
      obtain ⟨_, _, hs10⟩ := hfull s hs
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · -- Coverage: vacuous.
      intro s ds hs hs1 hsD v hv w hmw hwne
      obtain ⟨_, _, hs10⟩ := hfull s hs
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · -- Settled tightness: vacuous.
      intro v dv hv hne hs1 hdv hfin
      obtain ⟨_, _, hs10⟩ := hfull v hv
      rw [hs10] at hs1
      exact absurd (Option.some_inj.mp hs1) (by decide)
    · -- Unsettled chains: only `INF` labels besides `src`.
      intro v dv hv hne h0 hdv hfin
      have hfr : (dist1.set src.toNat (BitVec.ofNat 32 0))[v]? =
          dist1[v]? :=
        List.getElem?_set_ne (fun h => hne h.symm)
      rw [hfr] at hdv
      obtain ⟨hdv1, _, _⟩ := hfull v hv
      rw [hdv1] at hdv
      exact absurd (Option.some_inj.mp hdv.symm) hfin
    · -- Smallness: vacuous.
      intro s ds hs1 hsD
      by_cases hs : s < n.toNat
      · obtain ⟨_, _, hs10⟩ := hfull s hs
        rw [hs10] at hs1
        exact absurd (Option.some_inj.mp hs1) (by decide)
      · have hnone : done1[s]? = none :=
          List.getElem?_eq_none_iff.mpr (by omega)
        rw [hnone] at hs1
        cases hs1
    · -- Count: `settled = 0` and no `1` entries.
      rw [hz0_64]
      have hempty : (done1.filter (· == (BitVec.ofNat 32 1))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hy
        have hjn : j < n.toNat := by rw [← hlenO1]; exact hj
        have hget : done1[j]? = some done1[j] :=
          List.getElem?_eq_getElem hj
        obtain ⟨_, _, hj0⟩ := hfull j hjn
        rw [hj0] at hget
        have hy0 : y = BitVec.ofNat 32 0 :=
          hje.symm.trans (Option.some_inj.mp hget).symm
        rw [hy0]
        decide
      rw [hempty, List.length_nil]
  -- Outer exit: invariant plus every finite label is settled.
  obtain ⟨hinv', hfin2⟩ :=
    dijkstraOuterFwd_invariant F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n src 0
      hn1 hn64 hbase dist3 prev3 done3 settled3 houter
  obtain ⟨hlenD3, _, hlenO3, _, _, hsrc3, hbnd, _, _, _, hcov,
    htightS, _, hsmall, _⟩ := hinv'
  refine ⟨?_, ?_, ?_⟩
  · -- `dist[src] = 0`.
    have hne0 : (BitVec.ofNat 32 0) ≠ dijkstraInf := by decide
    exact (dijkstraDistO_some dist3 src.toNat 0).mpr
      ⟨_, hsrc3, hne0, hz0_32⟩
  · -- Edge closure from settled coverage (smallness keeps the sum finite).
    intro u v du hdu hne
    obtain ⟨d, hd, hdne, hduN⟩ := (dijkstraDistO_some dist3 u du).mp hdu
    have hrange : u < n.toNat ∧ v < n.toNat := by
      by_cases hcon : u < n.toNat ∧ v < n.toNat
      · exact hcon
      · have hw0 : dijkstraW mL n u v = 0 := by
          simp only [dijkstraW, if_neg hcon]
        exact absurd hw0 hne
    have hu : u < n.toNat := hrange.1
    have hv : v < n.toNat := hrange.2
    match hmw : mL[u * n.toNat + v]? with
    | none =>
      have hw0 : dijkstraW mL n u v = 0 := by
        simp [dijkstraW, if_pos hrange, hmw]
      exact absurd hw0 hne
    | some wv =>
      have hW : dijkstraW mL n u v = wv.toNat :=
        dijkstraW_eq _ _ _ _ _ hu hv hmw
      have hwvN : wv.toNat ≠ 0 := by omega
      have hwvB : wv ≠ BitVec.ofNat 32 0 :=
        fun hcon => hwvN (by rw [hcon]; decide)
      have hfin : d.toNat < dijkstraInf.toNat :=
        Nat.lt_of_le_of_ne (hbnd u d hd)
          (fun hcon => hdne (BitVec.toNat_inj.mp hcon))
      have hs1 : done3[u]? = some (BitVec.ofNat 32 1) :=
        hfin2 u hu d hd hfin
      obtain ⟨dv', hdv', hle⟩ := hcov u d hu hs1 hd v hv wv hmw hwvB
      have hsmall_le := hsmall u d hs1 hd
      have hflen : (done3.filter (· == (BitVec.ofNat 32 1))).length ≤
          n.toNat := by
        calc (done3.filter (· == (BitVec.ofNat 32 1))).length ≤
            done3.length := List.length_filter_le _ _
          _ = n.toNat := hlenO3
      have hwv99 : wv.toNat ≤ 99 := by
        rcases hw (u * n.toNat + v) wv hmw with h0 | ⟨_, h2⟩
        · exact absurd h0 hwvB
        · exact h2
      have hdvI : dv'.toNat < dijkstraInf.toNat := by omega
      have hdvne : dv' ≠ dijkstraInf := by
        intro hcon
        rw [hcon, hI9] at hdvI
        omega
      refine ⟨dv'.toNat,
        (dijkstraDistO_some dist3 v dv'.toNat).mpr
          ⟨dv', hdv', hdvne, rfl⟩, ?_⟩
      omega
  · -- Tight predecessors from the settled chains.
    intro v hne dv hdv
    obtain ⟨d, hd, hdne, hdN⟩ := (dijkstraDistO_some dist3 v dv).mp hdv
    have hv : v < n.toNat := by
      have hlt := dijkstraGetElem_some_lt hd
      omega
    have hfin : d.toNat < dijkstraInf.toNat :=
      Nat.lt_of_le_of_ne (hbnd v d hd)
        (fun hcon => hdne (BitVec.toNat_inj.mp hcon))
    have hs1 : done3[v]? = some (BitVec.ofNat 32 1) :=
      hfin2 v hv d hd hfin
    obtain ⟨p, du, w, hpP, hpLt, hdP, hmwP, heqP, hltP⟩ :=
      htightS v d hv hne hs1 hd hdne
    have hduI : du.toNat < dijkstraInf.toNat := by omega
    have hdune : du ≠ dijkstraInf := by
      intro hcon
      rw [hcon, hI9] at hduI
      omega
    refine ⟨du.toNat, ?_, ?_, ?_⟩
    · have hprev : dijkstraPrevO prev3 v = p.toNat :=
        dijkstraPrevO_eq _ _ _ hpP
      rw [hprev]
      exact (dijkstraDistO_some dist3 p.toNat du.toNat).mpr
        ⟨du, hdP, hdune, rfl⟩
    · have hprev : dijkstraPrevO prev3 v = p.toNat :=
        dijkstraPrevO_eq _ _ _ hpP
      have hW : dijkstraW mL n p.toNat v = w.toNat :=
        dijkstraW_eq _ _ _ _ _ hpLt hv hmwP
      rw [hprev, hW, ← hdN]
      exact heqP
    · rw [← hdN]
      exact hltP

/-- Destination corollary: `dist[dst]` is the minimum `src → dst`
    path cost with an attaining path, and `INF` means unreachable. -/
theorem dijkstra_kernel_dst (F : Nat)
    (mL distL prevL doneL : List (BitVec 32)) (n src : BitVec 64)
    (hn1 : 1 ≤ n.toNat) (hn64 : n.toNat ≤ 64)
    (hmlen : mL.length = n.toNat * n.toNat)
    (hdistlen : distL.length = n.toNat) (hprevlen : prevL.length = n.toNat)
    (hdonelen : doneL.length = n.toNat)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src.toNat < n.toNat)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F distL prevL doneL n 0 =
      .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL (dist1.set src.toNat (BitVec.ofNat 32 0))
      (prev1.set src.toNat dijkstraNegOne) done1 n 0 =
      .ok (dist3, prev3, done3, settled3))
    (dst : BitVec 64) (hdst : dst.toNat < n.toNat)
    (d : BitVec 32) (hdd : dist3[dst.toNat]? = some d) :
    (d = dijkstraInf →
      ∀ _ : DPath (dijkstraW mL n) src.toNat dst.toNat, False) ∧
    (d ≠ dijkstraInf →
      (∀ p : DPath (dijkstraW mL n) src.toNat dst.toNat, d.toNat ≤ p.cost) ∧
      (∃ p : DPath (dijkstraW mL n) src.toNat dst.toNat, p.cost = d.toNat)) := by
  have hlab := dijkstra_kernel_labels F mL distL prevL doneL n src
    hn1 hn64 hmlen hdistlen hprevlen hdonelen hw hsrc
    dist1 prev1 done1 i1 hinit dist3 prev3 done3 settled3 houter
  have hchar := dijkstra_characterisation (dijkstraW mL n)
    (dijkstraDistO dist3) (dijkstraPrevO prev3) src.toNat hlab
  obtain ⟨hopt, hunreach⟩ := hchar
  constructor
  · intro hinf p
    have hnone : dijkstraDistO dist3 dst.toNat = none := by
      unfold dijkstraDistO
      rw [hdd, hinf]
      rfl
    exact hunreach dst.toNat hnone p
  · intro hne
    have hsome : dijkstraDistO dist3 dst.toNat = some d.toNat :=
      (dijkstraDistO_some dist3 dst.toNat d.toNat).mpr ⟨d, hdd, hne, rfl⟩
    obtain ⟨hle, hatt⟩ := hopt dst.toNat d.toNat hsome
    exact ⟨hle, hatt⟩

end DijkstraKernel

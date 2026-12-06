/-
Circe.Contracts.VecBellmanFord — Bellman–Ford kernel over ideal
vocabulary, the priced second graph consumer.

A Bellman–Ford run (simultaneous relaxation rounds over a dense
`Nat` matrix, `0` = no edge) with NO settled set, NO priority queue,
and NO greedy invariant. Labels are `Option Nat` (`none` =
unreachable); each round keeps the old label or relaxes through any
in-range edge. The three-condition kernel at `n` rounds says: a label
is a lower bound for every short `src`-rooted chain, is attained by
one, and `none` means no short chain exists. The facade unfolds a
label to an optimal `DPath` plus its optimality certificate.

Bounds are on chains of at most `n + 1` edges, which covers every
simple path; longer chains revisit vertices, and no cycle-removal
argument is attempted. Gallery reuse (all from
`Circe.Contracts.VecDijkstra.Path`, unchanged): `IsChain`,
`chainCost`, `DPath`, `dpath_of_chain`, `isChain_snoc`,
`chainCost_append_single`. No `Env`, `Mem`, or fuel appears here.
-/
import Circe.Contracts.VecDijkstra.Labels
import Circe.Contracts.VecDijkstra.Path

namespace BFKernel

open DijkstraKernel

/-- Option minimum (`none` = unreachable = +∞). -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Option add (`none` propagates: unreachable plus an edge weight
    stays unreachable). -/
def optAdd : Option Nat → Nat → Option Nat
  | none, _ => none
  | some a, w => some (a + w)

/-- `optMin` on the left is bounded by the left argument. -/
theorem optMin_le_left (a b : Option Nat) (c ca : Nat)
    (h : optMin a b = some c) (ha : a = some ca) : c ≤ ca := by
  subst ha
  cases b with
  | none =>
    have heq : ca = c := Option.some_inj.mp h
    omega
  | some bv =>
    have h1 : optMin (some ca) (some bv) = some (Nat.min ca bv) := rfl
    rw [h1, Option.some_inj] at h
    exact h ▸ Nat.min_le_left ca bv

/-- `optMin` on the right is bounded by the right argument. -/
theorem optMin_le_right (a b : Option Nat) (c cb : Nat)
    (h : optMin a b = some c) (hb : b = some cb) : c ≤ cb := by
  subst hb
  cases a with
  | none =>
    have heq : cb = c := Option.some_inj.mp h
    omega
  | some av =>
    have h1 : optMin (some av) (some cb) = some (Nat.min av cb) := rfl
    rw [h1, Option.some_inj] at h
    exact h ▸ Nat.min_le_right av cb

/-- `optMin` with a `some` left argument always succeeds. -/
theorem optMin_some_left (a : Nat) (b : Option Nat) :
    ∃ c, optMin (some a) b = some c ∧ c ≤ a := by
  cases b with
  | none =>
    exact ⟨a, rfl, Nat.le_refl _⟩
  | some bv =>
    exact ⟨Nat.min a bv, rfl, Nat.min_le_left a bv⟩

/-- `optMin` with a `some` right argument always succeeds. -/
theorem optMin_some_right (a : Option Nat) (c : Nat) (b : Option Nat)
    (hb : b = some c) : ∃ c', optMin a b = some c' ∧ c' ≤ c := by
  subst hb
  cases a with
  | none =>
    exact ⟨c, rfl, Nat.le_refl _⟩
  | some av =>
    exact ⟨Nat.min av c, rfl, Nat.min_le_right av c⟩

/-- Best single-edge relaxation into `v` over predecessors below `n`:
    the minimum of `dist u + w u v` over `u < n` with a real edge,
    `none` if no edge relaxes. Structural recursion on the bound keeps
    every fact below definitional. -/
def bfBest (w : Nat → Nat → Nat) (dist : Nat → Option Nat) (n : Nat) :
    Nat → Nat → Option Nat
  | _, 0 => none
  | v, u + 1 =>
    if w u v = 0 then bfBest w dist n v u
    else optMin (bfBest w dist n v u) (optAdd (dist u) (w u v))

/-- `optMin` respects a known left value. -/
theorem optMin_exists_left (a b : Option Nat) (ca : Nat)
    (ha : a = some ca) :
    ∃ c', optMin a b = some c' ∧ c' ≤ ca := by
  rw [ha]
  exact optMin_some_left _ _

/-- `optMin` respects a known right value. -/
theorem optMin_exists_right (a b : Option Nat) (cb : Nat)
    (hb : b = some cb) :
    ∃ c', optMin a b = some c' ∧ c' ≤ cb := by
  rw [hb]
  exact optMin_some_right _ _ _ rfl

/-- The best relaxation through `u` is bounded by that edge.
    Needs the edge to be real (`w u v ≠ 0`); the `if` in `bfBest`
    skips zero-weight non-edges. -/
theorem bfBest_le (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (n v u : Nat) (hu : u < n) (hw : w u v ≠ 0) (c : Nat)
    (hc : optAdd (dist u) (w u v) = some c) :
    ∃ c', bfBest w dist n v n = some c' ∧ c' ≤ c := by
  -- It suffices to bound the `u + 1` prefix; more predecessors only help.
  have key : ∀ m, u < m → m ≤ n →
      ∃ c', bfBest w dist n v m = some c' ∧ c' ≤ c := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hum hmn
      by_cases heq : u = m
      · have heq' : m = u := heq.symm
        subst heq'
        have hif : w m v ≠ 0 := hw
        have hstep : bfBest w dist n v (m + 1) =
            optMin (bfBest w dist n v m) (optAdd (dist m) (w m v)) := by
          simp only [bfBest, if_neg hif]
        rw [hstep]
        exact optMin_exists_right _ _ _ hc
      · have hum' : u < m := by omega
        obtain ⟨c', hc', hle⟩ := ih hum' (by omega)
        by_cases hcond : w m v = 0
        · have hstep : bfBest w dist n v (m + 1) = bfBest w dist n v m := by
            simp only [bfBest, if_pos hcond]
          rw [hstep]
          exact ⟨c', hc', hle⟩
        · have hstep : bfBest w dist n v (m + 1) =
              optMin (bfBest w dist n v m) (optAdd (dist m) (w m v)) := by
            simp only [bfBest, if_neg hcond]
          rw [hstep]
          obtain ⟨c'', hc'', hle2⟩ := optMin_exists_left _ _ _ hc'
          exact ⟨c'', hc'', Nat.le_trans hle2 hle⟩
  exact key n hu (Nat.le_refl n)

/-- One simultaneous relaxation round: keep the old label, or relax
    through any single in-range edge. -/
def bfRound (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (n : Nat) : Nat → Option Nat
  | v => optMin (dist v) (bfBest w dist n v n)

/-- `n` rounds of simultaneous relaxation from the seeded labels. -/
def bfInit (src : Nat) : Nat → Option Nat
  | v => if v = src then some 0 else none

def bfRounds (w : Nat → Nat → Nat) (n src : Nat) : Nat → Nat → Option Nat
  | 0, v => bfInit src v
  | k + 1, v => bfRound w (bfRounds w n src k) n v

/-- `optMin` against `some 0` stays `some 0`. -/
theorem optMin_some_zero (o : Option Nat) : optMin (some 0) o = some 0 := by
  cases o with
  | none => rfl
  | some b => show optMin (some 0) (some b) = some 0; rfl

/-- The source label stays `0` through every round. -/
theorem bfRounds_src (w : Nat → Nat → Nat) (n src : Nat) (k : Nat) :
    bfRounds w n src k src = some 0 := by
  induction k with
  | zero => simp [bfRounds, bfInit]
  | succ k ih =>
    simp only [bfRounds, bfRound, ih]
    exact optMin_some_zero _

/-- Rounds only improve labels (in the `Option`-lifting sense). -/
theorem bfRound_mono (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (n v : Nat) (d : Nat) (hd : dist v = some d) :
    ∃ d', bfRound w dist n v = some d' ∧ d' ≤ d := by
  have h : bfRound w dist n v = optMin (dist v) (bfBest w dist n v n) := rfl
  rw [h, hd]
  exact optMin_exists_left _ _ _ rfl

/-- Every nonempty list splits off its last element. -/
theorem snoc_view {α : Type} : ∀ (l : List α), l ≠ [] →
    ∃ (init : List α) (last : α), l = init ++ [last] := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    cases rest with
    | nil => exact ⟨[], a, rfl⟩
    | cons b rs =>
      obtain ⟨init, last, h⟩ := ih (by simp)
      exact ⟨a :: init, last, by rw [h, List.cons_append]⟩

/-- Dropping the last element of a snoc-chain leaves a chain. -/
theorem isChain_dropLast (w : Nat → Nat → Nat) (l : List Nat) (x : Nat)
    (h : IsChain w (l ++ [x])) : l = [] ∨ IsChain w l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
    right
    cases rest with
    | nil => exact IsChain.nil a
    | cons b rs =>
      have hcs : IsChain w (a :: ((b :: rs) ++ [x])) := by
        rwa [List.cons_append] at h
      cases hcs with
      | cons h1 htail =>
        rcases ih htail with hcon | htail'
        · cases hcon
        · exact IsChain.cons h1 htail'

/-- The last step of a snoc-chain is a real edge. -/
theorem isChain_last_edge (w : Nat → Nat → Nat) (l : List Nat)
    (x e : Nat) (h : IsChain w (l ++ [x])) (hlast : l.getLast? = some e) :
    w e x ≠ 0 := by
  induction l with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      -- `l = [a]`, so `e = a`; the single edge is the cons edge.
      have heq : e = a := Option.some_inj.mp (hlast.symm.trans (by rfl))
      have hcs : IsChain w [a, x] := h
      cases hcs with
      | cons h1 _ => rw [heq]; exact h1
    | cons b rs =>
      have hcs : IsChain w (a :: ((b :: rs) ++ [x])) := by
        rwa [List.cons_append] at h
      cases hcs with
      | cons _ htail =>
        -- The last edge lives in the tail; recurse (needs no fuel).
        have hmid : (a :: b :: rs).getLast? = (b :: rs).getLast? := rfl
        rw [hmid] at hlast
        exact ih htail hlast

/-- All vertices of a src-rooted chain are in range (edges outside the
    `n × n` matrix have weight `0`, so a nonzero edge certifies both
    endpoints). -/
theorem chainMem_lt (w : Nat → Nat → Nat) (n : Nat)
    (hwR : ∀ a b, w a b ≠ 0 → a < n ∧ b < n)
    (fw : List Nat) :
    IsChain w fw → ∀ (s : Nat), fw.head? = some s → s < n →
      ∀ (v : Nat), v ∈ fw → v < n := by
  induction fw with
  | nil =>
    intro h s hs hlt v hmem
    simp at hmem
  | cons a rest ih =>
    intro h s hs hlt v hmem
    have ha : a = s := Option.some_inj.mp hs
    subst ha
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hlt
    · cases rest with
      | nil => simp at hmem'
      | cons b rs =>
        obtain ⟨hedge, htail⟩ : w a b ≠ 0 ∧ IsChain w (b :: rs) := by
          have hcs : IsChain w (a :: b :: rs) := h
          cases hcs with
          | cons h1 t => exact ⟨h1, t⟩
        have hb : b < n := (hwR a b hedge).2
        have hmid : (b :: rs).head? = some b := rfl
        exact ih htail _ hmid hb _ hmem'

/-- A snoc-chain over a nonempty prefix ends in a real edge from the
    prefix's last vertex, and the prefix is itself a chain. One
    induction combining the drop-last and last-edge facts. -/
theorem snoc_view_chain (w : Nat → Nat → Nat) (l : List Nat) (x : Nat)
    (h : IsChain w (l ++ [x])) (hne : l ≠ []) :
    ∃ e, l.getLast? = some e ∧ w e x ≠ 0 ∧ IsChain w l := by
  revert h hne
  induction l with
  | nil =>
    intro h hne
    exact absurd rfl hne
  | cons a rest ih =>
    intro h hne
    cases rest with
    | nil =>
      have h2 : IsChain w [a, x] := h
      cases h2 with
      | cons h1 _ => exact ⟨a, rfl, h1, IsChain.nil a⟩
    | cons b rs =>
      have happ : (a :: b :: rs) ++ [x] = a :: ((b :: rs) ++ [x]) := rfl
      rw [happ] at h
      cases h with
      | cons h1 ht =>
        obtain ⟨e, he_last, he_edge, he_chain⟩ := ih ht (by simp)
        exact ⟨e, he_last, he_edge, IsChain.cons h1 he_chain⟩

/-- Round upper bound: after `k` rounds, every `src`-rooted chain of at
    most `k` edges costs at least the label. Induction on rounds: short
    chains ride monotonicity, long ones split off their last edge
    (a snoc view + one fresh relaxation). -/
theorem bf_upper (w : Nat → Nat → Nat) (n src : Nat)
    (hwR : ∀ a b, w a b ≠ 0 → a < n ∧ b < n) (k : Nat) :
    ∀ (v : Nat) (fw : List Nat), fw.head? = some src →
      fw.getLast? = some v → fw.length ≤ k + 1 →
      IsChain w fw →
      ∃ dv, bfRounds w n src k v = some dv ∧ dv ≤ chainCost w fw := by
  induction k with
  | zero =>
    intro v fw hhead hlast hlen hchain
    cases fw with
    | nil =>
      simp at hhead
    | cons x xs =>
      cases xs with
      | nil =>
        -- `fw = [x]`, so `v = src` and the cost is `0`.
        have hx : x = src := Option.some_inj.mp hhead
        have hv : x = v := Option.some_inj.mp hlast
        subst hx
        subst hv
        exact ⟨0, by simp [bfRounds, bfInit], by simp [chainCost]⟩
      | cons y ys =>
        simp at hlen
  | succ k ih =>
    intro v fw hhead hlast hlen hchain
    by_cases hshort : fw.length ≤ k + 1
    · -- Short chain: inherit from the previous round, then improve.
      obtain ⟨du, hdu, hle⟩ := ih _ _ hhead hlast hshort hchain
      obtain ⟨d', hd', hle'⟩ := bfRound_mono _ _ _ _ du hdu
      -- `bfRounds (k+1) = bfRound (bfRounds k)`
      have hstep : bfRounds w n src (k + 1) v = bfRound w (bfRounds w n src k) n v := rfl
      rw [hstep]
      exact ⟨d', hd', Nat.le_trans hle' hle⟩
    · -- Full-length chain: split off the last edge and pay for it now.
      have hlen2 : fw.length = k + 2 := by omega
      have hne : fw ≠ [] := by
        intro hcon
        rw [hcon, List.length_nil] at hlen2
        omega
      obtain ⟨fw', last, hfw⟩ := snoc_view fw hne
      -- Identify the snoc vertex with the endpoint, then substitute.
      have hlastv : last = v := by
        have h1 : (fw' ++ [last]).getLast? = some last :=
          List.getLast?_concat
        rw [← hfw] at h1
        exact Option.some_inj.mp (h1.symm.trans hlast)
      have hvl : v = last := hlastv.symm
      subst hvl
      subst hfw
      have hplus : (fw' ++ [v]).length = fw'.length + 1 := by simp
      have hlen' : fw'.length = k + 1 := by omega
      have hne' : fw' ≠ [] := by
        intro hcon
        rw [hcon, List.length_nil] at hlen'
        omega
      -- The prefix ends in a real edge from `e`, and is itself a chain.
      obtain ⟨e, he_last, he_edge, he_chain⟩ :=
        snoc_view_chain w fw' v hchain hne'
      -- The prefix head is still `src`: expose it as a cons.
      obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hne'
      have ha : a = src := Option.some_inj.mp hhead
      have has : src = a := ha.symm
      subst has
      have hhead' : (src :: rest).head? = some src := rfl
      have hlen'' : (src :: rest).length ≤ k + 1 := by omega
      obtain ⟨du, hdu, hle⟩ := ih e (src :: rest) hhead' he_last hlen'' he_chain
      -- Relax along the last edge; the edge certifies `e < n`.
      have heN : e < n := (hwR e v he_edge).1
      obtain ⟨c', hc', hcle'⟩ :=
        bfBest_le w (bfRounds w n src k) n v e heN he_edge (du + w e v)
          (by simp only [hdu, optAdd])
      have hstep : bfRounds w n src (k + 1) v =
          bfRound w (bfRounds w n src k) n v := rfl
      rw [hstep]
      have hbr : bfRound w (bfRounds w n src k) n v =
          optMin (bfRounds w n src k v) (bfBest w (bfRounds w n src k) n v n) :=
        rfl
      rw [hbr, hc']
      obtain ⟨d', hd', hle'⟩ := optMin_exists_right _ _ _ rfl
      refine ⟨d', hd', ?_⟩
      have hcost : chainCost w ((src :: rest) ++ [v]) =
          chainCost w (src :: rest) + w e v :=
        chainCost_append_single w (src :: rest) e v he_last
      rw [hcost]
      omega

/-- `optMin` hitting `some d` means one side already had `d`. -/
theorem optMin_cases (a b : Option Nat) (d : Nat)
    (h : optMin a b = some d) : a = some d ∨ b = some d := by
  cases a with
  | none => exact Or.inr h
  | some av =>
    cases b with
    | none => exact Or.inl h
    | some bv =>
      have h0 : optMin (some av) (some bv) = some (Nat.min av bv) := rfl
      rw [h0, Option.some_inj] at h
      by_cases hle : av ≤ bv
      · left
        have hmin : Nat.min av bv = av := Nat.min_eq_left hle
        have hav : av = d := by omega
        exact congrArg some hav
      · right
        have hle' : bv ≤ av := by omega
        have hmin : Nat.min av bv = bv := Nat.min_eq_right hle'
        have hbv : bv = d := by omega
        exact congrArg some hbv

/-- A successful scan relaxation comes from a real in-scan edge whose
    tail label witnesses the value. Induction on the scan bound: an
    ignored edge rides the prefix, a taken one is either old (prefix)
    or fresh (this edge). -/
theorem bfBest_attain (w : Nat → Nat → Nat) (dist : Nat → Option Nat)
    (n v : Nat) (m c : Nat)
    (h : bfBest w dist n v m = some c) :
    ∃ u, u < m ∧ w u v ≠ 0 ∧ ∃ du, dist u = some du ∧ c = du + w u v := by
  induction m with
  | zero =>
    simp [bfBest] at h
  | succ m ih =>
    by_cases hcond : w m v = 0
    · have hstep : bfBest w dist n v (m + 1) = bfBest w dist n v m := by
            simp only [bfBest, if_pos hcond]
      rw [hstep] at h
      obtain ⟨u, hum, hedge, du, hdu, hceq⟩ := ih h
      exact ⟨u, Nat.lt_succ_of_lt hum, hedge, du, hdu, hceq⟩
    · have hstep : bfBest w dist n v (m + 1) =
          optMin (bfBest w dist n v m) (optAdd (dist m) (w m v)) := by
            simp only [bfBest, if_neg hcond]
      rw [hstep] at h
      rcases optMin_cases _ _ _ h with hA | hB
      · obtain ⟨u, hum, hedge, du, hdu, hceq⟩ := ih hA
        exact ⟨u, Nat.lt_succ_of_lt hum, hedge, du, hdu, hceq⟩
      · cases hdm : dist m with
        | none =>
          rw [hdm] at hB
          simp [optAdd] at hB
        | some du =>
          have h1 : optAdd (some du) (w m v) = some (du + w m v) := rfl
          rw [hdm, h1, Option.some_inj] at hB
          exact ⟨m, Nat.lt_succ_self m, hcond, du, hdm, hB.symm⟩

/-- Round attainment: every label is achieved by a `src`-rooted chain
    of at most `k` edges. Induction on rounds: round zero is the
    singleton, later rounds either inherit (old label) or extend a
    prefix chain along the scan's witnessing edge. -/
theorem bf_attain (w : Nat → Nat → Nat) (n src : Nat) (k : Nat) :
    ∀ (v d : Nat), bfRounds w n src k v = some d →
      ∃ fw, fw.head? = some src ∧ fw.getLast? = some v ∧ fw.length ≤ k + 1 ∧
        IsChain w fw ∧ chainCost w fw = d := by
  induction k with
  | zero =>
    intro v d hd
    have h1 : (if v = src then (some 0 : Option Nat) else none) = some d := hd
    by_cases heq : v = src
    · have hd0 : d = 0 := by
        rw [heq] at h1
        simp at h1
        omega
      refine ⟨[src], rfl, ?_, by simp, IsChain.nil src, ?_⟩
      · show (some src) = some v
        exact congrArg some heq.symm
      · simp only [chainCost, hd0]
    · simp [heq] at h1
  | succ k ih =>
    intro v d hd
    have hstep : bfRounds w n src (k + 1) v =
        bfRound w (bfRounds w n src k) n v := rfl
    rw [hstep] at hd
    have hbr : bfRound w (bfRounds w n src k) n v =
        optMin (bfRounds w n src k v) (bfBest w (bfRounds w n src k) n v n) :=
      rfl
    rw [hbr] at hd
    rcases optMin_cases _ _ _ hd with hA | hB
    · obtain ⟨fw, hhead, hlast, hlen, hchain, hcost⟩ := ih v d hA
      exact ⟨fw, hhead, hlast, by omega, hchain, hcost⟩
    · obtain ⟨u, -, hedge, du, hdu, hceq⟩ :=
        bfBest_attain w (bfRounds w n src k) n v n d hB
      obtain ⟨fwu, hhu, hlu, hln, hcu, hcostu⟩ := ih u du hdu
      refine ⟨fwu ++ [v], ?_, List.getLast?_concat, ?_,
        isChain_snoc w fwu v u hcu hlu hedge, ?_⟩
      · cases fwu with
        | nil => simp at hhu
        | cons a rest => exact hhu
      · have hplus : (fwu ++ [v]).length = fwu.length + 1 := by simp
        omega
      · rw [chainCost_append_single w fwu u v hlu, hcostu]
        exact hceq.symm

/-- Three-condition kernel at `n` rounds: a label is a lower bound for
    every short chain, is attained by one, and `none` means no short
    chain exists. Soundness and vacuity both ride `bf_upper`. -/
theorem bf_kernel (w : Nat → Nat → Nat) (n src : Nat)
    (hwR : ∀ a b, w a b ≠ 0 → a < n ∧ b < n) (v : Nat) :
    (∀ d, bfRounds w n src n v = some d →
      (∀ fw, fw.head? = some src → fw.getLast? = some v → fw.length ≤ n + 1 →
        IsChain w fw → d ≤ chainCost w fw) ∧
      (∃ fw, fw.head? = some src ∧ fw.getLast? = some v ∧ fw.length ≤ n + 1 ∧
        IsChain w fw ∧ chainCost w fw = d)) ∧
    (bfRounds w n src n v = none →
      ∀ fw, fw.head? = some src → fw.getLast? = some v → fw.length ≤ n + 1 →
        IsChain w fw → False) := by
  refine ⟨fun d hd => ⟨?_, bf_attain w n src n v d hd⟩, ?_⟩
  · intro fw hhead hlast hlen hchain
    obtain ⟨dv, hdv, hle⟩ := bf_upper w n src hwR n v fw hhead hlast hlen hchain
    have heq : dv = d := Option.some_inj.mp (hdv.symm.trans hd)
    omega
  · intro hnone fw hhead hlast hlen hchain
    obtain ⟨dv, hdv, _⟩ := bf_upper w n src hwR n v fw hhead hlast hlen hchain
    rw [hnone] at hdv
    cases hdv

/-- Priced consumer: a label unfolds to an optimal `DPath` through the
    gallery bridge (`dpath_of_chain`), with the lower-bound half kept
    as the optimality certificate. -/
theorem bf_facade (w : Nat → Nat → Nat) (n src dst : Nat)
    (hwR : ∀ a b, w a b ≠ 0 → a < n ∧ b < n) (d : Nat)
    (hd : bfRounds w n src n dst = some d) :
    ∃ p : DPath w src dst, p.cost = d ∧
      ∀ fw, fw.head? = some src → fw.getLast? = some dst → fw.length ≤ n + 1 →
        IsChain w fw → d ≤ chainCost w fw := by
  obtain ⟨hsound, hatt⟩ := (bf_kernel w n src hwR dst).1 d hd
  obtain ⟨fw, hhead, hlast, -, hchain, hcost⟩ := hatt
  obtain ⟨p, hp⟩ := dpath_of_chain w fw src dst d hhead hlast hchain hcost
  exact ⟨p, hp, hsound⟩



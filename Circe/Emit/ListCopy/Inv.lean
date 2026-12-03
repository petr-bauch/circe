/-
Circe.Emit.ListCopy — pillar-1 goal #4: deep copy (`list_copy`)
with per-element `malloc` in the traversal.

The corpus (`tests/cpp/list_copy.cpp`, entry
`Node *list_copy(Node *head)`) chases with a single cursor,
`malloc`-ing one fresh 2-word cell per node, copying the payload,
clearing the fresh link, and appending to the new tail (head-case
vs interior-case on the new tail). It returns the new head
(`nullptr` on empty input). The input chain is never written —
only fresh cells and the previous fresh tail are stored. Faults
are loud: null/dangling/missing loads abort, allocation is
infallible, and exactness decodes every link (fuel bounds the
chase by the segment length).

The mirror allocates with `.nnew` (the statement-level
`memAlloc m 2` arm, as in `pushFront`), copies with `.psetVal`,
clears with `.psetNext .. null`, and appends with the tail `if`
(head-case assigns `new_head`, interior-case swings with
`.psetNext`). The `let nd` inside the loop conses a shadow `nd`
slot per iteration (first-hit lookup keeps the latest); the loop
invariant threads the shadow address list explicitly.

The contract: the returned chain holds the input payloads in
order, every returned cell is fresh (below-mark source vs
above-mark destination bounds, pairwise distinct by segment
acyclicity at the end), and the input chain is untouched (the
full source segment rides every step).
-/
/- Part: invariant + per-iteration step (split from `Circe.Emit.ListCopy`, line budget;
`Circe.Emit.ListCopy` re-exports this part). -/
import Circe.Emit.LinkedReverse
import Circe.Emit.ListCopy.Head

/-! ## The copy invariant and the per-iteration step -/

/-- Copy loop invariant: the full source stays intact below
    the mark, the suffix and destination ride every step, the
    tail linkage tracks the last fresh cell, and allocator room
    covers the remaining nodes. -/
structure CopyInv (n₀ : Nat) (vs₀ : List (BitVec 32)) (F : Nat)
    (m : Mem) (head cur nh tail : Option Addr)
    (pref suf : List (BitVec 32)) : Prop where
  hfullB : BoundedSeg m n₀ (· < n₀) head vs₀
  hsrcB : BoundedSeg m n₀ (· < n₀) cur suf
  hdstB : BoundedSeg m n₀ (n₀ ≤ ·) nh pref
  hmemtail : ∀ p, tail = some p → SegMem (m := m) nh p
  hlastP : ∀ p, tail = some p → ∃ tp wp, nodeAt m p tp wp none
  htailt : ∀ p, tail = some p → p < m.next
  hmark : Mark m
  hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32
  hnextge : n₀ ≤ m.next
  hroom : m.next + suf.length ≤ n₀ + vs₀.length
  hlen : suf.length ≤ F
  hsplit : pref ++ suf = vs₀
  hroom0 : n₀ + vs₀.length + 1 < 2 ^ 32
  hcoh : tail = none → pref = [] ∧ nh = none

/-- One copy iteration with an empty destination: load,
    allocate, copy the payload, clear the link, seed the new
    head and tail. -/
theorem copy_step_none {n₀ : Nat} {vs₀ : List (BitVec 32)} {F : Nat}
    {m : Mem} {head : Option Addr} {a : Addr} {w : BitVec 32}
    {ws pref : List (BitVec 32)}
    (hinv : CopyInv n₀ vs₀ (F + 1) m head (some a) none none pref
      (w :: ws)) :
    ∃ (nd : Addr) (m1 m2 m3 : Mem) (t : Nat) (lw : BitVec 32),
      memAlloc m 2 = (m1, nd) ∧
      memLoad m a t 0 = .ok w ∧
      memLoad m a t 1 = .ok lw ∧
      memStore m1 nd nd 0 w = .ok m2 ∧
      memStore m2 nd nd 1 (linkWord none) = .ok m3 ∧
      cellsAt m2 (memAlloc m 2).2 ((memAlloc m 2).2) [w, 0] ∧
      CopyInv n₀ vs₀ F m3 head (addrOfWord lw) (some nd)
        (some nd) (pref ++ [w]) ws := by
  have hsrcB := hinv.hsrcB
  have hnextge := hinv.hnextge
  have hroom := hinv.hroom
  have hlen := hinv.hlen
  -- Head-case coherence: no old tail means the old destination
  -- is empty (`pref = []`).
  obtain ⟨hpref, _⟩ := hinv.hcoh rfl
  subst hpref
  cases hsrcB with
  | @cons a₀ t₀ v₀ nL vs₀ hnode hltB t2B =>
    have hcell : cellsAt m a t₀ [w, linkWord nL] := hnode
    have hL0 : memLoad m a t₀ 0 = .ok w :=
      memLoad_cellsAt m a t₀ 0 [w, linkWord nL] w hcell
        (by simp)
    have hL1 : memLoad m a t₀ 1 = .ok (linkWord nL) :=
      memLoad_cellsAt m a t₀ 1 [w, linkWord nL] (linkWord nL)
        hcell (by simp)
    have hdec : addrOfWord (linkWord nL) = nL :=
      nodeAt_link_roundtrip hnode hinv.hex
        (ListSeg_start_alloc (BoundedSeg.toListSeg t2B))
    have hmfresh : memFind m m.next = none :=
      hinv.hmark _ (Nat.le_refl _)
    have hnd : (memAlloc m 2).2 = m.next := memAlloc_next m 2
    have h1next : (memAlloc m 2).1.next = m.next + 1 := rfl
    have hbridge : (memAlloc m 2).1 =
        (memAllocData m (List.replicate 2 0)).1 := rfl
    have hmark1 : Mark (memAlloc m 2).1 :=
      freshAbove_alloc m 2 hinv.hmark
    have hex1 : ∀ x, (memFind (memAlloc m 2).1 x).isSome = true →
        x + 1 < 2 ^ 32 := by
      have h := hex_alloc hinv.hex hinv.hroom0 hinv.hroom
        (List.replicate 2 0)
      rwa [← hbridge] at h
    have hfindN : memFind (memAlloc m 2).1 (memAlloc m 2).2 =
        some ⟨(memAlloc m 2).2, true, List.replicate 2 0⟩ :=
      memFind_memAlloc m 2
    have hcell0 : cellsAt (memAlloc m 2).1 (memAlloc m 2).2
        ((memAlloc m 2).2) [0, 0] := hfindN
    obtain ⟨m2, hS1⟩ := memStore_cellsAt_ok (i := 0) hcell0
      (by decide)
    have hcell1 : cellsAt m2 (memAlloc m 2).2
        ((memAlloc m 2).2) [w, 0] := by
      have h := memFind_cellsAt_store _ _ _ _ _ _ _ hcell0
        (by decide) hS1
      simpa using h
    obtain ⟨m3, hS2⟩ := memStore_cellsAt_ok (i := 1) hcell1
      (by simp)
    have hcell2 : cellsAt m3 (memAlloc m 2).2
        ((memAlloc m 2).2) [w, linkWord none] := by
      have h := memFind_cellsAt_store _ _ _ _ _ _ _ hcell1
        (by simp) hS2
      simpa using h
    have hndN : nodeAt m3 (memAlloc m 2).2 ((memAlloc m 2).2)
        w none := hcell2
    have hmark2 : Mark m2 := freshAbove_store hmark1 hS1
    have hmark3 : Mark m3 := freshAbove_store hmark2 hS2
    have ha1 : (memFind (memAlloc m 2).1
        (memAlloc m 2).2).isSome = true := by
      rw [hfindN]
      rfl
    have hex2 : ∀ x, (memFind m2 x).isSome = true →
        x + 1 < 2 ^ 32 :=
      hex_store hex1 hS1 ha1
    have hfind2 : memFind m2 (memAlloc m 2).2 = some _ := hcell1
    have ha2 : (memFind m2 (memAlloc m 2).2).isSome = true := by
      rw [hfind2]
      rfl
    have hex3 : ∀ x, (memFind m3 x).isSome = true →
        x + 1 < 2 ^ 32 :=
      hex_store hex2 hS2 ha2
    have h2next : m2.next = (memAlloc m 2).1.next :=
      memStore_next hS1
    have h3next : m3.next = m2.next := memStore_next hS2
    have hfull3 := BoundedSeg.alloc_stores_other hinv.hfullB
      hmfresh hnd rfl hS1 hS2
    have hsrc3pre := BoundedSeg.alloc_stores_other t2B hmfresh
      hnd rfl hS1 hS2
    have hsrc3 : BoundedSeg m3 n₀ (· < n₀)
        (addrOfWord (linkWord nL)) ws := by
      rw [hdec]
      exact hsrc3pre
    have hPnd : n₀ ≤ (memAlloc m 2).2 := by
      rw [hnd]
      exact hnextge
    have hdst3 : BoundedSeg m3 n₀ (n₀ ≤ ·)
        (some ((memAlloc m 2).2)) [w] :=
      .cons hndN hPnd .nil
    have hmemtail3 :
        ∀ p, (some ((memAlloc m 2).2)) = some p →
          SegMem (m := m3) (some ((memAlloc m 2).2)) p := by
      intro p hp
      cases hp
      exact .here hndN
    have hlastP3 :
        ∀ p, (some ((memAlloc m 2).2)) = some p →
          ∃ tp wp, nodeAt m3 p tp wp none := by
      intro p hp
      cases hp
      exact ⟨_, _, hndN⟩
    have htailt3 :
        ∀ p, (some ((memAlloc m 2).2)) = some p →
          p < m3.next := by
      intro p hp
      cases hp
      rw [hnd, h3next, h2next, h1next]
      exact Nat.lt_succ_self _
    have hnextge3 : n₀ ≤ m3.next := by
      rw [h3next, h2next, h1next]
      exact Nat.le_succ_of_le hnextge
    have hlen_eq : (w :: ws).length = ws.length + 1 := rfl
    have hroom3 : m3.next + ws.length ≤ n₀ + vs₀.length := by
      have hr := hroom
      rw [hlen_eq] at hr
      rw [h3next, h2next, h1next]
      omega
    have hlen3 : ws.length ≤ F := by
      have hl := hlen
      rw [hlen_eq] at hl
      omega
    have hsplit3 : ([w] : List (BitVec 32)) ++ ws = vs₀ := by
      have h := hinv.hsplit
      simpa using h
    exact ⟨_, _, m2, m3, _, _,
      rfl, hL0, hL1, hS1, hS2, hcell1,
      { hfullB := hfull3
        hsrcB := hsrc3
        hdstB := hdst3
        hmemtail := hmemtail3
        hlastP := hlastP3
        htailt := htailt3
        hmark := hmark3
        hex := hex3
        hnextge := hnextge3
        hroom := hroom3
        hlen := hlen3
        hsplit := hsplit3
        hcoh := fun h => by cases h
        hroom0 := hinv.hroom0 }⟩

/-- One copy iteration with a nonempty destination: load,
    allocate, copy the payload, clear the link, then swing the
    old tail's link to the fresh cell. -/
theorem copy_step_some {n₀ : Nat} {vs₀ : List (BitVec 32)} {F : Nat}
    {m : Mem} {head : Option Addr} {a p : Addr} {w : BitVec 32}
    {ws pref : List (BitVec 32)} {nh : Option Addr}
    (hinv : CopyInv n₀ vs₀ (F + 1) m head (some a) nh (some p) pref
      (w :: ws)) :
    ∃ (nd : Addr) (m1 m2 m3 m4 : Mem) (t tp : Nat)
      (lw wp : BitVec 32),
      memAlloc m 2 = (m1, nd) ∧
      memLoad m a t 0 = .ok w ∧
      memLoad m a t 1 = .ok lw ∧
      memStore m1 nd nd 0 w = .ok m2 ∧
      memStore m2 nd nd 1 (linkWord none) = .ok m3 ∧
      cellsAt m2 (memAlloc m 2).2 ((memAlloc m 2).2) [w, 0] ∧
      memStore m3 p tp 1 (linkWord (some nd)) = .ok m4 ∧
      nodeAt m3 p tp wp none ∧
      CopyInv n₀ vs₀ F m4 head (addrOfWord lw) nh (some nd)
        (pref ++ [w]) ws := by
  have hsrcB := hinv.hsrcB
  have hnextge := hinv.hnextge
  have hroom := hinv.hroom
  have hlen := hinv.hlen
  have hmem0 := hinv.hmemtail _ rfl
  obtain ⟨tp, wp, hlast⟩ := hinv.hlastP _ rfl
  have htailtP : p < m.next := hinv.htailt _ rfl
  cases hsrcB with
  | @cons a₀ t₀ v₀ nL vs₀ hnode hltB t2B =>
    have hcell : cellsAt m a t₀ [w, linkWord nL] := hnode
    have hL0 : memLoad m a t₀ 0 = .ok w :=
      memLoad_cellsAt m a t₀ 0 [w, linkWord nL] w hcell
        (by simp)
    have hL1 : memLoad m a t₀ 1 = .ok (linkWord nL) :=
      memLoad_cellsAt m a t₀ 1 [w, linkWord nL] (linkWord nL)
        hcell (by simp)
    have hdec : addrOfWord (linkWord nL) = nL :=
      nodeAt_link_roundtrip hnode hinv.hex
        (ListSeg_start_alloc (BoundedSeg.toListSeg t2B))
    have hmfresh : memFind m m.next = none :=
      hinv.hmark _ (Nat.le_refl _)
    have hnd : (memAlloc m 2).2 = m.next := memAlloc_next m 2
    have h1next : (memAlloc m 2).1.next = m.next + 1 := rfl
    have hbridge : (memAlloc m 2).1 =
        (memAllocData m (List.replicate 2 0)).1 := rfl
    have hmark1 : Mark (memAlloc m 2).1 :=
      freshAbove_alloc m 2 hinv.hmark
    have hex1 : ∀ x, (memFind (memAlloc m 2).1 x).isSome = true →
        x + 1 < 2 ^ 32 := by
      have h := hex_alloc hinv.hex hinv.hroom0 hinv.hroom
        (List.replicate 2 0)
      rwa [← hbridge] at h
    have hfindN : memFind (memAlloc m 2).1 (memAlloc m 2).2 =
        some ⟨(memAlloc m 2).2, true, List.replicate 2 0⟩ :=
      memFind_memAlloc m 2
    have hcell0 : cellsAt (memAlloc m 2).1 (memAlloc m 2).2
        ((memAlloc m 2).2) [0, 0] := hfindN
    obtain ⟨m2, hS1⟩ := memStore_cellsAt_ok (i := 0) hcell0
      (by decide)
    have hcell1 : cellsAt m2 (memAlloc m 2).2
        ((memAlloc m 2).2) [w, 0] := by
      have h := memFind_cellsAt_store _ _ _ _ _ _ _ hcell0
        (by decide) hS1
      simpa using h
    obtain ⟨m3, hS2⟩ := memStore_cellsAt_ok (i := 1) hcell1
      (by simp)
    have hcell2 : cellsAt m3 (memAlloc m 2).2
        ((memAlloc m 2).2) [w, linkWord none] := by
      have h := memFind_cellsAt_store _ _ _ _ _ _ _ hcell1
        (by simp) hS2
      simpa using h
    have hndN : nodeAt m3 (memAlloc m 2).2 ((memAlloc m 2).2)
        w none := hcell2
    have hmark2 : Mark m2 := freshAbove_store hmark1 hS1
    have hmark3 : Mark m3 := freshAbove_store hmark2 hS2
    have ha1 : (memFind (memAlloc m 2).1
        (memAlloc m 2).2).isSome = true := by
      rw [hfindN]
      rfl
    have hex2 : ∀ x, (memFind m2 x).isSome = true →
        x + 1 < 2 ^ 32 :=
      hex_store hex1 hS1 ha1
    have hfind2 : memFind m2 (memAlloc m 2).2 = some _ := hcell1
    have ha2 : (memFind m2 (memAlloc m 2).2).isSome = true := by
      rw [hfind2]
      rfl
    have hex3 : ∀ x, (memFind m3 x).isSome = true →
        x + 1 < 2 ^ 32 :=
      hex_store hex2 hS2 ha2
    have h2next : m2.next = (memAlloc m 2).1.next :=
      memStore_next hS1
    have h3next : m3.next = m2.next := memStore_next hS2
    have hdiff : ∀ (c t : Nat) (v : BitVec 32) (n : Option Addr),
        nodeAt m c t v n → c ≠ m.next := by
      intro c t v n hc heq
      have hfind : memFind m c = some _ := hc
      rw [heq] at hfind
      rw [hmfresh] at hfind
      simp at hfind
    have hfull3 := BoundedSeg.alloc_stores_other hinv.hfullB
      hmfresh hnd rfl hS1 hS2
    have hsrc3pre := BoundedSeg.alloc_stores_other t2B hmfresh
      hnd rfl hS1 hS2
    have hsrc3 : BoundedSeg m3 n₀ (· < n₀)
        (addrOfWord (linkWord nL)) ws := by
      rw [hdec]
      exact hsrc3pre
    have hPnd : n₀ ≤ (memAlloc m 2).2 := by
      rw [hnd]
      exact hnextge
    have hdstB3 := BoundedSeg.alloc_stores_other hinv.hdstB
      hmfresh hnd rfl hS1 hS2
    -- The old tail rides the allocation plus the two
    -- fresh-cell stores (its address is shared, so the
    -- freshness side conditions rewrite to `hdiff`).
    have hneP : p ≠ (memAlloc m 2).2 := by
      rw [hnd]
      exact Nat.ne_of_lt htailtP
    have hlast1 := nodeAt_alloc_other hlast (List.replicate 2 0)
      (Nat.ne_of_lt htailtP)
    rw [← hbridge] at hlast1
    have hlast2 := nodeAt_store_other_fwd hlast1 hS1 hneP
    have hlast3 : nodeAt m3 p tp wp none :=
      nodeAt_store_other_fwd hlast2 hS2 hneP
    -- Destination reachability rides the allocation plus the
    -- two fresh-cell stores (three-step transport kit lemma).
    have hmem3 : SegMem (m := m3) nh p :=
      SegMem_alloc_stores_other_fwd hmem0 hmfresh hnd rfl hS1 hS2
    -- The swing store into the old tail's link cell.
    have hcellP : cellsAt m3 p tp [wp, linkWord none] := hlast3
    obtain ⟨m4, hS4⟩ := memStore_cellsAt_ok (i := 1) hcellP
      (by simp)
    have hcellP' : cellsAt m4 p tp
        [wp, linkWord (some ((memAlloc m 2).2))] := by
      have h := memFind_cellsAt_store _ _ _ _ _ _ _ hcellP
        (by simp) hS4
      simpa using h
    have hswingP : nodeAt m4 p tp wp (some ((memAlloc m 2).2)) :=
      hcellP'
    have h4next : m4.next = m3.next := memStore_next hS4
    have hnd4 := nodeAt_store_other_fwd hndN hS4 (by
      rw [hnd]
      exact Ne.symm (Nat.ne_of_lt htailtP))
    have hPp : n₀ ≤ p :=
      BoundedSeg_mem hinv.hex hinv.hdstB hmem0
    have hdst4 := BoundedSeg_swing_snoc hex3 hdstB3 hlast3
      hmem3 hS4 hswingP hnd4 hPp hPnd
    -- Source segments ride the swing store (per-node bounds
    -- from the derivation separate every node from `p`).
    have hfull4 : BoundedSeg m4 n₀ (· < n₀) head vs₀ :=
      BoundedSeg.store_other_sep hfull3
        (fun a ha => Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hPp)) hS4
    have hsrc4 : BoundedSeg m4 n₀ (· < n₀)
        (addrOfWord (linkWord nL)) ws :=
      BoundedSeg.store_other_sep hsrc3
        (fun a ha => Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hPp)) hS4
    have hmark4 : Mark m4 := freshAbove_store hmark3 hS4
    have hfindP : memFind m3 p = some _ := hlast3
    have ha3 : (memFind m3 p).isSome = true := by
      rw [hfindP]
      rfl
    have hex4 : ∀ x, (memFind m4 x).isSome = true →
        x + 1 < 2 ^ 32 :=
      hex_store hex3 hS4 ha3
    have hnextge3 : n₀ ≤ m3.next := by
      rw [h3next, h2next, h1next]
      exact Nat.le_succ_of_le hnextge
    have hnextge4 : n₀ ≤ m4.next := by
      rw [h4next]
      exact hnextge3
    have hlen_eq : (w :: ws).length = ws.length + 1 := rfl
    have hroom3 : m3.next + ws.length ≤ n₀ + vs₀.length := by
      have hr := hroom
      rw [hlen_eq] at hr
      rw [h3next, h2next, h1next]
      omega
    have hroom4 : m4.next + ws.length ≤ n₀ + vs₀.length := by
      rw [h4next]
      exact hroom3
    have hlen3 : ws.length ≤ F := by
      have hl := hlen
      rw [hlen_eq] at hl
      omega
    have hsplit4 : (pref ++ [w]) ++ ws = vs₀ := by
      rw [List.append_assoc]
      exact hinv.hsplit
    have htailt3 :
        ∀ q, (some ((memAlloc m 2).2)) = some q →
          q < m3.next := by
      intro q hq
      cases hq
      rw [hnd, h3next, h2next, h1next]
      exact Nat.lt_succ_self _
    have hmemtail4 :
        ∀ q, (some ((memAlloc m 2).2)) = some q →
          SegMem (m := m4) nh q := by
      intro q hq
      cases hq
      exact SegMem_snoc
        (SegMem_swing_replace hex3 hdstB3.toListSeg hmem3 hS4
          hswingP)
        hswingP hnd4
    have hlastP4 :
        ∀ q, (some ((memAlloc m 2).2)) = some q →
          ∃ tp wp, nodeAt m4 q tp wp none := by
      intro q hq
      cases hq
      exact ⟨_, _, hnd4⟩
    have htailt4 :
        ∀ q, (some ((memAlloc m 2).2)) = some q →
          q < m4.next := by
      intro q hq
      cases hq
      rw [h4next]
      exact htailt3 _ rfl
    exact ⟨_, _, m2, m3, m4, _, _, _, _,
      rfl, hL0, hL1, hS1, hS2, hcell1, hS4, hlast3,
      { hfullB := hfull4
        hsrcB := hsrc4
        hdstB := hdst4
        hmemtail := hmemtail4
        hlastP := hlastP4
        htailt := htailt4
        hmark := hmark4
        hex := hex4
        hnextge := hnextge4
        hroom := hroom4
        hlen := hlen3
        hsplit := hsplit4
        hcoh := fun h => by cases h
        hroom0 := hinv.hroom0 }⟩

/-- A live segment sits below the high-water mark (entry
    bridge: `ListSeg` plus `Mark` gives the below-mark bounded
    segment — every node is live, hence below `next`). -/
theorem ListSeg.toBoundedSeg_lt {m : Mem} {head : Option Addr}
    {vs : List (BitVec 32)} (h : ListSeg m head vs)
    (hmark : Mark m) :
    BoundedSeg m m.next (· < m.next) head vs := by
  induction h with
  | nil => exact .nil
  | cons hnode _ ih =>
      exact .cons hnode (live_lt_of_memFind hmark hnode) ih

/-- The copy invariant lifts to larger fuel (only the length
    bound mentions fuel — one step down the bound). -/
theorem CopyInv.lift {n₀ : Nat} {vs₀ : List (BitVec 32)} {F : Nat}
    {m : Mem} {head cur nh tail : Option Addr}
    {pref suf : List (BitVec 32)}
    (h : CopyInv n₀ vs₀ F m head cur nh tail pref suf) :
    CopyInv n₀ vs₀ (F + 1) m head cur nh tail pref suf :=
  { h with hlen := Nat.le_succ_of_le h.hlen }


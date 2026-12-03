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
/- Part: fragments + forward mirror + copy kit (split from `Circe.Emit.ListCopy`, line budget;
`Circe.Emit.ListCopy` re-exports this part). -/
import Circe.Emit.LinkedReverse

/-- Mangled name of the copy entry. -/
def listCopyName : String :=
  "_Z9list_copyP4Node"

/-- The copy loop body: allocate, copy the payload, clear the
    fresh link, append (head-case vs interior-case on the new
    tail), advance. -/
def listCopyLoopBody : CStmt :=
  (.seq (.let_ "nd" nodeTy .nnew)
    (.seq (.psetVal (.var "nd") (.pgetVal (.var "cur")))
      (.seq (.psetNext (.var "nd") (.lit .nullptr))
        (.seq (.if_ (.ueq (.var "tail") (.lit .nullptr))
                (.assign "new_head" (.var "nd"))
                (.psetNext (.var "tail") (.var "nd")))
          (.seq (.assign "tail" (.var "nd"))
            (.assign "cur" (.pgetNext (.var "cur"))))))))

/-- The copy loop (isolated for the loop/evaluator agreement). -/
def listCopyLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listCopyLoopBody)

/-- Canonical CoreIR for `list_copy`: seed the new head, the
    tail, and the cursor, chase, and return the new head. -/
def listCopyBody : CStmt :=
  (.seq (.let_ "new_head" nodeTy (.lit .nullptr))
    (.seq (.let_ "tail" nodeTy (.lit .nullptr))
      (.seq (.let_ "cur" nodeTy (.var "head"))
        (.seq listCopyLoop (.return_ (.var "new_head"))))))

/-- The copy entry: a single `Node*` in, a `Node*` out (the fresh
    head, null on empty input). -/
def listCopyFunc : Func :=
  ⟨listCopyName,
   [{ name := "head", ty := nodeTy, role := .owned }],
   nodeTy,
   listCopyBody⟩

/-- Copy base environment: head slot, then the three loop slots
    (the entry binds `head` first, then the lets cons `new_head`,
    `tail`, `cur` on the front). -/
def mkListCopyBase (head nh tail cur : Option Addr) : Env :=
  [("cur", .ptrVal cur), ("tail", .ptrVal tail),
    ("new_head", .ptrVal nh), ("head", .ptrVal head)]

/-- The `nd` shadow slots: one per completed iteration (the loop
    body's `let nd` conses on the front, so lookup sees the
    latest). -/
def ndShadows (nds : List Addr) : Env :=
  nds.map (fun a => ("nd", .ptrVal (some a)))

/-- Full copy environment: shadows on the front, base behind. -/
def mkListCopyEnv (head nh tail cur : Option Addr)
    (nds : List Addr) : Env :=
  ndShadows nds ++ mkListCopyBase head nh tail cur

theorem ndShadows_keys (nds : List Addr) (k : String) (v : Value) :
    (k, v) ∈ ndShadows nds → k = "nd" := by
  intro hmem
  simp only [ndShadows] at hmem
  obtain ⟨a, _, h⟩ := List.mem_map.mp hmem
  cases h
  rfl

/-- Lookup through an env prefix whose keys all miss. -/
theorem envLookup_append_miss (l₁ l₂ : Env) (x : String)
    (hmiss : ∀ k v, (k, v) ∈ l₁ → k ≠ x) :
    envLookup (l₁ ++ l₂) x = envLookup l₂ x := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, v⟩ := hd
    have hne : x ≠ k := Ne.symm (hmiss k v (by simp))
    have hmiss' : ∀ k' v', (k', v') ∈ tl → k' ≠ x := by
      intro k' v' hmem
      exact hmiss k' v' (by simp [hmem])
    simp [List.cons_append, envLookup, hne, ih hmiss']

/-- Update through an env prefix whose keys all miss. -/
theorem envUpdate_append_miss (l₁ l₂ : Env) (x : String)
    (v : Value) (l₂' : Env)
    (hmiss : ∀ k w, (k, w) ∈ l₁ → k ≠ x)
    (hup : envUpdate l₂ x v = some l₂') :
    envUpdate (l₁ ++ l₂) x v = some (l₁ ++ l₂') := by
  induction l₁ with
  | nil => simpa using hup
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    have hne : x ≠ k := Ne.symm (hmiss k w (by simp))
    have hmiss' : ∀ k' w', (k', w') ∈ tl → k' ≠ x := by
      intro k' w' hmem
      exact hmiss k' w' (by simp [hmem])
    have hih := ih hmiss'
    simp only [List.cons_append, envUpdate_miss _ _ _ _ _ hne,
      hih]

theorem mkListCopyEnv_cur (head nh tail cur : Option Addr)
    (nds : List Addr) :
    envLookup (mkListCopyEnv head nh tail cur nds) "cur" =
      some (.ptrVal cur) := by
  simp only [mkListCopyEnv]
  rw [envLookup_append_miss _ _ _
    (fun k v hmem hcon => by
      have := ndShadows_keys nds k v hmem
      rw [this] at hcon
      exact absurd hcon (by decide))]
  simp [mkListCopyBase, envLookup,
    show ("cur" : String) ≠ "tail" by decide,
    show ("cur" : String) ≠ "new_head" by decide,
    show ("cur" : String) ≠ "head" by decide]

theorem mkListCopyEnv_tail (head nh tail cur : Option Addr)
    (nds : List Addr) :
    envLookup (mkListCopyEnv head nh tail cur nds) "tail" =
      some (.ptrVal tail) := by
  simp only [mkListCopyEnv]
  rw [envLookup_append_miss _ _ _
    (fun k v hmem hcon => by
      have := ndShadows_keys nds k v hmem
      rw [this] at hcon
      exact absurd hcon (by decide))]
  simp [mkListCopyBase, envLookup]

theorem mkListCopyEnv_new_head (head nh tail cur : Option Addr)
    (nds : List Addr) :
    envLookup (mkListCopyEnv head nh tail cur nds) "new_head" =
      some (.ptrVal nh) := by
  simp only [mkListCopyEnv]
  rw [envLookup_append_miss _ _ _
    (fun k v hmem hcon => by
      have := ndShadows_keys nds k v hmem
      rw [this] at hcon
      exact absurd hcon (by decide))]
  simp [mkListCopyBase, envLookup,
    show ("new_head" : String) ≠ "head" by decide]

theorem mkListCopyEnv_head (head nh tail cur : Option Addr)
    (nds : List Addr) :
    envLookup (mkListCopyEnv head nh tail cur nds) "head" =
      some (.ptrVal head) := by
  simp only [mkListCopyEnv]
  rw [envLookup_append_miss _ _ _
    (fun k v hmem hcon => by
      have := ndShadows_keys nds k v hmem
      rw [this] at hcon
      exact absurd hcon (by decide))]
  simp [mkListCopyBase, envLookup]

theorem mkListCopyEnv_nd_latest (head nh tail cur : Option Addr)
    (nd : Addr) (nds : List Addr) :
    envLookup
      (mkListCopyEnv head nh tail cur (nd :: nds)) "nd" =
      some (.ptrVal (some nd)) := by
  simp [mkListCopyEnv, ndShadows, envLookup]

/-! ## Forward mirror (chase with per-node allocation) -/

/-- Copy chase: each step loads the payload and link (loud on
    miss), allocates one fresh cell, stores the payload, clears
    the fresh link, then appends — head-case (`tail = none`)
    seeds the new head, interior-case swings the old tail link.
    Fuel bounds the chase by the remaining segment length. -/
def listCopyChase (F : Nat) (m : Mem) (cur nh tail : Option Addr) :
    Result (Mem × Option Addr × Option Addr) :=
  match cur with
  | none => .ok (m, nh, tail)
  | some a =>
    match F with
    | 0 => .error .AssertFail
    | F + 1 =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 0 with
        | .error e => .error e
        | .ok w =>
          match memLoad m a b.tag 1 with
          | .error e => .error e
          | .ok w' =>
            let (m1, nd) := memAlloc m 2
            match memStore m1 nd nd 0 w with
            | .error e => .error e
            | .ok m2 =>
              match memStore m2 nd nd 1 (linkWord none) with
              | .error e => .error e
              | .ok m3 =>
                match tail with
                | none =>
                  listCopyChase F m3 (addrOfWord w')
                    (some nd) (some nd)
                | some p =>
                  match memFind m3 p with
                  | none => .error .AssertFail
                  | some bp =>
                    match memStore m3 p bp.tag 1
                        (linkWord (some nd)) with
                    | .error e => .error e
                    | .ok m4 =>
                      listCopyChase F m4 (addrOfWord w') nh
                        (some nd)

/-- Entry mirror: chase from the head with empty destination,
    then return the new head. -/
def listCopyFwd (F : Nat) (m : Mem) (head : Option Addr) :
    Result (Mem × Option Addr) :=
  match listCopyChase F m head none none with
  | .error e => .error e
  | .ok (m', nh', _) => .ok (m', nh')

/-! ## Copy kit (per-step transports) -/

/-- A store preserves the `next` counter (the ok-value reuses
    the pre-store counter). -/
theorem memStore_next {m m' : Mem} {a : Addr} {t i : Nat}
    {x : BitVec 32}
    (hstore : memStore m a t i x = .ok m') : m'.next = m.next := by
  have hex1 : ∃ b, memFind m a = some b := by
    unfold memStore at hstore
    cases hF : memFind m a with
    | none => simp [hF] at hstore
    | some b => exact ⟨b, rfl⟩
  obtain ⟨b, hF⟩ := hex1
  unfold memStore at hstore
  rw [hF] at hstore
  dsimp only at hstore
  split at hstore
  · simp at hstore
  · split at hstore
    · simp at hstore
    · split at hstore
      · simp only [Except.ok.injEq] at hstore
        cases hstore
        rfl
      · simp at hstore

/-- A successful load pins the tag (the `b.tag != t` guard
    must have passed — connects the step's existential tag with
    the caller's node tag). -/
theorem memLoad_tag {m : Mem} {a t i : Nat} {x : BitVec 32}
    {b : Block} (hload : memLoad m a t i = .ok x)
    (hfind : memFind m a = some b) : t = b.tag := by
  unfold memLoad at hload
  rw [hfind] at hload
  by_cases heq : b.tag = t
  · exact heq.symm
  · simp [heq] at hload

/-- Exactness survives an allocation with room to spare (the
    fresh cell's bound comes from the room hypothesis, old cells
    ride the allocation untouched). -/
theorem hex_alloc {m : Mem}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    {C len : Nat} (hC : C + 1 < 2 ^ 32)
    (hroom : m.next + len ≤ C)
    (d : List (BitVec 32)) :
    ∀ y, (memFind (memAllocData m d).1 y).isSome = true →
      y + 1 < 2 ^ 32 := by
  intro y hy
  have hnd : (memAllocData m d).2 = m.next := memAllocData_next m d
  by_cases heq : y = (memAllocData m d).2
  · subst heq
    rw [hnd] at *
    have hle : m.next ≤ C :=
      Nat.le_trans (Nat.le_add_right _ _) hroom
    have hle1 : m.next + 1 ≤ C + 1 := Nat.add_le_add_right hle 1
    exact Nat.lt_of_le_of_lt hle1 hC
  · have hne : y ≠ m.next := by
      rw [← hnd]
      exact heq
    have hfind := memFind_memAllocData_other m d y hne
    rw [hfind] at hy
    exact hex _ hy

/-- Membership survives a store elsewhere (forward twin of
    `SegMem_of_store`: the footprint router — the `there` case
    re-routes membership). -/
theorem SegMem_store_other_fwd {m m' : Mem} {s : Option Addr}
    {b x : Addr} {t i : Nat} {v : BitVec 32}
    (hmem : SegMem (m := m) s b)
    (hout : ∀ c, SegMem (m := m) s c → c ≠ x)
    (hstore : memStore m x t i v = .ok m') :
    SegMem (m := m') s b := by
  revert hout
  induction hmem with
  | here hnode =>
    intro hout
    exact .here (nodeAt_store_other_fwd hnode hstore
      (hout _ (.here hnode)))
  | there hnode hmem ih =>
    intro hout
    exact .there (nodeAt_store_other_fwd hnode hstore
      (hout _ (.here hnode)))
      (ih (fun c hc => hout c (.there hnode hc)))

/-- Membership survives an allocation elsewhere (forward twin
    for `memAllocData`: the fresh address is outside). -/
theorem SegMem_alloc_other_fwd {m : Mem} {s : Option Addr}
    {b : Addr} (hmem : SegMem (m := m) s b)
    (hout : ∀ c, SegMem (m := m) s c → c ≠ m.next)
    (d : List (BitVec 32)) :
    SegMem (m := (memAllocData m d).1) s b := by
  revert hout
  induction hmem with
  | here hnode =>
    intro hout
    exact .here (nodeAt_alloc_other hnode d
      (hout _ (.here hnode)))
  | there hnode hmem ih =>
    intro hout
    exact .there (nodeAt_alloc_other hnode d
      (hout _ (.here hnode)))
      (ih (fun c hc => hout c (.there hnode hc)))

/-- A segment carrying a per-node footprint bound (the copy
    invariant bundles the below-mark source bound and the
    above-mark destination bound into the derivation itself, so
    transports never need cross-memory alignment — the bound
    travels with its node). -/
inductive BoundedSeg (m : Mem) (n₀ : Nat) (P : Addr → Prop) :
    Option Addr → List (BitVec 32) → Prop
  | nil : BoundedSeg m n₀ P none []
  | cons {a t v n vs} : nodeAt m a t v n → P a →
      BoundedSeg m n₀ P n vs →
      BoundedSeg m n₀ P (some a) (v :: vs)

/-- Forget the bounds (for the plain-`ListSeg` kit). -/
theorem BoundedSeg.toListSeg {m : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {vs : List (BitVec 32)}
    (h : BoundedSeg m n₀ P s vs) : ListSeg m s vs := by
  induction h with
  | nil => exact .nil
  | cons hnode _ _ ih => exact .cons hnode ih

/-- A bounded segment rides a store at an outside address
    (the footprint router — the `there` case re-routes
    membership; outsideness is per-node, discharged fresh from
    the mark or the carried arithmetic). -/
theorem BoundedSeg.store_other {m m' : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {vs : List (BitVec 32)}
    {x : Addr} {t i : Nat} {v : BitVec 32}
    (h : BoundedSeg m n₀ P s vs)
    (hout : ∀ a t v n, nodeAt m a t v n → a ≠ x)
    (hstore : memStore m x t i v = .ok m') :
    BoundedSeg m' n₀ P s vs := by
  revert hout
  induction h with
  | nil =>
    intro _
    exact .nil
  | cons hnode hP _ ih =>
    intro hout
    exact .cons (nodeAt_store_other_fwd hnode hstore
        (hout _ _ _ _ hnode))
      hP (ih hout)

/-- A bounded segment rides an allocation (per-node freshness
    against the high-water mark). -/
theorem BoundedSeg.alloc_other {m : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {vs : List (BitVec 32)}
    (h : BoundedSeg m n₀ P s vs)
    (hout : ∀ a t v n, nodeAt m a t v n → a ≠ m.next)
    (d : List (BitVec 32)) :
    BoundedSeg (memAllocData m d).1 n₀ P s vs := by
  revert hout
  induction h with
  | nil =>
    intro _
    exact .nil
  | cons hnode hP _ ih =>
    intro hout
    exact .cons (nodeAt_alloc_other hnode d (hout _ _ _ _ hnode))
      hP (ih hout)

/-- The carried bound at a footprint address: joint induction
    on the segment (the derivation re-routes through link
    alignment — same memory throughout). -/
theorem BoundedSeg_mem {m : Mem} {n₀ : Nat} {P : Addr → Prop}
    {s : Option Addr} {vs : List (BitVec 32)}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hB : BoundedSeg m n₀ P s vs)
    {a : Addr} (hmem : SegMem (m := m) s a) : P a := by
  revert hmem
  induction hB with
  | nil =>
    intro hmem
    cases hmem
  | cons hnode hP t2B ih =>
    intro hmem
    cases hmem with
    | here _ => exact hP
    | there hnodeQ hmemT =>
      have heq := nodeAt_link_unique hnode hnodeQ hex
        (ListSeg_start_alloc (BoundedSeg.toListSeg t2B))
        (SegMem_head_alloc hmemT)
      rw [← heq] at hmemT
      exact ih hmemT

/-- Footprint outsideness from a bounded segment (the carried
    bound plus a per-address separator). -/
theorem BoundedSeg_outside {m : Mem} {n₀ : Nat} {P : Addr → Prop}
    {s : Option Addr} {vs : List (BitVec 32)} {x : Addr}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hB : BoundedSeg m n₀ P s vs)
    (hout : ∀ a, P a → a ≠ x)
    {a : Addr} (hmem : SegMem (m := m) s a) : a ≠ x :=
  hout _ (BoundedSeg_mem hex hB hmem)

/-- A store into a known cell succeeds (tag, liveness, and
    bounds all discharge from the cell fact). -/
theorem memStore_cellsAt_ok {m : Mem} {a t : Nat}
    {l : List (BitVec 32)} {i : Nat} {x : BitVec 32}
    (hcell : cellsAt m a t l) (hlt : i < l.length) :
    ∃ m', memStore m a t i x = .ok m' := by
  have hfind : memFind m a = some ⟨t, true, l⟩ := hcell
  have hok : memStore m a t i x =
      .ok ⟨m.next, (a, ⟨t, true, l.set i x⟩) :: m.blocks,
        m.blocks64⟩ := by
    unfold memStore
    rw [hfind]
    simp [hlt]
  exact ⟨_, hok⟩

/-- A bounded segment rides an allocation plus two fresh-cell
    stores (the `alloc_stores_other` kit lemma carrying the
    bound — outsideness is the allocator invariant). -/
theorem BoundedSeg.alloc_stores_other {m : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {vs : List (BitVec 32)}
    (h : BoundedSeg m n₀ P s vs)
    (hmfresh : memFind m m.next = none)
    {m1 m2 m3 : Mem} {a' : Addr}
    {t1 i1 : Nat} {x1 : BitVec 32}
    {t2 i2 : Nat} {x2 : BitVec 32}
    (ha' : a' = m.next)
    (halloc : m1 = (memAlloc m 2).1)
    (hstore1 : memStore m1 a' t1 i1 x1 = .ok m2)
    (hstore2 : memStore m2 a' t2 i2 x2 = .ok m3) :
    BoundedSeg m3 n₀ P s vs := by
  have hdiff : ∀ (c t : Nat) (v : BitVec 32) (n : Option Addr),
      nodeAt m c t v n → c ≠ m.next := by
    intro c t v n hc heq
    have hfind : memFind m c = some _ := hc
    rw [heq] at hfind
    rw [hmfresh] at hfind
    simp at hfind
  have hbridge : (memAlloc m 2).1 =
      (memAllocData m (List.replicate 2 0)).1 := rfl
  induction h with
  | nil => exact .nil
  | cons hnode hP _ ih =>
      have h1 := nodeAt_alloc_other hnode (List.replicate 2 0)
        (hdiff _ _ _ _ hnode)
      rw [← hbridge, ← halloc] at h1
      have h2 := nodeAt_store_other_fwd h1 hstore1 (by
        rw [ha']
        exact hdiff _ _ _ _ hnode)
      exact .cons
        (nodeAt_store_other_fwd h2 hstore2 (by
          rw [ha']
          exact hdiff _ _ _ _ hnode))
        hP ih

/-- Destination snoc with the carried bound (bounded twin of
    `ListSeg.swing_snoc`: swing the old tail link and append the
    fresh cell — one induction that replaces the tail's
    ascription at its address and extends at the end; the
    nonempty-tail contradiction mirrors the `ListSeg` version). -/
theorem BoundedSeg_swing_snoc {m m' : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {pref : List (BitVec 32)}
    {p nd : Addr} {tp tnd : Nat} {wp wnd : BitVec 32}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (h : BoundedSeg m n₀ P s pref)
    (hlast : nodeAt m p tp wp none)
    (hmemtail : SegMem (m := m) s p)
    (hstore : memStore m p tp 1 (linkWord (some nd)) = .ok m')
    (hswingP : nodeAt m' p tp wp (some nd))
    (hnd : nodeAt m' nd tnd wnd none)
    (hPp : P p) (hPnd : P nd) :
    BoundedSeg m' n₀ P s (pref ++ [wnd]) := by
  induction h with
  | nil =>
    cases hmemtail
  | cons hnode hP t2 ih =>
    rename_i a₀ t₀ v₀ nL vs₀
    by_cases heq : a₀ = p
    · subst heq
      have h1 := hnode
      have h2 := hlast
      unfold nodeAt cellsAt at h1 h2
      have hpl := h1.symm.trans h2
      simp only [Option.some.injEq, Block.mk.injEq,
        List.cons.injEq] at hpl
      have hvw : _ = wp := hpl.2.2.1
      rw [hvw]
      cases t2 with
      | nil =>
        exact .cons hswingP hPp (.cons hnd hPnd .nil)
      | cons h3 hP3 _ =>
        exact False.elim (linkWord_none_ne_some
          (hex _ (by
            have h3c := h3
            unfold nodeAt cellsAt at h3c
            simp [h3c]))
          hpl.2.2.2.1.symm)
    · cases hmemtail with
      | here _ => exact absurd rfl heq
      | there hnodeQ hT =>
        have halign := nodeAt_link_unique hnode hnodeQ hex
          (ListSeg_start_alloc (BoundedSeg.toListSeg t2))
          (SegMem_head_alloc hT)
        rw [← halign] at hT
        exact .cons (nodeAt_store_other_fwd hnode hstore heq)
          hP (ih hT)

/-- Destination reachability rides an allocation plus two
    fresh-cell stores (the three-step transport for the copy
    tail — the transported addresses are the original ones, so
    allocator freshness discharges every stage). -/
theorem SegMem_alloc_stores_other_fwd {m : Mem} {s : Option Addr}
    {b : Addr} (hmem : SegMem (m := m) s b)
    (hmfresh : memFind m m.next = none)
    {m1 m2 m3 : Mem} {nd : Addr}
    {t1 i1 : Nat} {x1 : BitVec 32}
    {t2 i2 : Nat} {x2 : BitVec 32}
    (hnd : nd = m.next)
    (halloc : m1 = (memAlloc m 2).1)
    (hstore1 : memStore m1 nd t1 i1 x1 = .ok m2)
    (hstore2 : memStore m2 nd t2 i2 x2 = .ok m3) :
    SegMem (m := m3) s b := by
  have hdiff : ∀ (c t : Nat) (v : BitVec 32) (n : Option Addr),
      nodeAt m c t v n → c ≠ m.next := by
    intro c t v n hc heq
    have hfind : memFind m c = some _ := hc
    rw [heq] at hfind
    rw [hmfresh] at hfind
    simp at hfind
  have hbridge : (memAlloc m 2).1 =
      (memAllocData m (List.replicate 2 0)).1 := rfl
  induction hmem with
  | here hnode =>
      have h1 := nodeAt_alloc_other hnode (List.replicate 2 0)
        (hdiff _ _ _ _ hnode)
      rw [← hbridge, ← halloc] at h1
      have h2 := nodeAt_store_other_fwd h1 hstore1 (by
        rw [hnd]
        exact hdiff _ _ _ _ hnode)
      exact .here (nodeAt_store_other_fwd h2 hstore2 (by
        rw [hnd]
        exact hdiff _ _ _ _ hnode))
  | there hnode _ ih =>
      have h1 := nodeAt_alloc_other hnode (List.replicate 2 0)
        (hdiff _ _ _ _ hnode)
      rw [← hbridge, ← halloc] at h1
      have h2 := nodeAt_store_other_fwd h1 hstore1 (by
        rw [hnd]
        exact hdiff _ _ _ _ hnode)
      exact .there (nodeAt_store_other_fwd h2 hstore2 (by
        rw [hnd]
        exact hdiff _ _ _ _ hnode)) ih

/-- A bounded segment rides a store separated by its carried
    bound (every node's ascription separates it from the stored
    address — the copy swing store). -/
theorem BoundedSeg.store_other_sep {m m' : Mem} {n₀ : Nat}
    {P : Addr → Prop} {s : Option Addr} {vs : List (BitVec 32)}
    {x : Addr} {t i : Nat} {v : BitVec 32}
    (h : BoundedSeg m n₀ P s vs)
    (hsep : ∀ a, P a → a ≠ x)
    (hstore : memStore m x t i v = .ok m') :
    BoundedSeg m' n₀ P s vs := by
  revert hsep
  induction h with
  | nil =>
      intro _
      exact .nil
  | cons hnode hP _ ih =>
      intro hsep
      exact .cons (nodeAt_store_other_fwd hnode hstore
          (hsep _ hP))
        hP (ih hsep)

/-- The swung tail keeps its destination membership: induction
    on the old derivation, replacing the tail's ascription with
    the swung one (`by_cases` on the head address — the replaced
    node continues through its new link, other nodes ride the
    store). -/
theorem SegMem_swing_replace {m m4 : Mem} {nh : Option Addr}
    {pref : List (BitVec 32)}
    {p nd : Addr} {tp : Nat} {w x : BitVec 32}
    (hex : ∀ x, (memFind m x).isSome = true → x + 1 < 2 ^ 32)
    (hdst : ListSeg m nh pref)
    (hmem : SegMem (m := m) nh p)
    (hstore : memStore m p tp 1 x = .ok m4)
    (hswingP : nodeAt m4 p tp w (some nd)) :
    SegMem (m := m4) nh p := by
  revert hmem
  induction hdst with
  | nil =>
    intro hmem
    cases hmem
  | cons hnode t2 ih =>
    rename_i a₀ t₀ v₀ n₀ vs₀
    intro hmem
    cases hmem with
    | here _ => exact .here hswingP
    | there hnodeQ hmemT =>
      by_cases heq : a₀ = p
      · subst heq
        exact .here hswingP
      · have halign := nodeAt_link_unique hnode hnodeQ hex
          (ListSeg_start_alloc t2)
          (SegMem_head_alloc hmemT)
        rw [← halign] at hmemT
        exact .there (nodeAt_store_other_fwd hnodeQ hstore heq)
          (halign ▸ ih hmemT)


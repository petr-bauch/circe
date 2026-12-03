/-
Circe.Mem.Model — the addressful memory model: blocks, layout,
consistency, `memEval`/`memEvalProgStmt`/`memEvalProgFunc`,
`bindMemArgs`, and `oracleNoalias`; transfer instances live in
`Circe.Mem.Agree`.
-/
/- Part: blocks, layout, consistency (split from `Circe.Mem.Model`, line budget;
`Circe.Mem.Model` re-exports this part). -/
import Circe.Base
import Circe.CoreIR
import Circe.Eval

/-- A heap block: allocating-epoch tag + live flag + words. `live`
    mirrors the value-level affine token (`Vec32.freed = !live`;
    `arr32` lists are always live). -/
structure Block where
  tag : Nat
  live : Bool
  data : List (BitVec 32)
  deriving DecidableEq, Repr

/-- A 64-bit heap block: same tag/live discipline as `Block`, holding
    `u64` words (the `vec_alloc_u64` shape, M1b). The two widths live in
    separate maps (no mixed-width block: every `Func` is monomorphized),
    so 32-bit operations never disturb 64-bit pins and vice versa. -/
structure Block64 where
  tag : Nat
  live : Bool
  data : List (BitVec 64)
  deriving DecidableEq, Repr

/-- Flat block map: next-address counter + `Addr → Block` association +
    `Addr → Block64` association. The counter is shared (fresh addresses
    never alias across widths either); each map's lookup only sees its
    own bindings. -/
structure Mem where
  next : Nat
  blocks : List (Nat × Block)
  blocks64 : List (Nat × Block64)
  deriving DecidableEq, Repr

/-- Empty memory (function entry before lifting: nothing allocated). -/
def emptyMem : Mem := ⟨0, [], []⟩

/-- Block lookup (first binding wins). -/
def memFind : Mem → Addr → Option Block
  | ⟨_, [], _⟩, _ => none
  | ⟨n, (k, v) :: rest, g64⟩, a =>
    if a == k then some v else memFind ⟨n, rest, g64⟩ a

theorem memFind_empty (a : Addr) : memFind emptyMem a = none := by
  simp [memFind, emptyMem]

/-- 64-bit block lookup (first binding wins; ignores the 32-bit map). -/
def memFind64 : Mem → Addr → Option Block64
  | ⟨_, _, []⟩, _ => none
  | ⟨n, bs, (k, v) :: rest⟩, a =>
    if a == k then some v else memFind64 ⟨n, bs, rest⟩ a

theorem memFind64_empty (a : Addr) : memFind64 emptyMem a = none := by
  simp [memFind64, emptyMem]

/-- Allocate `data` words with a fresh tag (= fresh address, so distinct
    allocations never alias by construction). The 64-bit map rides along
    untouched. -/
def memAllocData (m : Mem) (data : List (BitVec 32)) : Mem × Addr :=
  let a := m.next
  (⟨m.next + 1, (a, ⟨a, true, data⟩) :: m.blocks, m.blocks64⟩, a)

/-- Allocate 64-bit `data` words with a fresh tag (the 32-bit map rides
    along untouched). -/
def memAllocData64 (m : Mem) (data : List (BitVec 64)) : Mem × Addr :=
  let a := m.next
  (⟨m.next + 1, m.blocks, (a, ⟨a, true, data⟩) :: m.blocks64⟩, a)

/-- Allocate `n` zeroed words (the `malloc` shape). -/
def memAlloc (m : Mem) (n : Nat) : Mem × Addr :=
  memAllocData m (List.replicate n 0)

/-- Allocate `n` zeroed 64-bit words. -/
def memAlloc64 (m : Mem) (n : Nat) : Mem × Addr :=
  memAllocData64 m (List.replicate n 0)

theorem memAllocData_next (m : Mem) (data : List (BitVec 32)) :
    (memAllocData m data).2 = m.next := by
  simp [memAllocData]

theorem memAllocData64_next (m : Mem) (data : List (BitVec 64)) :
    (memAllocData64 m data).2 = m.next := by
  simp [memAllocData64]

theorem memAlloc_next (m : Mem) (n : Nat) :
    (memAlloc m n).2 = m.next := by
  simp [memAlloc, memAllocData_next]

theorem memAlloc64_next (m : Mem) (n : Nat) :
    (memAlloc64 m n).2 = m.next := by
  simp [memAlloc64, memAllocData64_next]

/-- Fresh allocation is found with its tag, live, holding the data. -/
theorem memFind_alloc_hit (m : Mem) (data : List (BitVec 32)) :
    memFind (memAllocData m data).1 (memAllocData m data).2 =
      some ⟨(memAllocData m data).2, true, data⟩ := by
  simp [memAllocData, memFind]

/-- `memFind` ignores the next-address counter and the 64-bit map (only
    the 32-bit map matters). -/
theorem memFind_next_irrelevant (n₁ n₂ : Nat) (bs : List (Nat × Block))
    (g₁ g₂ : List (Nat × Block64))
    (a : Addr) :
    memFind ⟨n₁, bs, g₁⟩ a = memFind ⟨n₂, bs, g₂⟩ a := by
  induction bs with
  | nil => simp [memFind]
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    simp [memFind, ih]

/-- `memFind64` ignores the counter and the 32-bit map. -/
theorem memFind64_next_irrelevant (n₁ n₂ : Nat) (bs₁ bs₂ : List (Nat × Block))
    (g : List (Nat × Block64))
    (a : Addr) :
    memFind64 ⟨n₁, bs₁, g⟩ a = memFind64 ⟨n₂, bs₂, g⟩ a := by
  induction g with
  | nil => simp [memFind64]
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    simp [memFind64, ih]

/-- Allocation preserves every old binding (monotone growth, never
    reuses an address). -/
theorem memFind_alloc_miss (m : Mem) (data : List (BitVec 32)) (a : Addr)
    (h : a ≠ m.next) :
    memFind (memAllocData m data).1 a = memFind m a := by
  obtain ⟨n, bs, g64⟩ := m
  have hbe : (a == n) = false := by
    cases heq : (a == n) with
    | true => exact absurd (beq_iff_eq.mp heq) h
    | false => rfl
  simp only [memAllocData, memFind, hbe, Bool.false_eq_true, ite_false]
  exact memFind_next_irrelevant _ _ _ _ _ _

/-- 64-bit allocation preserves every old 64-bit binding. -/
theorem memFind64_alloc_miss (m : Mem) (data : List (BitVec 64)) (a : Addr)
    (h : a ≠ m.next) :
    memFind64 (memAllocData64 m data).1 a = memFind64 m a := by
  obtain ⟨n, bs, g64⟩ := m
  have hbe : (a == n) = false := by
    cases heq : (a == n) with
    | true => exact absurd (beq_iff_eq.mp heq) h
    | false => rfl
  simp only [memAllocData64, memFind64, hbe, Bool.false_eq_true, ite_false]
  exact memFind64_next_irrelevant _ _ _ _ _ _

/-- 32-bit allocation preserves every 64-bit binding (separate maps). -/
theorem memFind64_alloc32_miss (m : Mem) (data : List (BitVec 32)) (a : Addr) :
    memFind64 (memAllocData m data).1 a = memFind64 m a := by
  obtain ⟨n, bs, g64⟩ := m
  simp only [memAllocData]
  exact memFind64_next_irrelevant _ _ _ _ _ _

/-- 64-bit allocation preserves every 32-bit binding (separate maps). -/
theorem memFind_alloc64_miss (m : Mem) (data : List (BitVec 64)) (a : Addr) :
    memFind (memAllocData64 m data).1 a = memFind m a := by
  obtain ⟨n, bs, g64⟩ := m
  simp only [memAllocData64]
  exact memFind_next_irrelevant _ _ _ _ _ _

/-- Checked load: the block must exist, carry the expected tag (the
    borrow check), be live (no use-after-free), and cover `i`
    (bounds). Anything else is loud (`AssertFail`, `OOB` for bounds —
    the same codes `Eval` reports on the value side). -/
def memLoad (m : Mem) (a : Addr) (t : Nat) (i : Nat) : Result (BitVec 32) :=
  match memFind m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else
      match b.data[i]? with
      | some x => .ok x
      | none => .error .OOB

/-- Fresh `memAlloc` is found with its tag, live, holding zeroes. -/
theorem memFind_memAlloc (m : Mem) (n : Nat) :
    memFind (memAlloc m n).1 (memAlloc m n).2 =
      some ⟨(memAlloc m n).2, true, List.replicate n 0⟩ := by
  have h1 : (memAlloc m n).1 =
      ⟨m.next + 1, (m.next, ⟨m.next, true, List.replicate n 0⟩) ::
        m.blocks, m.blocks64⟩ := rfl
  have h2 : (memAlloc m n).2 = m.next := rfl
  rw [h1, h2]
  simp [memFind]

/-- Fresh 64-bit allocation is found with its tag, live, holding zeroes. -/
theorem memFind64_memAlloc64 (m : Mem) (n : Nat) :
    memFind64 (memAlloc64 m n).1 (memAlloc64 m n).2 =
      some ⟨(memAlloc64 m n).2, true, List.replicate n 0⟩ := by
  have h1 : (memAlloc64 m n).1 =
      ⟨m.next + 1, m.blocks,
        (m.next, ⟨m.next, true, List.replicate n 0⟩) :: m.blocks64⟩ := rfl
  have h2 : (memAlloc64 m n).2 = m.next := rfl
  rw [h1, h2]
  simp [memFind64]

/-- Load from a known live block with matching tag. -/
theorem memLoad_hit (m : Mem) (a t i : Nat) (b : Block) (x : BitVec 32)
    (hfind : memFind m a = some b) (htag : b.tag = t)
    (hlive : b.live = true) (hget : b.data[i]? = some x) :
    memLoad m a t i = .ok x := by
  simp [memLoad, hfind, htag, hlive, hget]

/-- Zeroed words read back `0` in bounds. -/
theorem replicate_getElem?_zero (n i : Nat) (h : i < n) :
    (List.replicate n (0 : BitVec 32))[i]? = some 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.replicate_succ, List.getElem?_cons_succ]
      exact ih i (by omega)

/-- Fresh blocks read back zeroes in bounds. -/
theorem memLoad_alloc_zero (m : Mem) (n i : Nat) (h : i < n) :
    memLoad (memAlloc m n).1 (memAlloc m n).2 (memAlloc m n).2 i =
      .ok 0 := by
  have hfind := memFind_memAlloc m n
  have htag : (⟨(memAlloc m n).2, true, List.replicate n 0⟩ : Block).tag =
      (memAlloc m n).2 := rfl
  have hlive : (⟨(memAlloc m n).2, true, List.replicate n 0⟩ : Block).live =
      true := rfl
  have hget : (⟨(memAlloc m n).2, true,
      List.replicate n 0⟩ : Block).data[i]? = some 0 := by
    have h2 : (memAlloc m n).2 = m.next := memAlloc_next m n
    rw [h2]
    exact replicate_getElem?_zero n i h
  exact memLoad_hit _ _ _ _ _ _ hfind htag hlive hget

/-- Checked store: same tag/liveness/bounds discipline as `memLoad`;
    the data update is exactly `List.set` (the `vecSet` update on the
    value side — see `memStore_vecSet`). -/
def memStore (m : Mem) (a : Addr) (t : Nat) (i : Nat)
    (x : BitVec 32) : Result Mem :=
  match memFind m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else if _ : i < b.data.length then
      .ok ⟨m.next, (a, ⟨b.tag, b.live, b.data.set i x⟩) :: m.blocks,
        m.blocks64⟩
    else .error .OOB

/-- Checked free: consumes the live token (double-free is `AssertFail`,
    like `vecFree_double`); contents kept (value-invisible, M1d). -/
def memFree (m : Mem) (a : Addr) (t : Nat) : Result Mem :=
  match memFind m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else
      .ok ⟨m.next, (a, ⟨b.tag, false, b.data⟩) :: m.blocks, m.blocks64⟩

/-- Checked realloc: same tag/liveness discipline as `memStore`; resize
    preserves the `min(old, new)` prefix and zero-fills growth — exactly
    the `vecRealloc` update on the value side (see `memRealloc_vecRealloc`).
    The address/tag are kept (in-place model: `realloc` never moves the
    block, so the layout pin survives); the counter is untouched. -/
def memRealloc (m : Mem) (a : Addr) (t : Nat) (newSize : Nat) : Result Mem :=
  match memFind m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else
      .ok ⟨m.next, (a, ⟨b.tag, true,
        b.data.take newSize ++ List.replicate (newSize - b.data.length) 0⟩) ::
        m.blocks, m.blocks64⟩

/-! ## 64-bit operations (the `vec_alloc_u64` shape, M1b) -/

/-- Checked 64-bit load: same tag/liveness/bounds discipline as
    `memLoad`, over the 64-bit map. -/
def memLoad64 (m : Mem) (a : Addr) (t : Nat) (i : Nat) : Result (BitVec 64) :=
  match memFind64 m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else
      match b.data[i]? with
      | some x => .ok x
      | none => .error .OOB

/-- Load from a known live 64-bit block with matching tag. -/
theorem memLoad64_hit (m : Mem) (a t i : Nat) (b : Block64) (x : BitVec 64)
    (hfind : memFind64 m a = some b) (htag : b.tag = t)
    (hlive : b.live = true) (hget : b.data[i]? = some x) :
    memLoad64 m a t i = .ok x := by
  simp [memLoad64, hfind, htag, hlive, hget]

/-- Checked 64-bit store (the 32-bit map rides along untouched). -/
def memStore64 (m : Mem) (a : Addr) (t : Nat) (i : Nat)
    (x : BitVec 64) : Result Mem :=
  match memFind64 m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else if _ : i < b.data.length then
      .ok ⟨m.next, m.blocks,
        (a, ⟨b.tag, b.live, b.data.set i x⟩) :: m.blocks64⟩
    else .error .OOB

/-- Checked 64-bit free: consumes the live token, contents kept. -/
def memFree64 (m : Mem) (a : Addr) (t : Nat) : Result Mem :=
  match memFind64 m a with
  | none => .error .AssertFail
  | some b =>
    if b.tag != t then .error .AssertFail
    else if !b.live then .error .AssertFail
    else
      .ok ⟨m.next, m.blocks, (a, ⟨b.tag, false, b.data⟩) :: m.blocks64⟩

/-- 64-bit zeroed words read back `0` in bounds. -/
theorem replicate_getElem?_zero64 (n i : Nat) (h : i < n) :
    (List.replicate n (0 : BitVec 64))[i]? = some 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.replicate_succ, List.getElem?_cons_succ]
      exact ih i (by omega)

/-! ## Layout: which variable pins which `(addr, tag)` -/

/-- Borrow layout: bound variable → address + expected tag. Scalars
    (`i32`/`u32` values) need no entry (no footprint); heap-like values
    (`arr32`/`vecVal`) pin exactly one entry at function entry. -/
abbrev Layout := List (String × Addr × Nat)

/-- Addresses pinned by a layout (the footprint set). -/
def layoutAddrs : Layout → List Addr := List.map (fun p => p.2.1)

/-- Entry footprints are pairwise disjoint (the M3a `oracleNoalias`:
    no two live params alias). Fresh allocation establishes it by
    construction (`memAlloc` never reuses an address). -/
def LayoutNoAlias (π : Layout) : Prop := (layoutAddrs π).Nodup

theorem layoutNoAlias_nil : LayoutNoAlias [] := by
  simp [LayoutNoAlias, layoutAddrs]

/-- Layout lookup (first binding wins). -/
def layoutLookup : Layout → String → Option (Addr × Nat)
  | [], _ => none
  | (k, a, t) :: rest, x =>
    if x = k then some (a, t) else layoutLookup rest x

theorem layoutLookup_hit (k : String) (a : Addr) (t : Nat)
    (rest : Layout) :
    layoutLookup ((k, a, t) :: rest) k = some (a, t) := by
  simp [layoutLookup]

theorem layoutLookup_miss (k x : String) (a : Addr) (t : Nat)
    (rest : Layout) (h : x ≠ k) :
    layoutLookup ((k, a, t) :: rest) x = layoutLookup rest x := by
  simp [layoutLookup, h]

/-! ## Consistency: memory mirrors the values -/

/-- Memory/value consistency: every pinned variable resolves in `ρ` to
    a heap-like value whose words equal the block data, with matching
    tag and a live block. Scalars are unconstrained (no footprint).
    64-bit blocks (`vecVal64`) pin the 64-bit map; boxes (`boxVal`)
    pin a single-word 32-bit block holding `[val]`. -/
def MemConsistent (ρ : Env) (m : Mem) (π : Layout) : Prop :=
  ∀ x a t, layoutLookup π x = some (a, t) →
    (∃ l, (envLookup ρ x = some (.arr32 l) ∨
          ∃ v : Vec32, envLookup ρ x = some (.vecVal v) ∧ v.val = l) ∧
    ∃ b, memFind m a = some b ∧ b.tag = t ∧ b.live = true ∧ b.data = l) ∨
    (∃ v : Vec64, envLookup ρ x = some (.vecVal64 v) ∧
    ∃ b, memFind64 m a = some b ∧ b.tag = t ∧ b.live = true ∧
      b.data = v.val) ∨
    (∃ b : Box32, envLookup ρ x = some (.boxVal b) ∧
    ∃ blk, memFind m a = some blk ∧ blk.tag = t ∧ blk.live = true ∧
      blk.data = [b.val])

/-- The empty layout is consistent with anything. -/
theorem memConsistent_nil (ρ : Env) (m : Mem) : MemConsistent ρ m [] := by
  intro x a t h
  simp [layoutLookup] at h


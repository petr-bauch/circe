/-
Circe.Derived — M3b value-level footprints (C only).

`Validator.derivedNoalias` is the text-level claim (which `RawFunc`s
carry their own noalias evidence); this module is the value-level
counterpart: for every admitted C `Func`, entry binding pins at most
one block, so `oracleNoalias` (pairwise-disjoint footprints) holds by
construction:

- all-scalar `Func`s (`add`, `incr`, `choose` — borrows functionalized
  to values — `add_caller`, `translate`, flow, widths, heap-internal
  `vec_*` whose `malloc`s happen after entry): empty layout;
- single-array `Func`s (`sum`, `sum_caller`, `find_eq`): singleton
  layout (the length-paired stride discipline keeps it to one block).

`add` / `sum` / `vec` already have their `oracleNoalias` witnesses
(`Mem` / `Transfer`); the remaining M3a-fragment shapes land here.
The full `RawFunc → Func` bridge (validate mapping) is M3c work; M3b
stops at both sides independently + the verdict-cache agreement check
(`tests/lean/DerivedNoalias.lean`).
-/
/- Part: composer/entry footprints + cache bridge (split from `Circe.Derived`, line budget;
`Circe.Derived` re-exports this part). -/
import Circe.Mem
import Circe.ReadOnly
import Circe.Validator
import Circe.Emit.Add
import Circe.Emit.Choose
import Circe.Emit.SumTwo
import Circe.Emit.VecAt
import Circe.Emit.VecAtSum
import Circe.Emit.VecReverse
import Circe.Transfer.IniLookup
import Circe.Emit.VecSegReverse
import Circe.Emit.VecRotate
import Circe.Emit.Calls
import Circe.Emit.Struct
import Circe.Emit.Flow
import Circe.Emit.Vec2
import Circe.Emit.VecRealloc
import Circe.Emit.Vec64
import Circe.Emit.Method
import Circe.Emit.Acc
import Circe.Emit.Move
import Circe.Emit.Array
import Circe.Emit.ArraySort
import Circe.Emit.Optional
import Circe.Emit.Box
import Circe.Emit.VecMergeRuns
import Circe.Emit.VecMergeSort
import Circe.Derived.Scalar
import Circe.Derived.Leaf

/-! ## N4d-iv-b2 `_M_realloc_insert` composer: entry binding + footprint -/

/-- Realloc binding pins the owned triple (the composer takes the old
    triple by value plus the position and element words). -/
theorem bindMemArgs_stdVecGrowRealloc (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    bindMemArgs stdVecGrowReallocFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Realloc footprints are a singleton (the old triple is owned; the
    position and element words are pure). -/
theorem oracleNoalias_stdVecGrowRealloc (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    oracleNoalias stdVecGrowReallocFunc
      [.stdVecOwned b len cap, .u64 pos, .i32 x] := by
  have hb : bindMemArgs stdVecGrowReallocFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecGrowRealloc b len cap pos x
  have hn : LayoutNoAlias [("t", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N4d-iv-b2 `emplace_back` composer: entry binding + footprint -/

/-- Emplace binding pins the owned triple (the composer takes the old
    triple by value plus the element word). -/
theorem bindMemArgs_stdVecEmplaceBack (b : Vec32) (len cap : Nat)
    (x : BitVec 32) :
    bindMemArgs stdVecEmplaceBackFunc.args
      [.stdVecOwned b len cap, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Emplace footprints are a singleton (the old triple is owned; the
    element word is pure). -/
theorem oracleNoalias_stdVecEmplaceBack (b : Vec32) (len cap : Nat)
    (x : BitVec 32) :
    oracleNoalias stdVecEmplaceBackFunc
      [.stdVecOwned b len cap, .i32 x] := by
  have hb : bindMemArgs stdVecEmplaceBackFunc.args
      [.stdVecOwned b len cap, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecEmplaceBack b len cap x
  have hn : LayoutNoAlias [("t", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N4d-iv-b2 `push_back` forwarder: entry binding + footprint -/

/-- Push-back binding pins the owned triple (same `(t, x)` params as
    `emplace_back`: the forwarder takes the old triple by value plus
    the element word). -/
theorem bindMemArgs_stdVecPushBack (b : Vec32) (len cap : Nat)
    (x : BitVec 32) :
    bindMemArgs stdVecPushBackFunc.args
      [.stdVecOwned b len cap, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Push-back footprints are a singleton (the old triple is owned; the
    element word is pure). -/
theorem oracleNoalias_stdVecPushBack (b : Vec32) (len cap : Nat)
    (x : BitVec 32) :
    oracleNoalias stdVecPushBackFunc
      [.stdVecOwned b len cap, .i32 x] := by
  have hb : bindMemArgs stdVecPushBackFunc.args
      [.stdVecOwned b len cap, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecPushBack b len cap x
  have hn : LayoutNoAlias [("t", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N7b `reserve` composer: entry binding + footprint -/

/-- Reserve binding pins the owned triple (same `(t, n)` params as the
    index leaf: the composer takes the old triple by value plus the
    requested capacity word). -/
theorem bindMemArgs_stdVecReserve (b : Vec32) (len cap : Nat)
    (n : BitVec 64) :
    bindMemArgs stdVecReserveFunc.args
      [.stdVecOwned b len cap, .u64 n] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Reserve footprints are a singleton (the old triple is owned; the
    requested capacity word is pure). -/
theorem oracleNoalias_stdVecReserve (b : Vec32) (len cap : Nat)
    (n : BitVec 64) :
    oracleNoalias stdVecReserveFunc
      [.stdVecOwned b len cap, .u64 n] := by
  have hb : bindMemArgs stdVecReserveFunc.args
      [.stdVecOwned b len cap, .u64 n] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecReserve b len cap n
  have hn : LayoutNoAlias [("t", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N4d-iv-b2 entry-scoped `operator[]` leaf: entry binding + footprint -/

/-- Index binding pins the owned triple (the leaf takes the triple by
    value plus the index word). -/
theorem bindMemArgs_stdVecGrowIndex (b : Vec32) (len cap : Nat)
    (n : BitVec 64) :
    bindMemArgs stdVecGrowIndexFunc.args
      [.stdVecOwned b len cap, .u64 n] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Index footprints are a singleton (the old triple is owned; the
    index word is pure). -/
theorem oracleNoalias_stdVecGrowIndex (b : Vec32) (len cap : Nat)
    (n : BitVec 64) :
    oracleNoalias stdVecGrowIndexFunc
      [.stdVecOwned b len cap, .u64 n] := by
  have hb : bindMemArgs stdVecGrowIndexFunc.args
      [.stdVecOwned b len cap, .u64 n] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecGrowIndex b len cap n
  have hn : LayoutNoAlias [("t", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N4d-iv-b2 `vec_push_sum` entry: entry binding + footprint -/

/-- Entry binding: no arguments, empty footprint. -/
theorem bindMemArgs_vecPushSumEntry :
    bindMemArgs vecPushSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl

/-- Entry footprints are trivially disjoint (nothing pinned). -/
theorem oracleNoalias_vecPushSumEntry :
    oracleNoalias vecPushSumEntryFunc [] := by
  exact ⟨_, _, _, bindMemArgs_vecPushSumEntry, layoutNoAlias_nil⟩

/-! ## N7b `vec_reserve_sum` entry: entry binding + footprint -/

/-- Entry binding: no arguments, empty footprint. -/
theorem bindMemArgs_vecReserveSumEntry :
    bindMemArgs vecReserveSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl

/-- Entry footprints are trivially disjoint (nothing pinned). -/
theorem oracleNoalias_vecReserveSumEntry :
    oracleNoalias vecReserveSumEntryFunc [] := by
  exact ⟨_, _, _, bindMemArgs_vecReserveSumEntry, layoutNoAlias_nil⟩

/-! ## N7c iterator leaves: `plEl` / `iterEq` bindings + footprints -/

/-- `plEl` binding pins nothing (two owned offsets). -/
theorem bindMemArgs_stdVecPlusEl (it n : BitVec 64) :
    bindMemArgs
      [{ name := "it", ty := .u 64, role := .owned },
       { name := "n", ty := .u 64, role := .owned }]
      [.u64 it, .u64 n] emptyMem =
      some ([("it", .u64 it), ("n", .u64 n)], emptyMem, []) := by
  rfl

/-- `plEl` footprints are trivially disjoint. -/
theorem oracleNoalias_stdVecPlusEl (it n : BitVec 64) :
    oracleNoalias stdVecPlusElFunc [.u64 it, .u64 n] := by
  have hb : bindMemArgs stdVecPlusElFunc.args [.u64 it, .u64 n] emptyMem =
      some ([("it", .u64 it), ("n", .u64 n)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "it", ty := .u 64, role := .owned },
       { name := "n", ty := .u 64, role := .owned }]
      [.u64 it, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecPlusEl it n
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-- `iterEq` binding pins nothing (two owned offsets). -/
theorem bindMemArgs_stdVecIterEq (a b : BitVec 64) :
    bindMemArgs
      [{ name := "a", ty := .u 64, role := .owned },
       { name := "b", ty := .u 64, role := .owned }]
      [.u64 a, .u64 b] emptyMem =
      some ([("a", .u64 a), ("b", .u64 b)], emptyMem, []) := by
  rfl

/-- `iterEq` footprints are trivially disjoint. -/
theorem oracleNoalias_stdVecIterEq (a b : BitVec 64) :
    oracleNoalias stdVecIterEqFunc [.u64 a, .u64 b] := by
  have hb : bindMemArgs stdVecIterEqFunc.args [.u64 a, .u64 b] emptyMem =
      some ([("a", .u64 a), ("b", .u64 b)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "a", ty := .u 64, role := .owned },
       { name := "b", ty := .u 64, role := .owned }]
      [.u64 a, .u64 b] emptyMem = _
    exact bindMemArgs_stdVecIterEq a b
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-! ## N7c backward shift: entry binding + footprint -/

/-- Shift binding pins the owned triple (the words are pure offsets). -/
theorem bindMemArgs_stdVecShiftBack (b : Vec32) (len cap : Nat)
    (first last result : BitVec 64) :
    bindMemArgs stdVecShiftBackFunc.args
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem =
      some ([("t", .stdVecOwned b len cap), ("first", .u64 first),
        ("last", .u64 last), ("result", .u64 result)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Shift footprints are a singleton (the triple is owned; the words
    are pure). -/
theorem oracleNoalias_stdVecShiftBack (b : Vec32) (len cap : Nat)
    (first last result : BitVec 64) :
    oracleNoalias stdVecShiftBackFunc
      [.stdVecOwned b len cap, .u64 first, .u64 last,
        .u64 result] := by
  have hb : bindMemArgs stdVecShiftBackFunc.args
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem =
      some ([("t", .stdVecOwned b len cap), ("first", .u64 first),
        ("last", .u64 last), ("result", .u64 result)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "first", ty := .u 64, role := .owned },
       { name := "last", ty := .u 64, role := .owned },
       { name := "result", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem = _
    exact bindMemArgs_stdVecShiftBack b len cap first last result
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N7c insert composers: entry bindings + footprints -/

/-- Aux binding pins the owned triple (position and word are pure). -/
theorem bindMemArgs_stdVecInsertAux (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    bindMemArgs stdVecInsertAuxFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Aux footprints are a singleton. -/
theorem oracleNoalias_stdVecInsertAux (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    oracleNoalias stdVecInsertAuxFunc
      [.stdVecOwned b len cap, .u64 pos, .i32 x] := by
  have hb : bindMemArgs stdVecInsertAuxFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecInsertAux b len cap pos x
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Rval binding pins the owned triple (position and word are pure). -/
theorem bindMemArgs_stdVecInsertRval (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    bindMemArgs stdVecInsertRvalFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Rval footprints are a singleton. -/
theorem oracleNoalias_stdVecInsertRval (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    oracleNoalias stdVecInsertRvalFunc
      [.stdVecOwned b len cap, .u64 pos, .i32 x] := by
  have hb : bindMemArgs stdVecInsertRvalFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecInsertRval b len cap pos x
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Forwarder binding pins the owned triple (position and word are pure). -/
theorem bindMemArgs_stdVecInsert (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    bindMemArgs stdVecInsertFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Forwarder footprints are a singleton. -/
theorem oracleNoalias_stdVecInsert (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) (x : BitVec 32) :
    oracleNoalias stdVecInsertFunc
      [.stdVecOwned b len cap, .u64 pos, .i32 x] := by
  have hb : bindMemArgs stdVecInsertFunc.args
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos),
        ("x", .i32 x)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned },
       { name := "x", ty := .i 32, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos, .i32 x] emptyMem = _
    exact bindMemArgs_stdVecInsert b len cap pos x
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N7c `vec_insert_sum` entry: entry binding + footprint -/

/-- Entry binding: no arguments, empty footprint. -/
theorem bindMemArgs_vecInsertSumEntry :
    bindMemArgs vecInsertSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl

/-- Entry footprints are trivially disjoint (nothing pinned). -/
theorem oracleNoalias_vecInsertSumEntry :
    oracleNoalias vecInsertSumEntryFunc [] := by
  exact ⟨_, _, _, bindMemArgs_vecInsertSumEntry, layoutNoAlias_nil⟩

/-! ## N7d forward shift: entry binding + footprint -/

/-- Shift-down binding pins the owned triple (the words are pure offsets). -/
theorem bindMemArgs_stdVecShiftDown (b : Vec32) (len cap : Nat)
    (first last result : BitVec 64) :
    bindMemArgs stdVecShiftDownFunc.args
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem =
      some ([("t", .stdVecOwned b len cap), ("first", .u64 first),
        ("last", .u64 last), ("result", .u64 result)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Shift-down footprints are a singleton (the triple is owned; the words
    are pure). -/
theorem oracleNoalias_stdVecShiftDown (b : Vec32) (len cap : Nat)
    (first last result : BitVec 64) :
    oracleNoalias stdVecShiftDownFunc
      [.stdVecOwned b len cap, .u64 first, .u64 last,
        .u64 result] := by
  have hb : bindMemArgs stdVecShiftDownFunc.args
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem =
      some ([("t", .stdVecOwned b len cap), ("first", .u64 first),
        ("last", .u64 last), ("result", .u64 result)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "first", ty := .u 64, role := .owned },
       { name := "last", ty := .u 64, role := .owned },
       { name := "result", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 first, .u64 last, .u64 result]
      emptyMem = _
    exact bindMemArgs_stdVecShiftDown b len cap first last result
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N7d erase composers: entry bindings + footprints -/

/-- Erase-core binding pins the owned triple (position is pure). -/
theorem bindMemArgs_stdVecEraseCore (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) :
    bindMemArgs stdVecEraseCoreFunc.args
      [.stdVecOwned b len cap, .u64 pos] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Erase-core footprints are a singleton. -/
theorem oracleNoalias_stdVecEraseCore (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) :
    oracleNoalias stdVecEraseCoreFunc
      [.stdVecOwned b len cap, .u64 pos] := by
  have hb : bindMemArgs stdVecEraseCoreFunc.args
      [.stdVecOwned b len cap, .u64 pos] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos] emptyMem = _
    exact bindMemArgs_stdVecEraseCore b len cap pos
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Erase-forwarder binding pins the owned triple (position is pure). -/
theorem bindMemArgs_stdVecErase (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) :
    bindMemArgs stdVecEraseFunc.args
      [.stdVecOwned b len cap, .u64 pos] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
  rfl

/-- Erase-forwarder footprints are a singleton. -/
theorem oracleNoalias_stdVecErase (b : Vec32) (len cap : Nat)
    (pos : BitVec 64) :
    oracleNoalias stdVecEraseFunc
      [.stdVecOwned b len cap, .u64 pos] := by
  have hb : bindMemArgs stdVecEraseFunc.args
      [.stdVecOwned b len cap, .u64 pos] emptyMem =
      some ([("t", .stdVecOwned b len cap), ("pos", .u64 pos)],
        ⟨1, [(0, ⟨0, !b.freed, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩),
          (0, ⟨0, true, (BitVec.ofNat 32 len) ::
          (BitVec.ofNat 32 cap) :: b.val⟩)], []⟩,
        [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .vecBlock, role := .owned },
       { name := "pos", ty := .u 64, role := .owned }]
      [.stdVecOwned b len cap, .u64 pos] emptyMem = _
    exact bindMemArgs_stdVecErase b len cap pos
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N7d `vec_erase_sum` entry: entry binding + footprint -/

/-- Entry binding: no arguments, empty footprint. -/
theorem bindMemArgs_vecEraseSumEntry :
    bindMemArgs vecEraseSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl

/-- Entry footprints are trivially disjoint (nothing pinned). -/
theorem oracleNoalias_vecEraseSumEntry :
    oracleNoalias vecEraseSumEntryFunc [] := by
  exact ⟨_, _, _, bindMemArgs_vecEraseSumEntry, layoutNoAlias_nil⟩

/-! ## Cache bridge (discharged by the executable check) -/

/-- Bridge: on a `noalias` verdict the gate admits. The premise
    (`o.verdict = .noalias` for every M3b `derivedNoalias` claim with
    live params) is discharged by the executable cache-agreement check
    (`tests/lean/DerivedNoalias.lean`, run in `tools/check.sh`), not by
    proof — the checked-in `verdicts.txt` stays a cache, and the check
    fails on any drift. -/
theorem derived_bridge_noalias (o : OracleFact) (h : o.verdict = .noalias) :
    verdictAdmits o.verdict = true := by
  simp [verdictAdmits, h]

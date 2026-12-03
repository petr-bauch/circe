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
/- Part: all-scalar through span footprints (split from `Circe.Derived`, line budget;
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

/-! ## All-scalar shapes: empty footprint -/

/-- `incr` binding pins nothing (borrow functionalized to a value). -/
theorem oracleNoalias_incr (p : BitVec 32) :
    oracleNoalias
      ⟨"incr", [{ name := "p", ty := .i 32, role := .mutBorrow 0 }], .i 32,
       .return_ (.add (.var "p") (.lit (.i32 1)))⟩ [.i32 p] := by
  exact ⟨_, _, _, bindMemArgs_incr p, layoutNoAlias_nil⟩

/-- `reborrow` binding pins nothing (sequential reborrows
    functionalized to a value; the sequencing license — L2-ordered
    disjoint ranges over one F0-resolved address — is gate-side). -/
theorem oracleNoalias_reborrow (x : BitVec 32) :
    oracleNoalias
      ⟨"_Z14alias_reborrowRi", [{ name := "x", ty := .i 32, role := .mutBorrow 0 }],
       .i 32,
       .seq (.let_ "t" (.i 32) (.add (.var "x") (.lit (.i32 1))))
            (.return_ (.add (.var "t") (.lit (.i32 2))))⟩ [.i32 x] := by
  exact ⟨_, _, _, bindMemArgs_reborrow x, layoutNoAlias_nil⟩

/-- `reborrow34` binding pins nothing (same licenses, `3`/`4`). -/
theorem oracleNoalias_reborrow34 (x : BitVec 32) :
    oracleNoalias
      ⟨"_Z16alias_reborrow34Ri", [{ name := "x", ty := .i 32, role := .mutBorrow 0 }],
       .i 32,
       .seq (.let_ "t" (.i 32) (.add (.var "x") (.lit (.i32 3))))
            (.return_ (.add (.var "t") (.lit (.i32 4))))⟩ [.i32 x] := by
  exact ⟨_, _, _, bindMemArgs_reborrow34 x, layoutNoAlias_nil⟩

/-- `wr_pair` binding pins nothing (two disjoint writers
    functionalized to values; the disjointness license — the
    in-order dataflow pin over different param cells plus the
    `noalias` verdict — is gate-side). -/
theorem oracleNoalias_wrPair (p q : BitVec 32) :
    oracleNoalias
      ⟨"wr_pair", [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
        { name := "q", ty := .i 32, role := .mutBorrow 0 }],
       .struct "IPair" [.i 32, .i 32],
       .seq (.let_ "a" (.i 32) (.add (.var "p") (.lit (.i32 1))))
       (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
             (.return_ (.pair (.var "a") (.var "b"))))⟩
      [.i32 p, .i32 q] := by
  exact ⟨_, _, _, bindMemArgs_wrPair p q, layoutNoAlias_nil⟩

/-- `cond_pair` binding pins nothing (branch-masked writer plus
    unconditional writer, functionalized to values; the license is
    gate-side). -/
theorem oracleNoalias_condPair (p q : BitVec 32) (c : Bool) :
    oracleNoalias
      ⟨"cond_pair", [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
        { name := "q", ty := .i 32, role := .mutBorrow 0 },
        { name := "c", ty := .bool, role := .owned }],
       .struct "IPair" [.i 32, .i 32],
       .seq (.let_ "a" (.i 32)
         (.tif (.var "c") (.add (.var "p") (.lit (.i32 1))) (.var "p")))
       (.seq (.let_ "b" (.i 32) (.add (.var "q") (.lit (.i32 2))))
             (.return_ (.pair (.var "a") (.var "b"))))⟩
      [.i32 p, .i32 q, .b c] := by
  exact ⟨_, _, _, bindMemArgs_condPair p q c, layoutNoAlias_nil⟩

/-- `choose` binding pins nothing (both borrows functionalized to
    values; selection is pure). -/
theorem bindMemArgs_choose (b : Bool) (x y : BitVec 32) :
    bindMemArgs
      [{ name := "b", ty := .bool, role := .owned },
       { name := "x", ty := .i 32, role := .mutBorrow 0 },
       { name := "y", ty := .i 32, role := .mutBorrow 0 }]
      [.b b, .i32 x, .i32 y] emptyMem =
      some ([("b", .b b), ("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
  rfl

/-- `choose` entry footprints are trivially disjoint. -/
theorem oracleNoalias_choose (b : Bool) (x y : BitVec 32) :
    oracleNoalias chooseFunc [.b b, .i32 x, .i32 y] := by
  have hb : bindMemArgs chooseFunc.args [.b b, .i32 x, .i32 y] emptyMem =
      some ([("b", .b b), ("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "b", ty := .bool, role := .owned },
       { name := "x", ty := .i 32, role := .mutBorrow 0 },
       { name := "y", ty := .i 32, role := .mutBorrow 0 }]
      [.b b, .i32 x, .i32 y] emptyMem = _
    exact bindMemArgs_choose b x y
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-- `add_caller` binding pins nothing (three owned scalars). -/
theorem bindMemArgs_addCaller (x y z : BitVec 32) :
    bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned },
       { name := "z", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y, .i32 z] emptyMem =
      some ([("x", .i32 x), ("y", .i32 y), ("z", .i32 z)], emptyMem, []) := by
  rfl

/-- `add_caller` entry footprints are trivially disjoint. -/
theorem oracleNoalias_addCaller (x y z : BitVec 32) :
    oracleNoalias addCallerFunc [.i32 x, .i32 y, .i32 z] := by
  have hb : bindMemArgs addCallerFunc.args [.i32 x, .i32 y, .i32 z]
      emptyMem =
      some ([("x", .i32 x), ("y", .i32 y), ("z", .i32 z)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned },
       { name := "z", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y, .i32 z] emptyMem = _
    exact bindMemArgs_addCaller x y z
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-! ## Two-reader footprints (N2a gate wiring: disjoint by construction) -/

/-- `sum_two` binding pins two fresh blocks (the N2a two-reader
    discipline — `twoReaderParams` are exactly `sumTwoFunc.args`). -/
theorem bindMemArgs_sumTwo (l₁ l₂ : List (BitVec 32)) (nv : BitVec 32) :
    bindMemArgs
      [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
       { name := "b", ty := .array (.u 32) 4096, role := .sharedBorrow },
       { name := "n", ty := .u 32, role := .owned }]
      [.arr32 l₁, .arr32 l₂, .u32 nv] emptyMem =
      some ([("a", .arr32 l₁), ("b", .arr32 l₂), ("n", .u32 nv)],
        ⟨2, [(1, ⟨1, true, l₁⟩), (0, ⟨0, true, l₂⟩)], []⟩,
        [("a", 1, 1), ("b", 0, 0)]) := by
  rfl

/-- `sum_two` entry footprints are pairwise disjoint (the N2a
    `twoShared_noalias` fact, over the bound params). -/
theorem oracleNoalias_sumTwo (l₁ l₂ : List (BitVec 32)) (nv : BitVec 32) :
    oracleNoalias sumTwoFunc [.arr32 l₁, .arr32 l₂, .u32 nv] := by
  have hb : bindMemArgs sumTwoFunc.args [.arr32 l₁, .arr32 l₂, .u32 nv]
      emptyMem =
      some ([("a", .arr32 l₁), ("b", .arr32 l₂), ("n", .u32 nv)],
        ⟨2, [(1, ⟨1, true, l₁⟩), (0, ⟨0, true, l₂⟩)], []⟩,
        [("a", 1, 1), ("b", 0, 0)]) := by
    show bindMemArgs
      [{ name := "a", ty := .array (.u 32) 4096, role := .sharedBorrow },
       { name := "b", ty := .array (.u 32) 4096, role := .sharedBorrow },
       { name := "n", ty := .u 32, role := .owned }]
      [.arr32 l₁, .arr32 l₂, .u32 nv] emptyMem = _
    exact bindMemArgs_sumTwo l₁ l₂ nv
  exact ⟨_, _, _, hb, twoShared_noalias⟩

/-! ## N4a: overload / namespace footprints (empty: owned scalars) -/

/-- `add3` binding pins nothing (three owned scalars). -/
theorem bindMemArgs_add3 (x y z : BitVec 32) :
    bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned },
       { name := "c", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y, .i32 z] emptyMem =
      some ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)], emptyMem, []) := by
  rfl

/-- `add3` entry footprints are trivially disjoint. -/
theorem oracleNoalias_add3 (x y z : BitVec 32) :
    oracleNoalias add3Func [.i32 x, .i32 y, .i32 z] := by
  have hb : bindMemArgs add3Func.args [.i32 x, .i32 y, .i32 z]
      emptyMem =
      some ([("a", .i32 x), ("b", .i32 y), ("c", .i32 z)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "a", ty := .i 32, role := .owned },
       { name := "b", ty := .i 32, role := .owned },
       { name := "c", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y, .i32 z] emptyMem = _
    exact bindMemArgs_add3 x y z
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-- Overload-caller binding pins nothing (two owned scalars; shared by
    both entries). -/
theorem bindMemArgs_useAdd (x y : BitVec 32) :
    bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y] emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
  rfl

/-- `use_add` entry footprints are trivially disjoint. -/
theorem oracleNoalias_useAdd (x y : BitVec 32) :
    oracleNoalias useAddFunc [.i32 x, .i32 y] := by
  have hb : bindMemArgs useAddFunc.args [.i32 x, .i32 y]
      emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y] emptyMem = _
    exact bindMemArgs_useAdd x y
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-- `use_ns_add` entry footprints are trivially disjoint. -/
theorem oracleNoalias_useNsAdd (x y : BitVec 32) :
    oracleNoalias useNsAddFunc [.i32 x, .i32 y] := by
  have hb : bindMemArgs useNsAddFunc.args [.i32 x, .i32 y]
      emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y] emptyMem = _
    exact bindMemArgs_useAdd x y
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-! ## N4c: template-instantiation footprints (empty: owned scalars) -/

/-- `use_tadd32` entry footprints are trivially disjoint (same arg
    shape as the overload callers). -/
theorem oracleNoalias_useTadd32 (x y : BitVec 32) :
    oracleNoalias useTadd32Func [.i32 x, .i32 y] := by
  have hb : bindMemArgs useTadd32Func.args [.i32 x, .i32 y]
      emptyMem =
      some ([("x", .i32 x), ("y", .i32 y)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "x", ty := .i 32, role := .owned },
       { name := "y", ty := .i 32, role := .owned }]
      [.i32 x, .i32 y] emptyMem = _
    exact bindMemArgs_useAdd x y
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-- 64-bit instantiation-caller binding pins nothing (two owned
    64-bit scalars). -/
theorem bindMemArgs_useTadd64 (x y : BitVec 64) :
    bindMemArgs
      [{ name := "x", ty := .i 64, role := .owned },
       { name := "y", ty := .i 64, role := .owned }]
      [.i64 x, .i64 y] emptyMem =
      some ([("x", .i64 x), ("y", .i64 y)], emptyMem, []) := by
  rfl

/-- `use_tadd64` entry footprints are trivially disjoint. -/
theorem oracleNoalias_useTadd64 (x y : BitVec 64) :
    oracleNoalias useTadd64Func [.i64 x, .i64 y] := by
  have hb : bindMemArgs useTadd64Func.args [.i64 x, .i64 y]
      emptyMem =
      some ([("x", .i64 x), ("y", .i64 y)], emptyMem, []) := by
    show bindMemArgs
      [{ name := "x", ty := .i 64, role := .owned },
       { name := "y", ty := .i 64, role := .owned }]
      [.i64 x, .i64 y] emptyMem = _
    exact bindMemArgs_useTadd64 x y
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-! ## N4d-i `std::array` footprints: singleton block (reads only) -/

/-- `_S_ref` binding pins the 4-word array (single block) plus the
    owned index word. -/
theorem bindMemArgs_arrayRef (l : List (BitVec 32)) (n : BitVec 64) :
    bindMemArgs
      [{ name := "t", ty := .array (.i 32) 4, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.arr32 l, .u64 n] emptyMem =
      some ([("t", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("t", 0, 0)]) := by
  rfl

/-- `_S_ref` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_arrayRef (l : List (BitVec 32)) (n : BitVec 64) :
    oracleNoalias arrayRefFunc [.arr32 l, .u64 n] := by
  have hb : bindMemArgs arrayRefFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("t", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("t", 0, 0)]) := by
    show bindMemArgs
      [{ name := "t", ty := .array (.i 32) 4, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.arr32 l, .u64 n] emptyMem = _
    exact bindMemArgs_arrayRef l n
  have hn : LayoutNoAlias [("t", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `operator[]` binding pins the 4-word array (single block) plus the
    owned index word. -/
theorem bindMemArgs_arrayAt (l : List (BitVec 32)) (n : BitVec 64) :
    bindMemArgs
      [{ name := "a", ty := .array (.i 32) 4, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.arr32 l, .u64 n] emptyMem =
      some ([("a", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) := by
  rfl

/-- `operator[]` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_arrayAt (l : List (BitVec 32)) (n : BitVec 64) :
    oracleNoalias arrayAtFunc [.arr32 l, .u64 n] := by
  have hb : bindMemArgs arrayAtFunc.args [.arr32 l, .u64 n] emptyMem =
      some ([("a", .arr32 l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) := by
    show bindMemArgs
      [{ name := "a", ty := .array (.i 32) 4, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.arr32 l, .u64 n] emptyMem = _
    exact bindMemArgs_arrayAt l n
  have hn : LayoutNoAlias [("a", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `array_sum` binding pins the 4-word array (single block; the
    `callRet` delegations happen after entry). -/
theorem bindMemArgs_arraySum (a b c d : BitVec 32) :
    bindMemArgs
      [{ name := "a", ty := .array (.i 32) 4, role := .sharedBorrow }]
      [.arr32 [a, b, c, d]] emptyMem =
      some ([("a", .arr32 [a, b, c, d])],
        ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]) := by
  rfl

/-- `array_sum` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_arraySum (a b c d : BitVec 32) :
    oracleNoalias arraySumFunc [.arr32 [a, b, c, d]] := by
  have hb : bindMemArgs arraySumFunc.args [.arr32 [a, b, c, d]] emptyMem =
      some ([("a", .arr32 [a, b, c, d])],
        ⟨1, [(0, ⟨0, true, [a, b, c, d]⟩)], []⟩, [("a", 0, 0)]) := by
    show bindMemArgs
      [{ name := "a", ty := .array (.i 32) 4, role := .sharedBorrow }]
      [.arr32 [a, b, c, d]] emptyMem = _
    exact bindMemArgs_arraySum a b c d
  have hn : LayoutNoAlias [("a", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N9 `insertion_sort` footprints: single block, mutated in place -/

/-- `insertion_sort` binding pins the `N`-word array (single block;
    `bindMemArgs` allocates by value shape, so the `mutBorrow` role
    binds exactly like the `sharedBorrow` reads). -/
theorem bindMemArgs_insertionSort (N : Nat) (l : List (BitVec 32)) :
    bindMemArgs
      [{ name := "a", ty := .array (.u 32) N, role := .mutBorrow 0 }]
      [.arr32 l] emptyMem =
      some ([("a", .arr32 l)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) := by
  rfl

/-- `insertion_sort` footprints are a singleton (trivially disjoint;
    a single `&mut` array is containment — no second reference can
    collide). -/
theorem oracleNoalias_insertionSort (N : Nat) (l : List (BitVec 32)) :
    oracleNoalias (insertionSortFunc N) [.arr32 l] := by
  have hb : bindMemArgs (insertionSortFunc N).args [.arr32 l] emptyMem =
      some ([("a", .arr32 l)],
        ⟨1, [(0, ⟨0, true, l⟩)], []⟩, [("a", 0, 0)]) := by
    show bindMemArgs
      [{ name := "a", ty := .array (.u 32) N, role := .mutBorrow 0 }]
      [.arr32 l] emptyMem = _
    exact bindMemArgs_insertionSort N l
  have hn : LayoutNoAlias [("a", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `array_sort_sum` entry binding pins nothing (no arguments; the
    array is a literal inside the body). -/
theorem bindMemArgs_arraySortSum :
    bindMemArgs arraySortSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) := by
  rfl

/-- `array_sort_sum` entry footprints are empty (trivially disjoint). -/
theorem oracleNoalias_arraySortSum :
    oracleNoalias arraySortSumEntryFunc [] := by
  have hb : bindMemArgs arraySortSumEntryFunc.args [] emptyMem =
      some ([], emptyMem, []) :=
    bindMemArgs_arraySortSum
  exact ⟨_, _, _, hb, layoutNoAlias_nil⟩

/-! ## N4d-ii `std::optional` footprints: 2-word block (reads only) -/

/-- Optional binding pins the 2-word `[payload, engaged]` block (the
    engaged-as-`1`/`0` encoding is the bind-time modeling choice:
    the payload word of a disengaged optional is unobservable when
    guarded, so it binds `0`). -/
theorem bindMemArgs_optVal (nm : String) (v : Option (BitVec 32)) :
    bindMemArgs
      [{ name := nm, ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem =
      some ([(nm, .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [(nm, 0, 0)]) := by
  rfl

/-- `_M_is_engaged` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_optHas (v : Option (BitVec 32)) :
    oracleNoalias optHasFunc [.optVal v] := by
  have hb : bindMemArgs optHasFunc.args [.optVal v] emptyMem =
      some ([("b", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("b", 0, 0)]) := by
    show bindMemArgs
      [{ name := "b", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "b" v
  have hn : LayoutNoAlias [("b", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `has_value` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_optHasValue (v : Option (BitVec 32)) :
    oracleNoalias optHasValueFunc [.optVal v] := by
  have hb : bindMemArgs optHasValueFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Payload `_M_get` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_optGet (v : Option (BitVec 32)) :
    oracleNoalias optGetFunc [.optVal v] := by
  have hb : bindMemArgs optGetFunc.args [.optVal v] emptyMem =
      some ([("p", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("p", 0, 0)]) := by
    show bindMemArgs
      [{ name := "p", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "p" v
  have hn : LayoutNoAlias [("p", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Impl `_M_get` footprints are a singleton (the `callRet`
    delegation happens after entry). -/
theorem oracleNoalias_optImplGet (v : Option (BitVec 32)) :
    oracleNoalias optImplGetFunc [.optVal v] := by
  have hb : bindMemArgs optImplGetFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `operator*` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_optDerefOp (v : Option (BitVec 32)) :
    oracleNoalias optDerefOpFunc [.optVal v] := by
  have hb : bindMemArgs optDerefOpFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `opt_deref` footprints are a singleton (the `callRet` delegations
    happen after entry). -/
theorem oracleNoalias_optDeref (v : Option (BitVec 32)) :
    oracleNoalias optDerefFunc [.optVal v] := by
  have hb : bindMemArgs optDerefFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `value()` footprints are a singleton (the internal check reads
    the caller's cell; the loud arm allocates nothing). -/
theorem oracleNoalias_optValueOp (v : Option (BitVec 32)) :
    oracleNoalias optValueOpFunc [.optVal v] := by
  have hb : bindMemArgs optValueOpFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- The throw helper takes no arguments and allocates nothing. -/
theorem oracleNoalias_optThrow :
    oracleNoalias optThrowFunc [] := by
  have hb : bindMemArgs optThrowFunc.args [] emptyMem =
      some ([], emptyMem, []) := rfl
  have hn : LayoutNoAlias ([] : Layout) := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `opt_val_guarded` footprints are a singleton (the `callRet`
    delegations happen after entry). -/
theorem oracleNoalias_optValue (v : Option (BitVec 32)) :
    oracleNoalias optValueFunc [.optVal v] := by
  have hb : bindMemArgs optValueFunc.args [.optVal v] emptyMem =
      some ([("o", .optVal v)],
        ⟨1, [(0, ⟨0, true,
          match v with
          | some x => [x, 1]
          | none => [0, 0]⟩)], []⟩,
        [("o", 0, 0)]) := by
    show bindMemArgs
      [{ name := "o", ty := optObjTy, role := .sharedBorrow }]
      [.optVal v] emptyMem = _
    exact bindMemArgs_optVal "o" v
  have hn : LayoutNoAlias [("o", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-! ## N4d-iii `std::span` footprints: extent word + reified view (reads only) -/

/-- Span binding pins the `(1 + length)`-word
    `[(BitVec.ofNat 32 length)] ++ l` block (the `{ptr, extent}`
    object model: word `0` is the 32-bit extent, words `1+i` are
    the reified viewed elements). Stated over a general object
    type: `bindMemArgs` dispatches on the value alone, and the two
    span receivers (`spanObjTy`, `spanExtentObjTy`) share the
    `spanVal` value story. -/
theorem bindMemArgs_spanVal (nm : String) (ty : CType)
    (l : List (BitVec 32)) :
    bindMemArgs
      [{ name := nm, ty := ty, role := .sharedBorrow }]
      [.spanVal l] emptyMem =
      some ([(nm, .spanVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [(nm, 0, 0)]) := by
  rfl

/-- `_M_extent` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_spanExtent (l : List (BitVec 32)) :
    oracleNoalias spanExtentFunc [.spanVal l] := by
  have hb : bindMemArgs spanExtentFunc.args [.spanVal l] emptyMem =
      some ([("e", .spanVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("e", 0, 0)]) := by
    show bindMemArgs
      [{ name := "e", ty := spanExtentObjTy, role := .sharedBorrow }]
      [.spanVal l] emptyMem = _
    exact bindMemArgs_spanVal "e" spanExtentObjTy l
  have hn : LayoutNoAlias [("e", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `size` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_spanSize (l : List (BitVec 32)) :
    oracleNoalias spanSizeFunc [.spanVal l] := by
  have hb : bindMemArgs spanSizeFunc.args [.spanVal l] emptyMem =
      some ([("s", .spanVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := spanObjTy, role := .sharedBorrow }]
      [.spanVal l] emptyMem = _
    exact bindMemArgs_spanVal "s" spanObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `operator[]` binding pins the `(1 + length)`-word block plus
    the owned index word (cf. `bindMemArgs_arrayAt`). -/
theorem bindMemArgs_spanIndex (l : List (BitVec 32)) (n : BitVec 64) :
    bindMemArgs
      [{ name := "s", ty := spanObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.spanVal l, .u64 n] emptyMem =
      some ([("s", .spanVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
  rfl

/-- `operator[]` footprints are a singleton (the index is owned;
    the view is read-only). -/
theorem oracleNoalias_spanIndex (l : List (BitVec 32)) (n : BitVec 64) :
    oracleNoalias spanIndexFunc [.spanVal l, .u64 n] := by
  have hb : bindMemArgs spanIndexFunc.args [.spanVal l, .u64 n] emptyMem =
      some ([("s", .spanVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := spanObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.spanVal l, .u64 n] emptyMem = _
    exact bindMemArgs_spanIndex l n
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `span_sum` footprints are a singleton (the loop runs after
    entry over the read-only view). -/
theorem oracleNoalias_spanSum (l : List (BitVec 32)) :
    oracleNoalias spanSumFunc [.spanVal l] := by
  have hb : bindMemArgs spanSumFunc.args [.spanVal l] emptyMem =
      some ([("s", .spanVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := spanObjTy, role := .sharedBorrow }]
      [.spanVal l] emptyMem = _
    exact bindMemArgs_spanVal "s" spanObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- View binding pins the `(1 + length)`-word
    `[(BitVec.ofNat 32 length)] ++ zero-extended-bytes` block (one
    byte per word cell, the word-level abstraction; N7a). -/
theorem bindMemArgs_viewVal (nm : String) (ty : CType)
    (l : List (BitVec 8)) :
    bindMemArgs
      [{ name := nm, ty := ty, role := .sharedBorrow }]
      [.viewVal l] emptyMem =
      some ([(nm, .viewVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) ::
            l.map (fun x => BitVec.ofNat 32 x.toNat)⟩)], []⟩,
        [(nm, 0, 0)]) := by
  rfl

/-- `begin` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_viewBegin (l : List (BitVec 8)) :
    oracleNoalias viewBeginFunc [.viewVal l] := by
  have hb : bindMemArgs viewBeginFunc.args [.viewVal l] emptyMem =
      some ([("s", .viewVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) ::
            l.map (fun x => BitVec.ofNat 32 x.toNat)⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := viewObjTy, role := .sharedBorrow }]
      [.viewVal l] emptyMem = _
    exact bindMemArgs_viewVal "s" viewObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `end` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_viewEnd (l : List (BitVec 8)) :
    oracleNoalias viewEndFunc [.viewVal l] := by
  have hb : bindMemArgs viewEndFunc.args [.viewVal l] emptyMem =
      some ([("s", .viewVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) ::
            l.map (fun x => BitVec.ofNat 32 x.toNat)⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := viewObjTy, role := .sharedBorrow }]
      [.viewVal l] emptyMem = _
    exact bindMemArgs_viewVal "s" viewObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `view_sum` footprints are a singleton (the loop runs after
    entry over the read-only view). -/
theorem oracleNoalias_viewSum (l : List (BitVec 8)) :
    oracleNoalias viewSumFunc [.viewVal l] := by
  have hb : bindMemArgs viewSumFunc.args [.viewVal l] emptyMem =
      some ([("s", .viewVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) ::
            l.map (fun x => BitVec.ofNat 32 x.toNat)⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := viewObjTy, role := .sharedBorrow }]
      [.viewVal l] emptyMem = _
    exact bindMemArgs_viewVal "s" viewObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `ini_lookup` footprints are three disjoint singletons (Pillar 5
    slice 1 — the text/section/key views; `dflt` allocates nothing). -/
theorem oracleNoalias_iniLookup (lt ls lk : List (BitVec 8)) (dflt : BitVec 32) :
    oracleNoalias iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] := by
  have hb := bindMemArgs_iniLookup lt ls lk dflt
  have hn : LayoutNoAlias
      [("text", 2, 2), ("section", 1, 1), ("key", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Vector binding pins the `(1 + length)`-word
    `[(BitVec.ofNat 32 length)] ++ l` block (the heap-triple
    snapshot model: word `0` is the length, words `1+i` are the
    reified elements; reads only, N4d-iv-a). Stated over a general
    object type: `bindMemArgs` dispatches on the value alone, and
    both vector receivers share the `stdVecVal` value story. -/
theorem bindMemArgs_stdVecVal (nm : String) (ty : CType)
    (l : List (BitVec 32)) :
    bindMemArgs
      [{ name := nm, ty := ty, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem =
      some ([(nm, .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [(nm, 0, 0)]) := by
  rfl

/-- `size` footprints are a singleton (trivially disjoint). -/
theorem oracleNoalias_stdVecSize (l : List (BitVec 32)) :
    oracleNoalias stdVecSizeFunc [.stdVecVal l] := by
  have hb : bindMemArgs stdVecSizeFunc.args [.stdVecVal l] emptyMem =
      some ([("s", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem = _
    exact bindMemArgs_stdVecVal "s" stdVecObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `operator[]` binding pins the `(1 + length)`-word block plus
    the owned index word (cf. `bindMemArgs_spanIndex`). -/
theorem bindMemArgs_stdVecIndex (l : List (BitVec 32)) (n : BitVec 64) :
    bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecVal l, .u64 n] emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
  rfl

/-- `operator[]` footprints are a singleton (the index is owned;
    the view is read-only). -/
theorem oracleNoalias_stdVecIndex (l : List (BitVec 32)) (n : BitVec 64) :
    oracleNoalias stdVecIndexFunc [.stdVecVal l, .u64 n] := by
  have hb : bindMemArgs stdVecIndexFunc.args [.stdVecVal l, .u64 n] emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecVal l, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecIndex l n
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Reverse binding pins the `(1 + length)`-word snapshot
    (`bindMemArgs` dispatches on the value alone, so the entry's
    `mutBorrow` role binds exactly like the `sharedBorrow` reads). -/
theorem bindMemArgs_vecReverse (l : List (BitVec 32)) :
    bindMemArgs vecReverseFunc.args [.stdVecVal l] emptyMem =
      some ([("v", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("v", 0, 0)]) :=
  bindMemArgs_stdVecVal "v" stdVecObjTy l

/-- `vec_reverse` footprints are a singleton (the `callRet`
    delegations happen after entry; stores hit the pinned block). -/
theorem oracleNoalias_vecReverse (l : List (BitVec 32)) :
    oracleNoalias vecReverseFunc [.stdVecVal l] := by
  have hb := bindMemArgs_vecReverse l
  have hn : LayoutNoAlias [("v", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Segment-reverse binding pins the `(1 + length)`-word snapshot
    (the owned `u64` bounds bind by value: env entries only, no
    blocks, no layout — the `stdVecIndex` precedent). -/
theorem bindMemArgs_vecSegReverse (l : List (BitVec 32))
    (lo hi : BitVec 64) :
    bindMemArgs vecSegReverseFunc.args
      [.stdVecVal l, .u64 lo, .u64 hi] emptyMem =
      some ([("v", .stdVecVal l), ("lo", .u64 lo), ("hi", .u64 hi)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("v", 0, 0)]) := by
  rfl

/-- `vec_seg_reverse` footprints are a singleton (the `callRet`
    delegations happen after entry; stores hit the pinned block;
    the owned bounds never touch memory). -/
theorem oracleNoalias_vecSegReverse (l : List (BitVec 32))
    (lo hi : BitVec 64) :
    oracleNoalias vecSegReverseFunc
      [.stdVecVal l, .u64 lo, .u64 hi] := by
  have hb := bindMemArgs_vecSegReverse l lo hi
  have hn : LayoutNoAlias [("v", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- Merge binding pins two snapshots: `tmp` first (addr `0`),
    `a` second (addr `1`) — `bindMemArgs` recurses tail-first,
    so the later-listed vector binds first; owned bounds bind by
    value only. The `mutBorrow` role binds exactly like
    `sharedBorrow` reads (value-dispatched). -/
theorem bindMemArgs_vecMergeRuns (la lt : List (BitVec 32))
    (loB midB hiB : BitVec 64) :
    bindMemArgs VecMergeRuns.mergeRunsFunc.args
      [.stdVecVal la, .stdVecVal lt, .u64 loB, .u64 midB, .u64 hiB]
      emptyMem =
      some ([("a", .stdVecVal la), ("tmp", .stdVecVal lt),
        ("lo", .u64 loB), ("mid", .u64 midB), ("hi", .u64 hiB)],
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lt.length) :: lt⟩)], []⟩,
        [("a", 1, 1), ("tmp", 0, 0)]) := by
  rfl

/-- Caller-memory variant of the merge-runs binding: the two snapshot
    blocks land on fresh addrs above `m₀.next` (so no aliasing with
    caller blocks); `tmp` first, `a` second. -/
theorem bindMemArgsOn_vecMergeRuns (la lt : List (BitVec 32))
    (loB midB hiB : BitVec 64) (m₀ : Mem) :
    bindMemArgs VecMergeRuns.mergeRunsFunc.args
      [.stdVecVal la, .stdVecVal lt, .u64 loB, .u64 midB, .u64 hiB]
      m₀ =
      some ([("a", .stdVecVal la), ("tmp", .stdVecVal lt),
        ("lo", .u64 loB), ("mid", .u64 midB), ("hi", .u64 hiB)],
        ⟨m₀.next + 2, (m₀.next + 1, ⟨m₀.next + 1, true, (BitVec.ofNat 32 la.length) :: la⟩) :: (m₀.next, ⟨m₀.next, true, (BitVec.ofNat 32 lt.length) :: lt⟩) :: m₀.blocks,
          m₀.blocks64⟩,
        [("a", m₀.next + 1, m₀.next + 1),
          ("tmp", m₀.next, m₀.next)]) := by
  rfl

/-- Sort entry binding pins two snapshots: `tmp` first (addr `0`),
    `a` second (addr `1`) — the merge-binding precedent (`tmp`
    later-listed, binds first; owned bounds bind by value only). -/
theorem bindMemArgs_vecMergeSort (la lt : List (BitVec 32)) :
    bindMemArgs VecMergeSort.vecMergeSortFunc.args
      [.stdVecVal la, .stdVecVal lt] emptyMem =
      some ([("a", .stdVecVal la), ("tmp", .stdVecVal lt)],
        ⟨2, [(1, ⟨1, true,
          (BitVec.ofNat 32 la.length) :: la⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lt.length) :: lt⟩)], []⟩,
        [("a", 1, 1), ("tmp", 0, 0)]) := by
  rfl

/-- Rotate binding pins the `(1 + length)`-word snapshot (the owned
    `u64` rotation count binds by value: env entry only, no blocks,
    no layout — the `stdVecIndex` precedent). -/
theorem bindMemArgs_vecRotate (l : List (BitVec 32)) (k : BitVec 64) :
    bindMemArgs vecRotateFunc.args [.stdVecVal l, .u64 k] emptyMem =
      some ([("v", .stdVecVal l), ("k", .u64 k)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("v", 0, 0)]) := by
  rfl

/-- `vec_rotate` footprints are a singleton (the `callProg`
    delegations happen after entry; the body itself never stores;
    the owned count never touches memory). -/
theorem oracleNoalias_vecRotate (l : List (BitVec 32)) (k : BitVec 64) :
    oracleNoalias vecRotateFunc [.stdVecVal l, .u64 k] := by
  have hb := bindMemArgs_vecRotate l k
  have hn : LayoutNoAlias [("v", 0, 0)] := by
    simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `_M_range_check` footprints are a singleton (the guard reads
    the reified length; the throw arm never touches memory). -/
theorem oracleNoalias_stdVecRangeCheck (l : List (BitVec 32))
    (n : BitVec 64) :
    oracleNoalias stdVecRangeCheckFunc [.stdVecVal l, .u64 n] := by
  have hb : bindMemArgs stdVecRangeCheckFunc.args [.stdVecVal l, .u64 n]
      emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecVal l, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecIndex l n
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `at()` footprints are a singleton (guard + read over the same
    reified block). -/
theorem oracleNoalias_stdVecAt (l : List (BitVec 32)) (n : BitVec 64) :
    oracleNoalias stdVecAtFunc [.stdVecVal l, .u64 n] := by
  have hb : bindMemArgs stdVecAtFunc.args [.stdVecVal l, .u64 n] emptyMem =
      some ([("s", .stdVecVal l), ("n", .u64 n)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow },
       { name := "n", ty := .u 64, role := .owned }]
      [.stdVecVal l, .u64 n] emptyMem = _
    exact bindMemArgs_stdVecIndex l n
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `vec_at_one` footprints are a singleton (const-index guard +
    read). -/
theorem oracleNoalias_vecAtOne (l : List (BitVec 32)) :
    oracleNoalias vecAtOneFunc [.stdVecVal l] := by
  have hb : bindMemArgs vecAtOneFunc.args [.stdVecVal l] emptyMem =
      some ([("v", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("v", 0, 0)]) := by
    show bindMemArgs
      [{ name := "v", ty := stdVecObjTy, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem = _
    exact bindMemArgs_stdVecVal "v" stdVecObjTy l
  have hn : LayoutNoAlias [("v", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `vec_at_sum` footprints are a singleton (the guarded loop runs
    after entry over the read-only view). -/
theorem oracleNoalias_vecAtSum (l : List (BitVec 32)) :
    oracleNoalias vecAtSumFunc [.stdVecVal l] := by
  have hb : bindMemArgs vecAtSumFunc.args [.stdVecVal l] emptyMem =
      some ([("s", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem = _
    exact bindMemArgs_stdVecVal "s" stdVecObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩

/-- `vec_read_sum` footprints are a singleton (the loop runs after
    entry over the read-only view). -/
theorem oracleNoalias_stdVecReadSum (l : List (BitVec 32)) :
    oracleNoalias stdVecReadSumFunc [.stdVecVal l] := by
  have hb : bindMemArgs stdVecReadSumFunc.args [.stdVecVal l] emptyMem =
      some ([("s", .stdVecVal l)],
        ⟨1, [(0, ⟨0, true,
          (BitVec.ofNat 32 l.length) :: l⟩)], []⟩,
        [("s", 0, 0)]) := by
    show bindMemArgs
      [{ name := "s", ty := stdVecObjTy, role := .sharedBorrow }]
      [.stdVecVal l] emptyMem = _
    exact bindMemArgs_stdVecVal "s" stdVecObjTy l
  have hn : LayoutNoAlias [("s", 0, 0)] := by simp [LayoutNoAlias, layoutAddrs]
  exact ⟨_, _, _, hb, hn⟩


/-
Circe.Emit.SpecStubs.CoreView — S4 spec stubs, core, array, optional, span and view stubs.

Split from `Circe.Emit.SpecStubs` (line budget); `Circe.Emit.SpecStubs`
re-exports this part.
-/
import Circe.Emit.SpecStubs.Header

/-- Spec stub for the `choose` shape (forward + backward). -/
def emitChooseSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: borrow-return `{name}(bool b, int32_t *x, int32_t *y)`.\n"
  ++ s!"    Base body references: `if b then x else y` / back-propagation pair\n"
  ++ s!"    (cf. emitted `{name}_fwd` / `{name}_back`, `choose_lens_laws`). -/\n"
  ++ s!"def {name}_spec_fwd (b : Bool) (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (if b then x else y)\n"
  ++ s!"def {name}_spec_back (b : Bool) (x y ret : BitVec 32) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  .ok (if b then (ret, y) else (x, ret))\n"
  ++ "\n"
  ++ s!"/-- Edge cases: both selectors, zero / distinct / max inputs. -/\n"
  ++ s!"def {name}_spec_edges : List (Bool × BitVec 32 × BitVec 32) :=\n"
  ++ "  [(true, 0, 0), (true, 1, 2), (false, 1, 2), (false, 0xFFFFFFFF, 0)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: get-put holds on every edge (see `choose_lens_laws`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_back t.1 t.2.1 t.2.2 (if t.1 then t.2.1 else t.2.2))).pretty\n"
  ++ s!"      == (repr ((Except.ok (t.2.1, t.2.2) : Result (BitVec 32 × BitVec 32)))).pretty\n"

/-- Spec stub for the `sum_array` shape. -/
def emitSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumFwd\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t *a, uint32_t n)` (length-paired, wrapping).\n"
  ++ s!"    SumFwd body reference: `prefixSumU32` (cf. emitted `{name}_fwd`, `emit_correct_sum`). -/\n"
  ++ s!"def {name}_spec_fwd " ++ "{n : Nat} (a : BoundedList (BitVec 32) n) : Result (BitVec 32) :=\n"
  ++ "  .ok (prefixSumU32 a.val a.val.length)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty / singleton / max-fuel (length = bound). -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32)) :=\n"
  ++ "  [[], [0], [1], [1, 2, 3], [0xFFFFFFFF, 1]]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the `List.sum` equation holds on every edge\n"
  ++ "    (this one is already the spec — see `sum_correct`; copy into\n"
  ++ "    `Circe.Specs` to build on it). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun l =>\n"
  ++ "    (repr (prefixSumU32 l l.length)).pretty == (repr ((l.take l.length).sum)).pretty\n"

/-- Spec stub for the `sum_two` shape (forward + aliasing edge: both
    readers over the same list reads identically through either pin). -/
def emitSumTwoSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumTwo\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(const uint32_t *a, const uint32_t *b, size_t n)` (two length-paired readers, wrapping).\n"
  ++ s!"    Body reference: the `pairSum` fold (cf. emitted `{name}_fwd`, `emit_correct_sumTwo`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length ∧ n.toNat ≤ b.length then\n"
  ++ "    .ok (pairSum a b n.toNat)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, disjoint readers, aliased readers (`a == b`), `OOB` past either side, wrapping. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × List (BitVec 32) × BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [((([1, 2, 3], [4, 5, 6], 3)), .ok 21),\n"
  ++ "   ((([1, 2], [1, 2], 2)), .ok 6),\n"
  ++ "   ((([], [], 0)), .ok 0),\n"
  ++ "   ((([1], [1, 2], 2)), .error .OOB),\n"
  ++ "   ((([1, 2], [1], 2)), .error .OOB),\n"
  ++ "   ((([0xFFFFFFFF], [1], 1)), .ok 0)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge.\n"
  ++ "    TODO (user): strengthen to a gallery equation over `pairSum`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, b, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a b n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `switch_calc` shape (forward + edges). -/
def emitSwitchCalcSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SwitchCalc\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t x)` (signed switch: 0 \u2192 10, 1 \u2192 x+1, default x\u00d73).\n"
  ++ s!"    Body reference: `switchCalcFwd` (cf. emitted `{name}_fwd`, `emit_correct_switchCalc`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (switchCalcFwd x)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: each case, negatives into default, extremes. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 \u00d7 BitVec 32) :=\n"
  ++ "  [(0, 10), (1, 2), (2, 6), (0xFFFFFFFF, 0xFFFFFFFD), (0x80000000, 0x80000000)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with the dispatch on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8x, want\u27e9 => switchCalcFwd x == want\n"

/-- Spec stub for the `switch_fall` shape (forward + edges). -/
def emitSwitchFallSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SwitchFall\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t x)` (signed switch with fallthrough: 0/1 \u2192 x+1, 2 \u2192 x+110, 3 \u2192 x+100, default x\u00d73).\n"
  ++ s!"    Body reference: `switchFallFwd` (cf. emitted `{name}_fwd`, `emit_correct_switchFall`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (switchFallFwd x)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: each case (stacked + fallthrough), default, extremes. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 \u00d7 BitVec 32) :=\n"
  ++ "  [(0, 1), (1, 2), (2, 112), (3, 103), (4, 12), (0xFFFFFFFF, 0xFFFFFFFD), (0x80000000, 0x80000000)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with the dispatch on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8x, want\u27e9 => switchFallFwd x == want\n"

/-- Spec stub for the `struct_triple` shape (forward + edges). -/
def emitTripleSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.StructTriple\n\n"
  ++ s!"/-- C signature: `int32_t {name}(const Triple *t)` (three-field struct sum: checked x+y+z).\n"
  ++ s!"    Body reference: `tripleSumFwd` (cf. emitted `{name}_fwd`, `emit_correct_tripleSum`). -/\n"
  ++ s!"def {name}_spec_fwd (x y z : BitVec 32) : Result Value :=\n"
  ++ "  tripleSumFwd x y z\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zeros, small sum, boundary sums, overflow errors (both adds). -/\n"
  ++ s!"def {name}_spec_edges : List ((BitVec 32 \u00d7 BitVec 32 \u00d7 BitVec 32) \u00d7 Result Value) :=\n"
  ++ "  [((0, 0, 0), .ok (.i32 0)), ((1, 2, 3), .ok (.i32 6)),\n"
  ++ "   ((0x7FFFFFFF, 0, 0), .ok (.i32 0x7FFFFFFF)),\n"
  ++ "   ((0x7FFFFFFF, 1, 0), .error .Overflow),\n"
  ++ "   ((0, 0x7FFFFFFF, 1), .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8\u27e8x, y, z\u27e9, want\u27e9 =>\n"
  ++ s!"    (repr (tripleSumFwd x y z)).pretty == (repr want).pretty\n"

/-- Spec stub for the `twice_sum` shape (forward + edges). -/
def emitTwiceSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.TwiceSum\n\n"
  ++ s!"/-- C signature: `int32_t {name}(const Point &p)` (two method calls composed with one checked add).\n"
  ++ s!"    Body reference: `twiceSumFwd` (cf. emitted `{name}_fwd`, `evalProgFunc_twiceSum`). -/\n"
  ++ s!"def {name}_spec_fwd (x y : BitVec 32) : Result Value :=\n"
  ++ "  twiceSumFwd x y\n"
  ++ "\n"
  ++ s!"/-- Edge cases: small sums, first-add overflow, second-add overflow. -/\n"
  ++ s!"def {name}_spec_edges : List ((BitVec 32 \u00d7 BitVec 32) \u00d7 Result Value) :=\n"
  ++ "  [((1, 2), .ok (.i32 6)), ((0, 0), .ok (.i32 0)),\n"
  ++ "   ((0x7FFFFFFF, 1), .error .Overflow),\n"
  ++ "   ((0x20000000, 0x20000000), .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8\u27e8x, y\u27e9, want\u27e9 =>\n"
  ++ s!"    (repr (twiceSumFwd x y)).pretty == (repr want).pretty\n"

/-- Spec stub for the `sum_break` shape (forward + edges). -/
def emitSumBreakSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumBreak\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t *a, size_t n)` (bounded prefix sum, stops at the first zero; wrapping).\n"
  ++ s!"    Body reference: the `sumBreakList` fold (cf. emitted `{name}_fwd`, `emit_correct_sumBreak`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length then\n"
  ++ "    .ok (sumBreakList a n.toNat)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, sentinel first, sentinel mid-array, no sentinel, zero bound, `OOB` past the end with no sentinel. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(([], 0), .ok 0), (([0], 1), .ok 0), (([5, 0, 7], 3), .ok 5),\n"
  ++ "   (([5, 7], 2), .ok 12), (([5, 7], 0), .ok 0), (([5, 7], 3), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `sum_continue` shape (forward + edges). -/
def emitSumContinueSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumContinue\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t *a, size_t n)` (bounded prefix sum skipping zeros; wrapping).\n"
  ++ s!"    Body reference: the `sumSkipList` fold (cf. emitted `{name}_fwd`, `emit_correct_sumContinue`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length then\n"
  ++ "    .ok (sumSkipList a n.toNat)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, leading zero skipped, no zeros, zero bound, `OOB` past the end. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(([], 0), .ok 0), (([0, 5], 2), .ok 5), (([5, 7], 2), .ok 12),\n"
  ++ "   (([5, 7], 0), .ok 0), (([5, 7], 3), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `find_first` shape (forward + edges). -/
def emitFindFirstSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.FindFirst\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t *a, size_t n)` (index of first nonzero among the first `n`, or `n` when none).\n"
  ++ s!"    Body reference: the `findFirstIdx` scan (cf. emitted `{name}_fwd`, `emit_correct_findFirst`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=\n"
  ++ "  let k := findFirstIdx a n.toNat 0\n"
  ++ "  if k < a.length ∨ n.toNat ≤ a.length then\n"
  ++ "    .ok (.u32 (BitVec.ofNat 32 k))\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, all-zero prefix, leading zero then nonzero, nonzero first, zero bound, early hit past the bound, walk-off-the-end `OOB`. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result Value) :=\n"
  ++ "  [(([], 0), .ok (.u32 0)), (([0], 1), .ok (.u32 1)), (([0, 5], 2), .ok (.u32 1)),\n"
  ++ "   (([5, 7], 2), .ok (.u32 0)), (([5, 7], 0), .ok (.u32 0)), (([5, 7], 3), .ok (.u32 0)),\n"
  ++ "   (([0, 0], 3), .error .OOB), (([0], 2), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `sum_do` shape (forward + edges). -/
def emitSumDoSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumDo\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t *a, size_t n)` (prefix sum over a do-while; the body runs once unconditionally).\n"
  ++ s!"    Body reference: the `prefixSumU32` fold at `max n 1`, empty-buffer `OOB` (cf. emitted `{name}_fwd`, `emit_correct_sumDo`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=\n"
  ++ "  if a.isEmpty then .error .OOB\n"
  ++ "  else if n.toNat ≤ a.length then\n"
  ++ "    .ok (.u32 (prefixSumU32 a (max n.toNat 1)))\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty at bounds 0 and 1 (`OOB`: the first read is unconditional), head-only at bound 0, bound 1, full prefix, over-long bound (`OOB`). -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 32) × Result Value) :=\n"
  ++ "  [(([], 0), .error .OOB), (([], 1), .error .OOB), (([5], 0), .ok (.u32 5)),\n"
  ++ "   (([5, 7], 1), .ok (.u32 5)), (([5, 7], 2), .ok (.u32 12)), (([5, 7], 3), .error .OOB),\n"
  ++ "   (([0, 5], 2), .ok (.u32 5))]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `clamp` shape (forward + edges). -/
def emitClampSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Clamp\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t x, int32_t lo, int32_t hi)` (signed clamp).\n"
  ++ s!"    Body reference: `clampFwd` (cf. emitted `{name}_fwd`, `emit_correct_clamp`). -/\n"
  ++ s!"def {name}_spec_fwd (x lo hi : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (clampFwd x lo hi)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: below, inside, above, at bounds, inverted-looking extremes. -/\n"
  ++ s!"def {name}_spec_edges : List ((BitVec 32 \u00d7 BitVec 32 \u00d7 BitVec 32) \u00d7 BitVec 32) :=\n"
  ++ "  [((0, 1, 10), 1), ((5, 1, 10), 5), ((20, 1, 10), 10), ((10, 1, 10), 10),\n"
  ++ "   ((0xFFFFFFFF, 0, 10), 0), ((0x80000000, 0x80000000, 0x7FFFFFFF), 0x80000000)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with signed clamp on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8\u27e8x, lo, hi\u27e9, want\u27e9 => clampFwd x lo hi == want\n"

/-- Spec stub for the `abs_i32` shape (forward + edges). -/
def emitAbsSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Abs\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t x)` (signed abs; `INT_MIN` is UB in C, checked-overflow in the model).\n"
  ++ s!"    Body reference: `absFwd` (cf. emitted `{name}_fwd`, `emit_correct_abs`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  absFwd x\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, signs, extremes (`INT_MIN` overflow-checked). -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 \u00d7 Result (BitVec 32)) :=\n"
  ++ "  [(0, .ok 0), (5, .ok 5), (0xFFFFFFFF, .ok 1), (0x7FFFFFFF, .ok 0x7FFFFFFF),\n"
  ++ "   (0x80000000, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with signed abs on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8x, want\u27e9 => (repr (absFwd x)).pretty == (repr want).pretty\n"

/-- Spec stub for the `max` shape (forward + edges). -/
def emitMaxSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Max\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t a, int32_t b)` (signed max).\n"
  ++ s!"    Body reference: `maxFwd` (cf. emitted `{name}_fwd`, `emit_correct_max`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (maxFwd a b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: orderings, equality, signed extremes. -/\n"
  ++ s!"def {name}_spec_edges : List ((BitVec 32 \u00d7 BitVec 32) \u00d7 BitVec 32) :=\n"
  ++ "  [((3, 7), 7), ((7, 3), 7), ((5, 5), 5), ((0x80000000, 0x7FFFFFFF), 0x7FFFFFFF),\n"
  ++ "   ((0xFFFFFFFF, 0), 0), ((0x80000000, 0x80000000), 0x80000000)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with the signed max on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8\u27e8a, b\u27e9, want\u27e9 => maxFwd a b == want\n"

/-- Spec stub for the `count_eq` shape (forward + edges). -/
def emitCountEqSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CountEq\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(const uint32_t *a, size_t n, uint32_t needle)` (length-paired reader, bounded count).\n"
  ++ s!"    Body reference: the `countEqList` fold (cf. emitted `{name}_fwd`, `emit_correct_countEq`). -/\n"
  ++ s!"def {name}_spec_fwd " ++ "{n : Nat} (a : BoundedList (BitVec 32) n) (needle : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (countEqList a.val needle a.val.length)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, no hits, all hits, needle at the bound. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32)) :=\n"
  ++ "  [[], [0], [1], [1, 2, 3, 2], [0xFFFFFFFF, 1]]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with the list count on every edge\n"
  ++ "    (this one is already the spec — see `emit_correct_countEq`; copy into\n"
  ++ "    `Circe.Specs` to build on it). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun l =>\n"
  ++ "    countEqList l 2 l.length == BitVec.ofNat 32 ((l.take l.length).countP (· == 2))\n"

/-- Spec stub for the `vec_alloc` shape. -/
def emitVecSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t n)` (allocate, fill with indices, sum, free).\n"
  ++ s!"    VecFwd body reference: `vecFillSumU32` (cf. emitted `{name}_fwd`, `emit_correct_vec`). -/\n"
  ++ s!"def {name}_spec_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecFillSumU32 n.toNat\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty / singleton / small / page-ish. -/\n"
  ++ s!"def {name}_spec_edges : List Nat :=\n"
  ++ "  [0, 1, 2, 10, 256]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the index-sum equation holds on every edge\n"
  ++ "    (this one is already the spec — see `vec_correct`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun n =>\n"
  ++ "    (repr (vecFillSumU32 n)).pretty\n"
  ++ "      == (repr ((Except.ok (((List.range n).map (BitVec.ofNat 32)).sum) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `vec_copy_sum` shape (M1a: two live blocks). -/
def emitVec2SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t n)` (allocate two, fill `a` with indices, copy `a` into `b`, sum `b`, free both).\n"
  ++ s!"    VecFwd body reference: `vecFillSumU32` — the copy is value-invisible (cf. emitted `{name}_fwd`, `emit_correct_vec2`, `vec2Fwd_eq_vecFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecFillSumU32 n.toNat\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty / singleton / small / page-ish. -/\n"
  ++ s!"def {name}_spec_edges : List Nat :=\n"
  ++ "  [0, 1, 2, 10, 256]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the index-sum equation holds on every edge\n"
  ++ "    (this one is already the spec — see `vec_correct`; the copy adds\n"
  ++ "    no observable behavior). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun n =>\n"
  ++ "    (repr (vecFillSumU32 n)).pretty\n"
  ++ "      == (repr ((Except.ok (((List.range n).map (BitVec.ofNat 32)).sum) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `vec_alloc_u64` shape (M1b: `u64` mirror). -/
def emitVec64SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ s!"/-- C signature: `uint64_t {name}(uint64_t n)` (allocate, fill with indices, sum, free).\n"
  ++ s!"    VecFwd body reference: `vecFillSumU64` (cf. emitted `{name}_fwd`, `emit_correct_vec64`). -/\n"
  ++ s!"def {name}_spec_fwd (n : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  vecFillSumU64 n.toNat\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty / singleton / small / page-ish. -/\n"
  ++ s!"def {name}_spec_edges : List Nat :=\n"
  ++ "  [0, 1, 2, 10, 256]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the index-sum equation holds on every edge\n"
  ++ "    (this one is already the spec — see `vec64_correct`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun n =>\n"
  ++ "    (repr (vecFillSumU64 n)).pretty\n"
  ++ "      == (repr ((Except.ok (((List.range n).map (BitVec.ofNat 64)).sum) : Result (BitVec 64)))).pretty\n"

/-- Spec stub for the `vec_realloc` shape (M1c: grown block). -/
def emitVecReallocSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t n)` (allocate, fill `[0,n)`, `realloc` to `2*n`, fill `[n,2*n)`, sum, free).\n"
  ++ s!"    VecFwd body reference: `vecReallocFillSumU32` (cf. emitted `{name}_fwd`, `emit_correct_vecRealloc`). -/\n"
  ++ s!"def {name}_spec_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecReallocFillSumU32 n.toNat\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty / singleton / small / page-ish (sums run over `2*n`). -/\n"
  ++ s!"def {name}_spec_edges : List Nat :=\n"
  ++ "  [0, 1, 2, 10, 256]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the grown index-sum equation holds on every edge\n"
  ++ "    (this one is already the spec — see `vecRealloc_correct`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun n =>\n"
  ++ "    (repr (vecReallocFillSumU32 n)).pretty\n"
  ++ "      == (repr ((Except.ok (((List.range (n + n)).map (BitVec.ofNat 32)).sum) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `add_caller` shape (S1 DAG calls). -/
def emitAddCallerSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `{name}(x, y, z)` = two DAG calls into `add_fwd`.\n"
  ++ s!"    Base body reference: two sequenced `checkedAddI32` binds, leaf bodies\n"
  ++ s!"    inlined (cf. emitted `{name}_fwd`, `addCallerFwd_as_calls`). -/\n"
  ++ s!"def {name}_spec_fwd (x y z : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 x y\n"
  ++ "     checkedAddI32 t z\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, first-add overflow, second-add overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0, 0), (1, 2, 3), (0x7FFFFFFF, 1, 0), (0x7FFFFFFF, 0, 1), (1, 0x7FFFFFFF, 1)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the two-call bind structure holds on every edge\n"
  ++ "    (cf. `addCallerFwd_as_calls`). TODO (user): fill the ok/err equation. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2)).pretty\n"
  ++ s!"      == (repr ((checkedAddI32 t.1 t.2.1).bind fun u => checkedAddI32 u t.2.2)).pretty\n"

/-- Spec stub for the `add3` shape (N4a 3-`i32` overload leaf). -/
def emitAdd3SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(x, y, z)` = two threaded `nsw` adds.\n"
  ++ s!"    Base body reference: two sequenced `checkedAddI32` binds\n"
  ++ s!"    (cf. emitted `{name}_fwd`, `add3Fwd_ok/err`). -/\n"
  ++ s!"def {name}_spec_fwd (x y z : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 x y\n"
  ++ "     checkedAddI32 t z\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, first-add overflow, second-add overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0, 0), (1, 2, 3), (0x7FFFFFFF, 1, 0), (0x7FFFFFFF, 0, 1), (1, 0x7FFFFFFF, 1)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the two-add bind structure holds on every edge\n"
  ++ "    (cf. `add3Fwd_ok/err`). TODO (user): fill the ok/err equation. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2)).pretty\n"
  ++ s!"      == (repr ((checkedAddI32 t.1 t.2.1).bind fun u => checkedAddI32 u t.2.2)).pretty\n"

/-- Spec stub for the `use_add` shape (N4a overload entry). -/
def emitUseAddSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(x, y)` delegates to the `_Z3addii` overload.\n"
  ++ s!"    Base body reference: `checkedAddI32` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `useAddFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFF, 1), (1, 0x7FFFFFFF), (0x7FFFFFFF, 0x7FFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with `checkedAddI32` on every edge.\n"
  ++ "    TODO (user): strengthen to the delegation equation\n"
  ++ "    (`useAddFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2)).pretty\n"
  ++ s!"      == (repr (checkedAddI32 t.1 t.2)).pretty\n"

/-- Spec stub for the `use_ns_add` shape (N4a namespace entry). -/
def emitUseNsAddSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(x, y)` delegates to the `_ZN2ns3addEii` leaf.\n"
  ++ s!"    Base body reference: `checkedAddI32` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `useNsAddFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFF, 1), (1, 0x7FFFFFFF), (0x7FFFFFFF, 0x7FFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with `checkedAddI32` on every edge.\n"
  ++ "    TODO (user): strengthen to the delegation equation\n"
  ++ "    (`useNsAddFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2)).pretty\n"
  ++ s!"      == (repr (checkedAddI32 t.1 t.2)).pretty\n"

/-- Spec stub for the `use_tadd32` shape (N4c 32-bit instantiation entry). -/
def emitUseTadd32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(x, y)` delegates to the `_Z4taddIiET_S0_S0_` instantiation.\n"
  ++ s!"    Base body reference: `checkedAddI32` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `useTadd32Fwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFF, 1), (1, 0x7FFFFFFF), (0x7FFFFFFF, 0x7FFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with `checkedAddI32` on every edge.\n"
  ++ "    TODO (user): strengthen to the delegation equation\n"
  ++ "    (`useTadd32Fwd_is_call`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2)).pretty\n"
  ++ s!"      == (repr (checkedAddI32 t.1 t.2)).pretty\n"

/-- Spec stub for the default-argument delegation shape
    (Step 5.4). -/
def emitDelegateConstSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(a)` delegates with a materialized default constant.\n"
  ++ s!"    Base body reference: `checkedAddI32 a 1` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `delegateConstFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (a : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 a 1\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow of the default step. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32) :=\n"
  ++ "  [0, 1, 41, 0x7FFFFFFF]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with `checkedAddI32 _ 1`. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t)).pretty\n"
  ++ s!"      == (repr (checkedAddI32 t 1)).pretty\n"

/-- Spec stub for the `use_tadd64` shape (N4c 64-bit instantiation entry). -/
def emitUseTadd64SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(x, y)` delegates to the `_Z4taddIlET_S0_S0_` instantiation.\n"
  ++ s!"    Base body reference: `checkedAddI64` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `useTadd64Fwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (x y : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  checkedAddI64 x y\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 64 × BitVec 64) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFFFFFFFFFF, 1), (1, 0x7FFFFFFFFFFFFFFF), (0x7FFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with `checkedAddI64` on every edge.\n"
  ++ "    TODO (user): strengthen to the delegation equation\n"
  ++ "    (`useTadd64Fwd_is_call`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2)).pretty\n"
  ++ s!"      == (repr (checkedAddI64 t.1 t.2)).pretty\n"

/-- Spec stub for the `_S_ref` shape (N4d-i unchecked-index leaf). The
    mirror is the tag-erased `arrayRefFwd`; with no deeper `Base` op
    to compare against, edges carry ground truth (hits at every
    index, `OOB` off the end). -/
def emitArrayRefSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(t, n)` reads the word at `u64` index `n`.\n"
  ++ s!"    Base body reference: the index read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arrayRefFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hits at every index, `OOB` off the end. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=\n"
  ++ "  [([10, 20, 30, 40], 0, .ok 10), ([10, 20, 30, 40], 3, .ok 40),\n"
  ++ "   ([10, 20, 30, 40], 4, .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the `arr_pt0_x` shape (Step 3.7): field
    `x` of element `0` reads word `0` of the erased
    eight-word array. -/
def emitArrPt0XSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(p)` reads field `x` of element `0`.\n"
  ++ s!"    Base body reference: the erased word-0 read itself (cf. emitted `{name}_fwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match l[0]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hit, `OOB` on the empty array. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [([10, 11], .ok 10), ([], .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `cursor_sum` shape (Step 4.3): the
    checked prefix fold over the taken prefix. -/
def emitCursorSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorSum\n\n"
  ++ s!"/-- C++ signature: `int32_t {name}(const int32_t *p, size_t n)` (cursor loop sum).\n"
  ++ s!"    Body reference: `cursorSumFwd` (cf. emitted `{name}_fwd`, `evalFuncFuel_cursorSum`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=\n"
  ++ "  cursorSumFwd l n\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty prefix, full sum, add overflow, length past the end. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result Value) :=\n"
  ++ "  [(([1, 2, 3], 0), .ok (.i32 0)), (([1, 2, 3], 3), .ok (.i32 6)), (([0x7FFFFFFF, 1], 2), .error .Overflow), (([1, 2, 3], 4), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr (cursorSumFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `cursor_fill` shape (Step 4.4): the
    checked prefix fill over the taken prefix. -/
def emitCursorFillSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorFill\n\n"
  ++ s!"/-- C++ signature: `void {name}(int32_t *p, size_t n, int32_t v)` (cursor loop fill).\n"
  ++ s!"    Body reference: `cursorFillFwd` (cf. emitted `{name}_fwd`, `evalFuncFuel_cursorFill`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) (v : BitVec 32) : Result Value :=\n"
  ++ "  cursorFillFwd l n v\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty prefix, full fill, length past the end. -/\n"
  ++ s!"def {name}_spec_edges : List (((List (BitVec 32) × BitVec 64) × BitVec 32) × Result Value) :=\n"
  ++ "  [((([1, 2, 3], 0), 9), .ok (.arr32 [1, 2, 3])), ((([1, 2, 3], 3), 9), .ok (.arr32 [9, 9, 9])), ((([1, 2, 3], 4), 9), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ "    (repr (cursorFillFwd t.1.1.1 t.1.1.2 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `cursor_deref` shape (Step 4.1): the
    checked read at the sign-preserving offset. -/
def emitCursorDerefSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorDeref\n\n"
  ++ s!"/-- C++ signature: `int32_t {name}(const int32_t *p, int64_t k)` (interior dereference).\n"
  ++ s!"    Body reference: `cursorDerefFwd` (cf. emitted `{name}_fwd`, `evalFuncFuel_cursorDeref`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) (k : BitVec 64) : Result Value :=\n"
  ++ "  cursorDerefFwd l k\n"
  ++ "\n"
  ++ s!"/-- Edge cases: first/last hits, `OOB` at the end and at negative offsets. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result Value) :=\n"
  ++ "  [(([10, 20, 30], 0), .ok (.i32 10)), (([10, 20, 30], 2), .ok (.i32 30)), (([10, 20, 30], 3), .error .OOB), (([10, 20, 30], 0xFFFFFFFFFFFFFFFF), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the forward agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr (cursorDerefFwd t.1.1 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `bag_ref` shape (Step 3.2 struct-of-array
    leaf). The mirror is the tag-erased `bagRefFwd`; edges carry
    ground truth (hits at both ends, `OOB` off the end). -/
def emitBagRefSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(b, n)` reads word `n` of the struct array field.\n"
  ++ s!"    Base body reference: the index read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `bagRefFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hits at both ends, `OOB` off the end. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=\n"
  ++ "  [([10, 20, 30], 0, .ok 10), ([10, 20, 30], 2, .ok 30),\n"
  ++ "   ([10, 20, 30], 3, .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the `operator[]` shape (N4d-i single-delegation
    entry). Same mirror as `_S_ref` (the call edge is fused, cf.
    `arrayAtFwd_is_call`); edges carry ground truth likewise. -/
def emitArrayAtSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(a, n)` delegates to the `_S_ref` unchecked-index body.\n"
  ++ s!"    Base body reference: the index read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arrayAtFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match a[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hits at every index, `OOB` off the end. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=\n"
  ++ "  [([10, 20, 30, 40], 1, .ok 20), ([10, 20, 30, 40], 2, .ok 30),\n"
  ++ "   ([10, 20, 30, 40], 7, .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the `array_sum` shape (N4d-i 4-call entry). The
    mirror threads the three `nsw` adds (the tag-erased `arraySumFwd`);
    edges carry ground truth (zero, unit, overflow at each site). -/
def emitArraySumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(a)` reads all four words through `operator[]`.\n"
  ++ s!"    Base body reference: three threaded `checkedAddI32` (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arraySumFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (a b c d : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 a b\n"
  ++ "     let u ← checkedAddI32 t c\n"
  ++ "     checkedAddI32 u d\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, overflow at each add site. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Result (BitVec 32)) :=\n"
  ++ "  [(0, 0, 0, 0, .ok 0), (1, 2, 3, 4, .ok 10),\n"
  ++ "   (0x7FFFFFFF, 1, 0, 0, .error .Overflow), (1, 0x7FFFFFFF, 1, 0, .error .Overflow),\n"
  ++ "   (1, 1, 1, 0x7FFFFFFF, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1)).pretty == (repr t.2.2.2.2).pretty\n"

/-- Spec stub for the u32 `_S_ref` shape (N9 unchecked-index leaf).
    The mirror is the tag-erased `arrayRefU32Fwd`; edges carry ground
    truth (hits at every index, `OOB` off the end). -/
def emitArrayRefU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(t, n)` reads the word at `u64` index `n`.\n"
  ++ s!"    Base body reference: the index read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arrayRefU32Fwd`). -/\n"
  ++ s!"def {name}_spec_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hits at every index, `OOB` off the end. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=\n"
  ++ "  [([10, 20, 30, 40], 0, .ok 10), ([10, 20, 30, 40], 3, .ok 40),\n"
  ++ "   ([10, 20, 30, 40], 4, .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the mutating u32 `operator[]` shape (N9
    single-delegation entry). Same mirror as the u32 `_S_ref` (the
    call edge is fused, cf. `arrayAtU32Fwd_is_call`); edges carry
    ground truth likewise. -/
def emitArrayAtU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(a, n)` delegates to the u32 `_S_ref` unchecked-index body.\n"
  ++ s!"    Base body reference: the index read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arrayAtU32Fwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match a[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hits at every index, `OOB` off the end. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64 × Result (BitVec 32)) :=\n"
  ++ "  [([10, 20, 30, 40], 1, .ok 20), ([10, 20, 30, 40], 2, .ok 30),\n"
  ++ "   ([10, 20, 30, 40], 7, .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the `insertion_sort` shape (N9 sort loop). The mirror
    is the tag-erased `insertionSortFwd` (helpers inlined, cf.
    `emitInsertionSortText`); edges carry ground truth (sorted,
    reverse, duplicates). -/
def emitInsertionSortSpecText (name : String) (n : Nat) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(a)` sorts the {n}-word `u32` array in place.\n"
  ++ s!"    Base body reference: insertion sort itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `insertionSortFwd`). -/\n"
  ++ s!"def {name}_spec_insert (x : BitVec 32) : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => [x]\n"
  ++ s!"  | y :: ys => if x.ult y then x :: y :: ys else y :: {name}_spec_insert x ys\n"
  ++ s!"def {name}_spec_sort : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => []\n"
  ++ s!"  | x :: xs => {name}_spec_insert x ({name}_spec_sort xs)\n"
  ++ s!"def {name}_spec_fwd (a : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ s!"  .ok ({name}_spec_sort a)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: sorted, reverse, duplicates. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × List (BitVec 32)) :=\n"
  ++ "  [([1, 2, 3, 4], [1, 2, 3, 4]), ([4, 3, 2, 1], [1, 2, 3, 4]),\n"
  ++ "   ([3, 1, 2, 1], [1, 1, 2, 3])]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr (.ok t.2 : Result (List (BitVec 32)))).pretty\n"

/-- Spec stub for an `array_sort_sum`-shaped closed entry. The mirror
    sorts `initDoc` and adds the words (wrapping; the tag-erased entry
    forward); the edge carries ground truth (sorted init sums to `sum`).
    `initDoc`/`sum` come from the validated entry init (call site
    projects them from the `Func`). -/
def emitArraySortSumSpecText (name initDoc : String) (sum : Nat) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}()` sorts `{initDoc}`, sums the words.\n"
  ++ s!"    Base body reference: sort-then-wrapping-add (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `arraySortSumEntryFwd`). -/\n"
  ++ s!"def {name}_spec_insert (x : BitVec 32) : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => [x]\n"
  ++ s!"  | y :: ys => if x.ult y then x :: y :: ys else y :: {name}_spec_insert x ys\n"
  ++ s!"def {name}_spec_sort : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => []\n"
  ++ s!"  | x :: xs => {name}_spec_insert x ({name}_spec_sort xs)\n"
  ++ s!"def {name}_spec_fwd : Result (BitVec 32) :=\n"
  ++ s!"  .ok ((({name}_spec_sort {initDoc}).foldl (· + ·) 0))\n"
  ++ "\n"
  ++ s!"/-- Edge cases: the entry input sorts to `{initDoc}`, sums to `{sum}`. -/\n"
  ++ s!"def {name}_spec_edges : List (Result (BitVec 32)) :=\n"
  ++ s!"  [.ok {sum}]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr {name}_spec_fwd).pretty == (repr t).pretty\n"

/-- Spec stub for the `_M_is_engaged` shape (N4d-ii engaged-bit
    leaf). The mirror is the tag-erased `optHasFwd`; with no deeper
    `Base` op to compare against, edges carry ground truth (engaged
    words report `true`, disengaged reports `false`). -/
def emitOptHasSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` reads the `_M_engaged` bit.\n"
  ++ s!"    Base body reference: the engaged-bit read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optHasFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Bool :=\n"
  ++ "  o.isSome\n"
  ++ "\n"
  ++ s!"/-- Edge cases: engaged words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Bool) :=\n"
  ++ "  [(some 7, true), (some 0, true), (none, false)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `has_value` shape (N4d-ii single-delegation
    entry). Same mirror as `_M_is_engaged` (the call edge is fused,
    cf. `optHasValueFwd_is_call`); edges carry ground truth
    likewise. -/
def emitOptHasValueSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` delegates to the `_M_is_engaged` bit body.\n"
  ++ s!"    Base body reference: the engaged-bit read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optHasValueFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Bool :=\n"
  ++ "  o.isSome\n"
  ++ "\n"
  ++ s!"/-- Edge cases: engaged words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Bool) :=\n"
  ++ "  [(some 7, true), (some 0, true), (none, false)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the payload `_M_get` shape (N4d-ii word leaf). The
    mirror is the tag-erased `optGetFwd`; edges carry ground truth
    (payload words, disengaged `AssertFail`). -/
def emitOptGetSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` reads the `_M_value` word.\n"
  ++ s!"    Base body reference: the payload-word read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optGetFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .error .AssertFail)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the impl `_M_get` shape (N4d-ii delegation entry).
    Same mirror as payload `_M_get` (the dead assert scope is
    dropped); edges carry ground truth likewise. -/
def emitOptImplGetSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` delegates to the payload `_M_get` word body.\n"
  ++ s!"    Base body reference: the payload-word read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optGetFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .error .AssertFail)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `operator*` shape (N4d-ii fused leaf). Same
    mirror as payload `_M_get` (two call edges fused, cf.
    `optDerefOpFwd_is_call`); edges carry ground truth likewise. -/
def emitOptDerefOpSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` is the fused `operator*` word read.\n"
  ++ s!"    Base body reference: the payload-word read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optDerefOpFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .error .AssertFail)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `opt_deref` shape (N4d-ii guarded entry). The
    mirror is the tag-erased `optDerefFwd`; edges carry ground truth
    (payload words, the `-1` sentinel on disengaged). -/
def emitOptDerefSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` dereferences when engaged, `-1` sentinel otherwise.\n"
  ++ s!"    Base body reference: the guarded deref itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optDerefFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .ok (-1)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged sentinel. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .ok (-1))]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `value()` checked-leaf shape (O2). The mirror
    is the tag-erased `optValueOpFwd` (internal engaged check kept
    explicit); edges carry ground truth (payload words, disengaged
    `AssertFail`). -/
def emitOptValueOpSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` is the checked `.value()` word read.\n"
  ++ s!"    Base body reference: the internal engaged check itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optValueOpFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .error .AssertFail)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the throw-helper shape (O2). The mirror is the
    tag-erased `optThrowFwd`: unconditional abort. -/
def emitOptThrowSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}()` aborts (the `-fno-exceptions` terminate lowering).\n"
  ++ s!"    Base body reference: the unconditional abort itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optThrowFwd`). -/\n"
  ++ s!"def {name}_spec_fwd : Result (BitVec 32) :=\n"
  ++ "  .error .AssertFail\n"
  ++ "\n"
  ++ s!"/-- Edge cases: the only edge is the abort itself. -/\n"
  ++ s!"def {name}_spec_edges : List (Result (BitVec 32)) :=\n"
  ++ "  [.error .AssertFail]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd)).pretty == (repr t).pretty\n"

/-- Spec stub for the `opt_val_guarded` shape (O2 guarded entry). The
    mirror is the tag-erased `optValueFwd`; edges carry ground truth
    (payload words, the `-1` sentinel on disengaged). -/
def emitOptValueSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(o)` calls checked `.value()` when engaged, `-1` sentinel otherwise.\n"
  ++ s!"    Base body reference: the guarded value call itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `optValueFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .ok (-1)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: payload words, zero payload, disengaged sentinel. -/\n"
  ++ s!"def {name}_spec_edges : List (Option (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(some 7, .ok 7), (some 0, .ok 0), (none, .ok (-1))]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `_M_extent` shape (N4d-iii extent leaf). The
    mirror is the tag-erased `spanExtentFwd`; edges carry ground
    truth (empty, singleton, longer views). -/
def emitSpanExtentSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(e)` reads the `_M_extent_value` word.\n"
  ++ s!"    Base body reference: the reified length itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `spanExtentFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, singleton, longer views. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  [([], 0), ([7], 1), ([1, 2, 3], 3)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `size` shape (N4d-iii single-delegation
    entry). Same mirror as `_M_extent` (the call edge is fused,
    cf. `spanSizeFwd_is_call`); edges carry ground truth
    likewise. -/
def emitSpanSizeSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` delegates to the `_M_extent` length body.\n"
  ++ s!"    Base body reference: the reified length itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `spanSizeFwd_is_call`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, singleton, longer views. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  [([], 0), ([7], 1), ([1, 2, 3], 3)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `operator[]` shape (N4d-iii fused leaf). The
    mirror is the tag-erased `spanIndexFwd`; edges carry ground
    truth (hits, `OOB` past the end). -/
def emitSpanIndexSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s, n)` reads the word at index `n`.\n"
  ++ s!"    Base body reference: the bounded read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `spanIndexFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: first/last hits, `OOB` past the end. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × BitVec 64) × Result (BitVec 32)) :=\n"
  ++ "  [(([1, 2, 3], 0), .ok 1), (([1, 2, 3], 2), .ok 3), (([1, 2, 3], 3), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `span_sum` shape (N4d-iii index-loop entry).
    The mirror is the tag-erased `spanSumFwd`; edges carry ground
    truth (empty sum, small sums, `nsw` overflow). -/
def emitSpanSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` sums the viewed words.\n"
  ++ s!"    Base body reference: the checked-add fold itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `spanSumFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 32) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc x\n"
  ++ "      go xs a\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty sum, small sums, `nsw` overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [([], .ok 0), ([1, 2, 3], .ok 6), ([0x7FFFFFFF, 1], .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `begin` shape (N7a iterator leaf). The
    mirror is the tag-erased `viewBeginFwd` (the erased `0`
    offset); the single edge is ground truth. -/
def emitViewBeginSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` loads the `_M_str` base pointer.\n"
  ++ s!"    Base body reference: the erased `0` offset (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `viewBeginFwd`). -/\n"
  ++ s!"def {name}_spec_fwd : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 0\n"
  ++ "\n"
  ++ s!"/-- Edge cases: the offset is definitionally `0`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 64) :=\n"
  ++ "  [0]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr {name}_spec_fwd).pretty == (repr t).pretty\n"

/-- Spec stub for the `end` shape (N7a iterator leaf). The mirror
    is the tag-erased `viewEndFwd`; edges carry ground truth
    (empty, singleton, longer views). -/
def emitViewEndSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` advances `_M_str` by `_M_len`.\n"
  ++ s!"    Base body reference: the reified length itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `viewEndFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 8)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, singleton, longer views. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 8) × BitVec 64) :=\n"
  ++ "  [([], 0), ([7], 1), ([1, 2, 3], 3)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `view_sum` shape (N7a range-for entry).
    The mirror is the tag-erased `viewSumFwd`; edges carry ground
    truth (empty sum, small sums, sign-extended high-bit bytes). -/
def emitViewSumSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` sums the viewed bytes (sign-extended).\n"
  ++ s!"    Base body reference: the checked-add fold itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `viewSumFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 8)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 8) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc (x.signExtend 32)\n"
  ++ "      go xs a\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty sum, small sums, sign-extended bytes (`nsw` overflow needs more bytes than an edge can list; it is proof-covered by `evalFuncFuel_viewSum`). -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 8) × Result (BitVec 32)) :=\n"
  ++ "  [([], .ok 0), ([1, 2, 3], .ok 6), ([0xFF], .ok (-1)), ([0x7F, 0x7F], .ok 254)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `string_view::size` shape (pillar-5
    string-kit leaf). The mirror is the tag-erased `viewSizeFwd`;
    edges carry ground truth (empty, singleton, longer views). -/
def emitViewSizeSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s)` reads the view length.\n"
  ++ s!"    Base body reference: the reified length itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `viewSizeFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 8)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty, singleton, longer views. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 8) × BitVec 64) :=\n"
  ++ "  [([], 0), ([7], 1), ([1, 2, 3], 3)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the checked `string_view::at` shape
    (pillar-5 string-kit leaf). The mirror is the tag-erased
    `viewAtFwd`; edges carry ground truth (hits, `OOB` past
    the end). -/
def emitViewAtSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(s, n)` reads the byte at index `n`.\n"
  ++ s!"    Base body reference: the bounded read itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `viewAtFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (l : List (BitVec 8)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok (x.signExtend 32)\n"
  ++ "  | none => .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hit, sign-extended high bit, `OOB` past the end, empty view. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 8) × BitVec 64) × Result (BitVec 32)) :=\n"
  ++ "  [(([97, 98], 0), .ok 97),\n"
  ++ "   (([0xFF], 0), .ok (-1)),\n"
  ++ "   (([97, 98], 2), .error .OOB),\n"
  ++ "   (([], 0), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1.1 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `ini_lookup` entry (pillar-5 slice 1).
    The mirror is the tag-erased `iniLookupFwd`; edges carry
    ground truth (hit, section/key miss, empty input, comments
    and blanks skipped, pre-section pairs skipped, malformed
    lines and bad lengths abort loud, truncated openers abort).
    Byte codes: 10 newline, 32 space, 35 `#`, 48–57 digits,
    59 `;`, 61 `=`, 91 `[`, 93 `]`, 97 `a`, 98 `b`, 107 `k`,
    120 `x`. First match wins. -/
def emitIniLookupSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `{name}(text, section, key, dflt)` queries the INI text.\n"
  ++ s!"    Base body reference: the char state machine itself (cf. emitted `{name}_fwd`,\n"
  ++ s!"    `iniLookupFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (lt ls lk : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if ls.length != 1 then .error .AssertFail\n"
  ++ "  else if lk.length != 1 then .error .AssertFail\n"
  ++ "  else match ls[0]?, lk[0]? with\n"
  ++ "  | some sec, some want => loop lt sec.toNat want.toNat dflt 0 0 0 0 0 (lt.length + 1)\n"
  ++ "  | _, _ => .error .AssertFail\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 8) → Nat → Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32)\n"
  ++ "  | lt, sec, want, dflt, i, st, cur, hv, kch, 0 => epi st dflt i cur hv kch sec want lt\n"
  ++ "  | lt, sec, want, dflt, i, st, cur, hv, kch, fuel + 1 =>\n"
  ++ "    match lt[i]? with\n"
  ++ "    | none => epi st dflt i cur hv kch sec want lt\n"
  ++ "    | some b =>\n"
  ++ "      if st == 0 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 35 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "        else if b.toNat == 59 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "        else if b.toNat == 91 then loop lt sec want dflt (i + 1) 2 cur hv kch fuel\n"
  ++ "        else loop lt sec want dflt (i + 1) 6 cur hv b.toNat fuel\n"
  ++ "      else if st == 1 then\n"
  ++ "        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "      else if st == 2 then\n"
  ++ "        if b.toNat == 10 then .error .AssertFail\n"
  ++ "        else loop lt sec want dflt (i + 1) 3 b.toNat hv kch fuel\n"
  ++ "      else if st == 3 then\n"
  ++ "        if b.toNat == 93 then loop lt sec want dflt (i + 1) 5 cur 1 kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 6 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 61 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 7 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 48 then digit hv cur sec kch want 0 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 49 then digit hv cur sec kch want 1 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 50 then digit hv cur sec kch want 2 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 51 then digit hv cur sec kch want 3 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 52 then digit hv cur sec kch want 4 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 53 then digit hv cur sec kch want 5 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 54 then digit hv cur sec kch want 6 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 55 then digit hv cur sec kch want 7 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 56 then digit hv cur sec kch want 8 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 57 then digit hv cur sec kch want 9 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 5 then\n"
  ++ "        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 32 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else .error .AssertFail\n"
  ++ "  epi : Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → List (BitVec 8) → Result (BitVec 32)\n"
  ++ "  | st, dflt, _, _, _, _, _, _, _ =>\n"
  ++ "    if st == 2 then .error .AssertFail\n"
  ++ "    else if st == 3 then .error .AssertFail\n"
  ++ "    else if st == 6 then .error .AssertFail\n"
  ++ "    else if st == 7 then .error .AssertFail\n"
  ++ "    else .ok dflt\n"
  ++ "  digit : Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32) → Result (BitVec 32)\n"
  ++ "  | hv, cur, sec, kch, want, d, k5 =>\n"
  ++ "    if hv == 1 then\n"
  ++ "      if cur == sec then\n"
  ++ "        if kch == want then .ok (BitVec.ofNat 32 d)\n"
  ++ "        else k5\n"
  ++ "      else k5\n"
  ++ "    else k5\n"
  ++ "\n"
  ++ s!"/-- Edge cases: hit, section miss, key miss, empty input, comments/blanks skipped, pre-section pair skipped, malformed lines and bad key lengths abort loud, truncated opener aborts. -/\n"
  ++ s!"def {name}_spec_edges : List ((((List (BitVec 8) × List (BitVec 8)) × List (BitVec 8)) × BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [(((([91, 97, 93, 10, 107, 61, 53, 10], [97]), [107]), -1), .ok 5),\n"
  ++ "   (((([91, 97, 93, 10, 107, 61, 53, 10], [98]), [107]), -1), .ok (-1)),\n"
  ++ "   (((([91, 97, 93, 10, 107, 61, 53, 10], [97]), [120]), -1), .ok (-1)),\n"
  ++ "   (((([], [97]), [107]), -1), .ok (-1)),\n"
  ++ "   (((([35, 99, 10, 10, 91, 97, 93, 10, 107, 61, 53, 10], [97]), [107]), -1), .ok 5),\n"
  ++ "   (((([107, 61, 53, 10], [97]), [107]), -1), .ok (-1)),\n"
  ++ "   (((([107, 53, 10], [97]), [107]), -1), .error .AssertFail),\n"
  ++ "   (((([91, 97, 93, 10, 107, 61, 53, 10], []), [107]), -1), .error .AssertFail),\n"
  ++ "   (((([91, 97], [97]), [107]), -1), .error .AssertFail)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `ini_lookup_or` wrapper shape. -/
def emitIniLookupOrSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.IniLookup.Fwd\nimport Circe.Emit.IniLookup.Callers\n\n"
  ++ s!"/-- C++ signature: `{name}(text, section, k1, k2, dflt)` tries `k1` with the miss sentinel; on a hit answers it, else retries with `k2`. -/\n"
  ++ s!"def {name}_spec_fwd (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match iniLookupFwd lt ls k1 (BitVec.ofNat 32 2147483648) with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok v => if v == BitVec.ofNat 32 2147483648 then iniLookupFwd lt ls k2 dflt else .ok v\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty text, single-key hit, miss-then-hit, double miss. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32) :=\n"
  ++ "  [([], [], [], [], 0), ([10], [97], [107], [120], 5), ([91, 93, 10], [97], [107], [107], 7)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the inlined wrapper agrees with the reference forward on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty\n"
  ++ s!"      == (repr (IniCallers.iniLookupOrFwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty\n"

/-- Spec stub for the `ini_get2` wrapper shape (inlined `or`). -/
def emitIniGet2SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.IniLookup.Fwd\nimport Circe.Emit.IniLookup.Callers\n\n"
  ++ s!"/-- C++ signature: `{name}(text, section, k1, k2, dflt)` tries `k1`, then `k2`; a double miss answers `dflt`. -/\n"
  ++ s!"def {name}_spec_fwd (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match iniLookupFwd lt ls k1 (BitVec.ofNat 32 2147483648) with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok v => if v == BitVec.ofNat 32 2147483648 then\n"
  ++ "      match iniLookupFwd lt ls k2 (BitVec.ofNat 32 2147483648) with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok w => if w == BitVec.ofNat 32 2147483648 then .ok dflt else .ok w\n"
  ++ "    else .ok v\n"
  ++ "\n"
  ++ s!"/-- Edge cases: empty text, single-key hit, miss-then-hit, double miss. -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32) :=\n"
  ++ "  [([], [], [], [], 0), ([10], [97], [107], [120], 5), ([91, 93, 10], [97], [107], [107], 7)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the inlined wrapper agrees with the reference forward on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty\n"
  ++ s!"      == (repr (IniCallers.iniGet2Fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).pretty\n"


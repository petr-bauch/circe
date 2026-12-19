/-
Circe.Emit.SpecStubs.ScalarCrypto — S4 spec stubs, scalar, bitwise and crypto stubs.

Split from `Circe.Emit.SpecStubs` (line budget); `Circe.Emit.SpecStubs`
re-exports this part.
-/
import Circe.Emit.SpecStubs.Header

/-- Spec stub for the `add` shape. -/
def emitAddSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t a, int32_t b)`.\n"
  ++ s!"    Base body reference: `checkedAddI32` (cf. emitted `{name}_fwd`, `emit_correct_add`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 a b\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, `INT32_MAX`/`INT32_MIN` boundaries, wrap. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFF, 0), (0x7FFFFFFF, 1),\n"
  ++ "   (0x80000000, 0), (0x80000000, 0xFFFFFFFF), (0xFFFFFFFF, 0xFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the equation, e.g. ok implies `r = a + b`\n"
  ++ "    with the `nsw` certificate (see `incr_correct`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedAddI32 p.1 p.2)).pretty\n"

/-- Spec stub for the `incr` shape. -/
def emitIncrSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `void {name}(int32_t *p)` (`*p = *p + 1`, functionalized).\n"
  ++ s!"    Base body reference: `checkedIncrI32` (cf. emitted `{name}_fwd`, `emit_correct_incr`). -/\n"
  ++ s!"def {name}_spec_fwd (p : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedIncrI32 p\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, `INT32_MAX` (overflow), `INT32_MIN`, `-1`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32) :=\n"
  ++ "  [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to `incr_correct` (successor + certificate). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p => (repr ({name}_spec_fwd p)).pretty == (repr (checkedIncrI32 p)).pretty\n"

/-- Spec stub for the `reborrow` shape (F1). The mirror is the
    sequential checked-add pair; edges carry ground truth (small
    increments, `nsw` overflow on either add, `INT32_MIN`, `-1`). -/
def emitReborrowSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `void {name}(int &x)` (`*x += 1`, then `*x += 2`).\n"
  ++ s!"    Base body reference: sequential checked adds (cf. emitted `{name}_fwd`, `reborrowFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match checkedAddI32 x 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok t => checkedAddI32 t 2\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, small increments, `nsw` overflow on either add, `INT32_MIN`, `-1`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × Result (BitVec 32)) :=\n"
  ++ "  [(0, .ok 3), (10, .ok 13), (0xFFFFFFFF, .ok 2), (0x80000000, .ok 0x80000003), (0x7FFFFFFE, .error .Overflow), (0x7FFFFFFF, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `reborrow34` shape (L1b). The mirror is the
    independent checked-add pair with the `3`/`4` consts; edges carry
    ground truth (small increments, `nsw` overflow on either add). -/
def emitReborrow34SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `void {name}(int &x)` (`*x += 3`, then `*x += 4`).\n"
  ++ s!"    Base body reference: sequential checked adds (cf. emitted `{name}_fwd`, `reborrow34Fwd`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match checkedAddI32 x 3 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok t => checkedAddI32 t 4\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, small increments, `nsw` overflow on either add. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × Result (BitVec 32)) :=\n"
  ++ "  [(0, .ok 7), (10, .ok 17), (0xFFFFFFFF, .ok 6), (0x7FFFFFFE, .error .Overflow), (0x7FFFFFFF, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1)).pretty == (repr t.2).pretty\n"

/-- Spec stub for the `wr_pair` shape (G2). The mirror is the
    independent checked-add pair; edges carry ground truth (small
    increments, `nsw` overflow on either add, `INT32_MIN`, `-1`). -/
def emitWrPairSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `void {name}(int32_t *__restrict p, int32_t *__restrict q)` (`*p += 1`, `*q += 2`).\n"
  ++ s!"    Base body reference: independent checked adds (cf. emitted `{name}_fwd`, `wrPairFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1, checkedAddI32 q 2 with\n"
  ++ "  | .ok a, .ok b => .ok (a, b)\n"
  ++ "  | .error e, _ => .error e\n"
  ++ "  | _, .error e => .error e\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, small increments, `nsw` overflow on either add, `INT32_MIN`, `-1`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(0, 0, .ok (1, 2)), (10, 20, .ok (11, 22)), (0xFFFFFFFF, 0, .ok (0, 2)), (0, 0xFFFFFFFF, .ok (1, 1)), (0x7FFFFFFF, 0, .error .Overflow), (0, 0x7FFFFFFF, .error .Overflow), (0x80000000, 0x80000000, .ok (0x80000001, 0x80000002))]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1)).pretty == (repr t.2.2).pretty\n"

/-- Spec stub for the `cond_pair` shape (G2b). The mirror follows
    body order (branch first); edges cover both `c` legs, masking
    (`MAX` under `c = false` succeeds), and `nsw` overflow on
    either add. -/
def emitCondPairSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `void {name}(int32_t *__restrict p, int32_t *__restrict q, bool c)` (`*p += 1` under `c`, `*q += 2`).\n"
  ++ s!"    Base body reference: branch-masked checked add plus unconditional add (cf. emitted `{name}_fwd`, `condPairFwd`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) (c : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      match checkedAddI32 q 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (a, b)\n"
  ++ "  | false =>\n"
  ++ "    match checkedAddI32 q 2 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b => .ok (p, b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: both legs, masking, `nsw` overflow on either add, `INT32_MIN`, `-1`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(0, 0, true, .ok (1, 2)), (10, 20, false, .ok (10, 22)), (0xFFFFFFFF, 0, true, .ok (0, 2)), (0, 0xFFFFFFFF, true, .ok (1, 1)), (0x7FFFFFFF, 0, true, .error .Overflow), (0x7FFFFFFF, 0, false, .ok (0x7FFFFFFF, 2)), (0, 0x7FFFFFFF, true, .error .Overflow), (0, 0x7FFFFFFF, false, .error .Overflow), (0x80000000, 0x80000000, true, .ok (0x80000001, 0x80000002))]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1)).pretty == (repr t.2.2.2).pretty\n"

/-- Spec stub for the unknown-verdict branch-writer shape (G3/S3):
    the open-contract mirror takes the caller-supplied `aliased`
    flag (no pure `(p,q,c)` translation is sound). Edges cover both
    verdicts under both branches plus the overflow legs. -/
def emitAliasCondSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `void {name}(int &p, int &q, bool c)` (`if (c) *p += 1; *q += 2` over caller-aliased cells).\n"
  ++ s!"    Base body reference: branch-ordered checked adds with the `q` re-read (cf. emitted `{name}_spec`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) (c aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      let q' := if aliased then a else q\n"
  ++ "      match checkedAddI32 q' 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (a, b))\n"
  ++ "  | false =>\n"
  ++ "    let q' := if aliased then p else q\n"
  ++ "    match checkedAddI32 q' 2 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b => .ok (if aliased then (b, b) else (p, b))\n"
  ++ "\n"
  ++ s!"/-- Edge cases: both verdicts under both branches, masking, `nsw` overflow on either add. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Bool × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(10, 20, true, false, .ok (11, 22)), (10, 20, false, false, .ok (10, 22)), (10, 10, true, true, .ok (13, 13)), (10, 10, false, true, .ok (12, 12)), (0, 0, true, true, .ok (3, 3)), (0x7FFFFFFF, 0, true, false, .error .Overflow), (0x7FFFFFFF, 0, false, false, .ok (0x7FFFFFFF, 2)), (0, 0x7FFFFFFF, true, false, .error .Overflow), (0x7FFFFFFF, 0x7FFFFFFF, true, true, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1)).pretty == (repr t.2.2.2.2).pretty\n"

/-- Spec stub for the two-conditional-writer shape. The mirror threads
    both branch flags; edges cover all four (c, d) legs disjoint and
    aliased, masking, and `nsw` overflow on either add. -/
def emitAliasCond2SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `void {name}(int &p, int &q, bool c, bool d)` (`if (c) *p += 1; if (d) *q += 2` over caller-aliased cells).\n"
  ++ s!"    Base body reference: branch-ordered checked adds with per-arm re-reads (cf. emitted `{name}_spec`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) (c d aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      let qb := if aliased then a else q\n"
  ++ "      match d with\n"
  ++ "      | true =>\n"
  ++ "        match checkedAddI32 qb 2 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok b => .ok (if aliased then (b, b) else (a, b))\n"
  ++ "      | false => .ok (if aliased then (a, a) else (a, q))\n"
  ++ "  | false =>\n"
  ++ "    let qa := if aliased then p else q\n"
  ++ "    match d with\n"
  ++ "    | true =>\n"
  ++ "      match checkedAddI32 qa 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (p, b))\n"
  ++ "    | false => .ok (if aliased then (p, p) else (p, q))\n"
  ++ "\n"
  ++ s!"/-- Edge cases: all four (c, d) legs disjoint and aliased, masking, `nsw` overflow on either add. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Bool × Bool × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(10, 20, true, true, false, .ok (11, 22)), (10, 20, true, false, false, .ok (11, 20)), (10, 20, false, true, false, .ok (10, 22)), (10, 20, false, false, false, .ok (10, 20)), (10, 10, true, true, true, .ok (13, 13)), (10, 10, false, true, true, .ok (12, 12)), (10, 10, true, false, true, .ok (11, 11)), (0, 0, false, false, true, .ok (0, 0)), (0x7FFFFFFF, 0, true, true, false, .error .Overflow), (0, 0x7FFFFFFF, false, true, false, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1)).pretty == (repr t.2.2.2.2.2).pretty\n"

/-- Spec stub for the unconditional-writer shape (U1): the mirror
    threads both adds with the re-read; edges cover disjoint and
    aliased runs plus `nsw` overflow on either add. -/
def emitAliasBothSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `void {name}(int &p, int &q)` (`*p += 1; *q += 2` over caller-aliased cells).\n"
  ++ s!"    Base body reference: ordered checked adds with the `q` re-read (cf. emitted `{name}_spec`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok a =>\n"
  ++ "      let qb := if aliased then a else q\n"
  ++ "      match checkedAddI32 qb 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (a, b))\n"
  ++ "\n"
  ++ s!"/-- Edge cases: disjoint and aliased runs plus `nsw` overflow on either add. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(10, 20, false, .ok (11, 22)), (10, 10, true, .ok (13, 13)), (0, 0, true, .ok (3, 3)), (0, 20, false, .ok (1, 22)), (0x7FFFFFFD, 5, false, .ok (0x7FFFFFFE, 7)), (0x7FFFFFFF, 0, false, .error .Overflow), (0, 0x7FFFFFFF, false, .error .Overflow), (0x7FFFFFFF, 0x7FFFFFFF, true, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1)).pretty == (repr t.2.2.2).pretty\n"

/-- Spec stub for the `alias_observe` shape (Step 4.5):
    write-then-observe over caller-aliased cells. -/
def emitAliasObserveSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C++ signature: `int32_t {name}(int &p, int &q)` (`*p += 1; return *q;` over caller-aliased cells).\n"
  ++ s!"    Base body reference: the checked add with the `q` re-read (cf. emitted `{name}_spec`). -/\n"
  ++ s!"def {name}_spec_fwd (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok a => .ok (a, if aliased then a else q)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: disjoint and aliased observations plus `nsw` overflow. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32 × Bool × Result (BitVec 32 × BitVec 32)) :=\n"
  ++ "  [(10, 20, false, .ok (11, 20)), (10, 10, true, .ok (11, 11)), (0, 0, true, .ok (1, 1)), (0, 20, false, .ok (1, 20)), (0x7FFFFFFF, 0, false, .error .Overflow), (0x7FFFFFFF, 0x7FFFFFFF, true, .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun t =>\n"
  ++ s!"    (repr ({name}_spec_fwd t.1 t.2.1 t.2.2.1)).pretty == (repr t.2.2.2).pretty\n"

/-- Spec stub for the 64-bit `add64` shape (S3b). -/
def emitAdd64SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int64_t {name}(int64_t a, int64_t b)`.\n"
  ++ s!"    Base body reference: `checkedAddI64` (cf. emitted `{name}_fwd`, `emit_correct_add64`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  checkedAddI64 a b\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, `INT64_MAX`/`INT64_MIN` boundaries, wrap. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 64 × BitVec 64) :=\n"
  ++ "  [(0, 0), (1, 2), (0x7FFFFFFFFFFFFFFF, 0), (0x7FFFFFFFFFFFFFFF, 1),\n"
  ++ "   (0x8000000000000000, 0), (0x8000000000000000, 0xFFFFFFFFFFFFFFFF),\n"
  ++ "   (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the ok/err equation (see `emit_correct_add64_ok`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedAddI64 p.1 p.2)).pretty\n"

/-- Spec stub for the 64-bit `addu64` shape (S3b, wrapping). -/
def emitAddu64SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint64_t {name}(uint64_t a, uint64_t b)` (wrapping, never fails).\n"
  ++ s!"    Base body reference: `a + b` (cf. emitted `{name}_fwd`, `emit_correct_addu64`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  .ok (a + b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, `UINT64_MAX` wrap edges. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 64 × BitVec 64) :=\n"
  ++ "  [(0, 0), (1, 2), (0xFFFFFFFFFFFFFFFF, 0), (0xFFFFFFFFFFFFFFFF, 1),\n"
  ++ "   (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: wrapping equation holds on every edge (this one is\n"
  ++ "    already the spec — unsigned addition never fails). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr ((Except.ok (p.1 + p.2) : Result (BitVec 64)))).pretty\n"

/-- Spec stub for the `neg` shape (N6a: signed-32 negation). -/
def emitNegSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t x)` (negation, `INT_MIN` overflows).\n"
  ++ s!"    Base body reference: `checkedNegI32` (cf. emitted `{name}_fwd`, `emit_correct_neg`). -/\n"
  ++ s!"def {name}_spec_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedNegI32 x\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero, unit, `INT32_MAX`, `INT32_MIN` (overflow). -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32) :=\n"
  ++ "  [0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `neg_correct_ok` /\n"
  ++ "    `neg_correct_err` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p => (repr ({name}_spec_fwd p)).pretty == (repr (checkedNegI32 p)).pretty\n"

/-- Spec stub for the `sdiv` shape (N6a: signed-32 division). -/
def emitSdivSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t a, int32_t b)` (truncating division).\n"
  ++ s!"    Base body reference: `checkedDivI32` (cf. emitted `{name}_fwd`, `emit_correct_sdiv`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedDivI32 a b\n"
  ++ "\n"
  ++ s!"/-- Edge cases: exact, truncating, divide-by-zero, `INT_MIN / -1` (overflow). -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(6, 3), (7, 3), (1, 0), (0x80000000, 0xFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `sdiv_correct_ok` /\n"
  ++ "    `sdiv_correct_zero` / `sdiv_correct_overflow` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedDivI32 p.1 p.2)).pretty\n"

/-- Spec stub for the `srem` shape (signed-32 remainder). -/
def emitSremSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t a, int32_t b)` (truncating remainder).\n"
  ++ s!"    Base body reference: `checkedRemI32` (cf. emitted `{name}_fwd`, `emit_correct_srem`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedRemI32 a b\n"
  ++ "\n"
  ++ s!"/-- Edge cases: exact, truncating both signs, divide-by-zero, `INT_MIN % -1` (overflow). -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(7, 3), (0xFFFFFFF9, 3), (1, 0), (0x80000000, 0xFFFFFFFF)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `srem_correct_ok` /\n"
  ++ "    `srem_correct_zero` / `srem_correct_overflow` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedRemI32 p.1 p.2)).pretty\n"

/-- Spec stub for the `gcd` shape (tail-recursive signed gcd). -/
def emitGcdSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Gcd\n\n"
  ++ s!"/-- C signature: `int32_t {name}(int32_t a, int32_t b)` (gcd by remainder).\n"
  ++ s!"    Body reference: `gcdFwd` (cf. emitted `{name}_fwd`, `emit_correct_gcd`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  gcdFwd a b\n"
  ++ "\n"
  ++ s!"/-- Edge cases: coprime, zero left, zero right, both negative-path, `INT_MIN % -1` overflow. -/\n"
  ++ s!"def {name}_spec_edges : List ((BitVec 32 × BitVec 32) × Result (BitVec 32)) :=\n"
  ++ "  [((12, 18), .ok 6), ((0, 5), .ok 5), ((7, 0), .ok 7),\n"
  ++ "   ((0xFFFFFFF4, 18), .ok 6), ((0x80000000, 0xFFFFFFFF), .error .Overflow)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the forward on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨a, b⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd a b)).pretty == (repr want).pretty\n"

/-- Spec stub for the `add_i8` shape (signed-8 addition by promotion). -/
def emitAddI8SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `int8_t {name}(int8_t a, int8_t b)` (inputs contracted to the `s8` range).\n"
  ++ s!"    Base body reference: `(checkedAddI32 a b).map wrapI8` (cf. emitted `{name}_fwd`, `emit_correct_addI8`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  (checkedAddI32 a b).map wrapI8\n"
  ++ "\n"
  ++ s!"/-- Edge cases: `127 + 1` wraps to `-128`, `100 + 100` wraps to `-56`, `-128 + -128` wraps to `0`. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(127, 1), (100, 100), (0xFFFFFF80, 0xFFFFFF80), (0xFFFFFFFF, 1)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `addI8_correct_ok` /\n"
  ++ "    `addI8_correct_overflow` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty ==\n"
  ++ "      (repr ((checkedAddI32 p.1 p.2).map wrapI8)).pretty\n"

/-- Spec stub for the `xor_u32` shape (K1: total `u32` xor). -/
def emitXorU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t a, uint32_t b)` (bitwise xor, total).\n"
  ++ s!"    Base body reference: `a ^^^ b` (cf. emitted `{name}_fwd`, `emit_correct_xorU32`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a ^^^ b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zeros, all-ones, nibble-split, unit. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (0xFFFFFFFF, 0xFFFFFFFF), (0xF0F0F0F0, 0x0F0F0F0F), (1, 0)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equation `xorU32_correct`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr ((Except.ok (p.1 ^^^ p.2) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `and_u32` shape (K1: total `u32` and). -/
def emitAndU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t a, uint32_t b)` (bitwise and, total).\n"
  ++ s!"    Base body reference: `a &&& b` (cf. emitted `{name}_fwd`, `emit_correct_andU32`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a &&& b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zeros, all-ones, nibble-split, unit. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (0xFFFFFFFF, 0xFFFFFFFF), (0xF0F0F0F0, 0x0F0F0F0F), (0, 1)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equation `andU32_correct`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr ((Except.ok (p.1 &&& p.2) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `or_u32` shape (K1: total `u32` or). -/
def emitOrU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t a, uint32_t b)` (bitwise or, total).\n"
  ++ s!"    Base body reference: `a ||| b` (cf. emitted `{name}_fwd`, `emit_correct_orU32`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a ||| b)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zeros, all-ones, nibble-split, unit. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0, 0), (0xFFFFFFFF, 0), (0xF0F0F0F0, 0x0F0F0F0F), (0, 1)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equation `orU32_correct`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr ((Except.ok (p.1 ||| p.2) : Result (BitVec 32)))).pretty\n"

/-- Spec stub for the `shl_u32` shape (K1: left shift, `OOB` ≥ 32). -/
def emitShlU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t a, uint32_t b)` (left shift, amounts ≥ 32 are `OOB`).\n"
  ++ s!"    Base body reference: `checkedShiftU32` (cf. emitted `{name}_fwd`, `emit_correct_shlU32`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedShiftU32 a b (· <<< ·)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero/unit amounts, bit 31, `OOB` amount, all-ones. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(1, 0), (1, 1), (1, 31), (1, 32), (0xFFFFFFFF, 4)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `shlU32_correct_ok` /\n"
  ++ "    `shlU32_correct_err` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedShiftU32 p.1 p.2 (· <<< ·))).pretty\n"

/-- Spec stub for the `shr_u32` shape (K1: right shift, `OOB` ≥ 32). -/
def emitShrU32SpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- C signature: `uint32_t {name}(uint32_t a, uint32_t b)` (logical right shift, amounts ≥ 32 are `OOB`).\n"
  ++ s!"    Base body reference: `checkedShiftU32` (cf. emitted `{name}_fwd`, `emit_correct_shrU32`). -/\n"
  ++ s!"def {name}_spec_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedShiftU32 a b (· >>> ·)\n"
  ++ "\n"
  ++ s!"/-- Edge cases: zero/unit amounts, high bit, `OOB` amount, all-ones. -/\n"
  ++ s!"def {name}_spec_edges : List (BitVec 32 × BitVec 32) :=\n"
  ++ "  [(0x80000000, 0), (0x80000000, 1), (0x80000000, 31), (1, 32), (0xFFFFFFFF, 4)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with the `Base` body on every edge.\n"
  ++ "    TODO (user): strengthen to the gallery equations `shrU32_correct_ok` /\n"
  ++ "    `shrU32_correct_err` (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun p =>\n"
  ++ s!"    (repr ({name}_spec_fwd p.1 p.2)).pretty == (repr (checkedShiftU32 p.1 p.2 (· >>> ·))).pretty\n"

/-- Spec stub for the `xor_n` shape (K2: bounded buffer xor; the
    mirror is the emitted forward body over `xorNList`, edges cover
    overwrite / empty / partial / `OOB`). -/
def emitXorNSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.XorBuf\n\n"
  ++ s!"/-- C signature: `void {name}(uint32_t *out, const uint32_t *a, const uint32_t *b, size_t n)` (bounded xor, `n` past any buffer is `OOB`).\n"
  ++ s!"    Base body reference: the `xorNList` prefix fold (cf. emitted `{name}_fwd`, `emit_correct_xorN`). -/\n"
  ++ s!"def {name}_spec_fwd (o a b : List (BitVec 32)) (n : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  if n.toNat ≤ o.length ∧ n.toNat ≤ a.length ∧ n.toNat ≤ b.length then\n"
  ++ "    .ok (xorNList o a b n.toNat)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: basic xor, garbage-out overwrite, empty range (out unchanged), partial prefix, over-long `n`, short `a`. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64) × Result (List (BitVec 32))) :=\n"
  ++ "  [((([0, 0], [1, 2], [3, 4], 2)), .ok [2, 6]),\n"
  ++ "   ((([9, 9], [0xFFFFFFFF, 0], [0xFFFFFFFF, 0], 2)), .ok [0, 0]),\n"
  ++ "   ((([7, 7], [1, 1], [2, 2], 0)), .ok [7, 7]),\n"
  ++ "   ((([9, 9], [1, 2], [3, 4], 1)), .ok [2, 9]),\n"
  ++ "   ((([0, 0], [1, 2], [3, 4], 3)), .error .OOB),\n"
  ++ "   ((([0, 0], [1], [3, 4], 2)), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge.\n"
  ++ "    TODO (user): strengthen to a gallery equation over `xorNList`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨⟨o, a, b, n⟩, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd o a b n)).pretty == (repr want).pretty\n"

/-- Spec stub for the `scale` shape (forward + edges). -/
def emitScaleSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Scale\n\n"
  ++ s!"/-- C signature: `void {name}(uint32_t *__restrict a, size_t n, uint32_t f)` (bounded in-place scale, `n` past the buffer is `OOB`).\n"
  ++ s!"    Base body reference: the `scaleList` prefix fold (cf. emitted `{name}_fwd`, `emit_correct_scale`). -/\n"
  ++ s!"def {name}_spec_fwd (o : List (BitVec 32)) (f : BitVec 32) (n : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  if n.toNat ≤ o.length then\n"
  ++ "    .ok (scaleList o f n.toNat)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: basic scale, zero factor, empty range (unchanged), partial prefix, over-long `n`. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32) \u00d7 BitVec 32 \u00d7 BitVec 64) \u00d7 Result (List (BitVec 32))) :=\n"
  ++ "  [(([1, 2], 3, 2), .ok [3, 6]),\n"
  ++ "   ((([5, 5]), 0, 2), .ok [0, 0]),\n"
  ++ "   ((([7, 7]), 2, 0), .ok [7, 7]),\n"
  ++ "   ((([9, 9]), 2, 1), .ok [18, 9]),\n"
  ++ "   ((([1, 2]), 3, 3), .error .OOB),\n"
  ++ "   ((([]), 1, 1), .error .OOB)]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8\u27e8o, f, n\u27e9, want\u27e9 =>\n"
  ++ s!"    (repr ({name}_spec_fwd o f n)).pretty == (repr want).pretty\n"

/-- Spec stub for the ChaCha20 block shape (forward + RFC 8439 §2.3.2
    KAT edge; values cross-checked against the RFC keystream bytes). -/
def emitChachaBlockSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Block\n\n"
  ++ s!"/-- C signature: `void {name}(uint32_t *__restrict state)` (ten double-rounds over a 16-word copy, added back; short states are `OOB`, long states pass the tail through).\n"
  ++ s!"    Base body reference: the `chachaRounds`/`addBackList` fold (cf. emitted `{name}_fwd`, `emit_correct_chachaBlock`). -/\n"
  ++ s!"def {name}_spec_fwd (s : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  if 16 ≤ s.length then\n"
  ++ "    .ok (addBackList s (chachaRounds 10 s) 16)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: RFC 8439 §2.3.2 KAT, all-zero state, short state (`OOB`), long state (tail passes through). -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × Result (List (BitVec 32))) :=\n"
  ++ "  [(([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x09000000, 0x4a000000, 0x00000000]),\n"
  ++ "    .ok [0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3, 0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3, 0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9, 0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2]),\n"
  ++ "   (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),\n"
  ++ "    .ok [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),\n"
  ++ "   (([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x09000000, 0x4a000000]), .error .OOB),\n"
  ++ "   (([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c, 0x00000001, 0x09000000, 0x4a000000, 0x00000000, 0xdeadbeef]),\n"
  ++ "    .ok [0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3, 0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3, 0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9, 0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2, 0xdeadbeef])]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge.\n"
  ++ "    TODO (user): strengthen to a gallery equation over `chachaRounds`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨s, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd s)).pretty == (repr want).pretty\n"

/-- Spec stub for the ChaCha20 stream shape (forward + RFC 8439 §2.4.2
    "Sunscreen" KAT edge over the 28-word prefix (one full + one
    12-word tail block); values cross-checked against the RFC
    ciphertext bytes). -/
def emitChacha20EncryptSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Stream\n\n"
  ++ s!"/-- C signature: `void {name}(const uint32_t *key, uint32_t counter, const uint32_t *nonce, uint32_t *msg, uint32_t nwords)` (word-level §2.4.1; short inputs are `OOB`).\n"
  ++ s!"    Base body reference: the `chacha20EncryptList` fold (cf. emitted `{name}_fwd`, `emit_correct_chacha20Encrypt`). -/\n"
  ++ s!"def {name}_spec_fwd (key : List (BitVec 32)) (counter : BitVec 32)\n"
  ++ "  (nonce msg : List (BitVec 32)) (nwords : Nat) : Result (List (BitVec 32)) :=\n"
  ++ "  chacha20EncryptList key counter nonce msg nwords 0 0\n"
  ++ "\n"
  ++ s!"/-- Edge cases: RFC 8439 §2.4.2 KAT (28-word prefix), empty message, short key/nonce/message (`OOB`), single-word tail. -/\n"
  ++ s!"def {name}_spec_edges : List ((List (BitVec 32)) \u00d7 BitVec 32 \u00d7 (List (BitVec 32)) \u00d7 (List (BitVec 32)) \u00d7 Nat \u00d7 Result (List (BitVec 32))) :=\n"
  ++ "  [([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], 1,\n"
  ++ "    [0x00000000, 0x4a000000, 0x00000000],\n"
  ++ "    [0x6964614c, 0x61207365, 0x4720646e, 0x6c746e65, 0x6e656d65, 0x20666f20, 0x20656874, 0x73616c63, 0x666f2073, 0x39392720, 0x6649203a, 0x63204920, 0x646c756f, 0x66666f20, 0x79207265, 0x6f20756f, 0x20796c6e, 0x20656e6f, 0x20706974, 0x20726f66, 0x20656874, 0x75747566, 0x202c6572, 0x736e7573, 0x65657263, 0x6f77206e, 0x20646c75, 0x69206562], 28,\n"
  ++ "    .ok [0x9a352e6e, 0x80f96825, 0x2807ba41, 0x81690ddd, 0xec7a7ee9, 0xc260431d, 0xccaf270a, 0x0bae9ffd, 0xc5651bf9, 0xab334752, 0xab3d598f, 0x57b362cd, 0x24d63916, 0xab5251e6, 0x350c538f, 0xd861089f, 0xbf0dca07, 0x616a0d50, 0x088ea356, 0x5eb6228a, 0x4d51bc52, 0x06f8cc16, 0x1ae98c81, 0x363779b7, 0xbf0bf95a, 0xe65ba374, 0xed8e0bb4, 0x425e78f2]),\n"
  ++ "   ([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], 1,\n"
  ++ "    [0x00000000, 0x4a000000, 0x00000000], [], 0, .ok []),\n"
  ++ "   ([0x03020100], 1,\n"
  ++ "    [0x00000000, 0x4a000000, 0x00000000], [], 0, .error .OOB),\n"
  ++ "   ([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], 1,\n"
  ++ "    [0x00000000], [], 0, .error .OOB),\n"
  ++ "   ([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], 1,\n"
  ++ "    [0x00000000, 0x4a000000, 0x00000000], [0x6964614c], 2, .error .OOB),\n"
  ++ "   ([0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c], 1,\n"
  ++ "    [0x00000000, 0x4a000000, 0x00000000], [0x6964614c], 1,\n"
  ++ "    .ok [0x9a352e6e])]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge.\n"
  ++ "    TODO (user): strengthen to the §2.4.1 fold equation. -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun \u27e8key, counter, nonce, msg, nwords, want\u27e9 =>\n"
  ++ s!"    (repr ({name}_spec_fwd key counter nonce msg nwords)).pretty == (repr want).pretty\n"

/-- Spec stub for the SHA-256 compress shape (forward + FIPS 180-4 §8.1.1
    "abc" KAT edge; values cross-checked against `sha256Compress_kat`). -/
def emitSha256CompressSpecText (name : String) : String :=
  emitSpecHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Sha\n\n"
  ++ s!"/-- C signature: `void {name}(uint32_t *__restrict st)` (compress the 16-word block at `st[8..24]` into the 8-word state; short states are `OOB`, long states pass the tail through).\n"
  ++ s!"    Base body reference: the `sha256CompressFwd` fold (cf. emitted `{name}_fwd`, `emit_correct_sha256`). -/\n"
  ++ s!"def {name}_spec_fwd (s : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  if 24 ≤ s.length then\n"
  ++ "    .ok (sha256CompressFwd s)\n"
  ++ "  else .error .OOB\n"
  ++ "\n"
  ++ s!"/-- Edge cases: FIPS 180-4 §8.1.1 \"abc\" KAT, all-zero state, short state (`OOB`), long state (tail passes through). -/\n"
  ++ s!"def {name}_spec_edges : List (List (BitVec 32) × Result (List (BitVec 32))) :=\n"
  ++ "  [(([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19, 0x61626380, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000018]),\n"
  ++ "    .ok [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad, 0x61626380, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000018]),\n"
  ++ "   (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),\n"
  ++ "    .ok [0x7ca51614, 0x425c3ba8, 0xce54dd2f, 0xc2020ae7, 0xb6e574d1, 0x98136d0f, 0xae7e26cc, 0xbf0be7a6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),\n"
  ++ "   (([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19, 0x61626380, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000]), .error .OOB),\n"
  ++ "   (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xdeadbeef]),\n"
  ++ "    .ok [0x7ca51614, 0x425c3ba8, 0xce54dd2f, 0xc2020ae7, 0xb6e574d1, 0x98136d0f, 0xae7e26cc, 0xbf0be7a6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xdeadbeef])]\n"
  ++ "\n"
  ++ s!"/-- Prop-test entry: the mirror agrees with ground truth on every edge.\n"
  ++ "    TODO (user): strengthen to a gallery equation over `sha256CompressFwd`\n"
  ++ "    (proved by hand in `Circe.Specs`). -/\n"
  ++ s!"def {name}_spec_check : Bool :=\n"
  ++ s!"  {name}_spec_edges.all fun ⟨s, want⟩ =>\n"
  ++ s!"    (repr ({name}_spec_fwd s)).pretty == (repr want).pretty\n"


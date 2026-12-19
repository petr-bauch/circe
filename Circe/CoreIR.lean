/-!
Circe.CoreIR — verified core IR for the Ownable-C subset.

`CoreIR` is the trust boundary output: unverified parser text can never
reach `Emit` without passing `validate : RawIR → Option Func`.
Pointers appear as values only through the L-slice node capability
(`Value.ptrVal`, an opaque `Option Addr` with `none` for null):
equality, link load (`pgetNext`), and link store (`psetNext`) only —
no arithmetic, no int↔pointer casts (pointer arithmetic stays out of
scope). All other pointers become ownership roles (`BorrowRole`),
per docs/SUBSET.md and docs/PIPELINE.md.
-/

/-- Addresses into `Mem` (the `L`-slice node capability payload). -/
abbrev Addr := Nat

/-- C types admitted (see docs/SUBSET.md). Widths are in bits. -/
inductive CType : Type
  | void
  | bool
  | i (w : Nat)
  | u (w : Nat)
  | array (t : CType) (n : Nat)
  | struct (name : String) (fields : List CType)
  | vecBlock

/-- Ownership role of a function parameter or return. `mutBorrow` is a
    `T *__restrict` param unique for its region; `sharedBorrow` is a
    `const T *` with a length param (pure copy semantics); `pinnedCell`
    (G3/S2) is a `T *` whose single word the callee may store through:
    opt-in pinning allocates a live 1-word cell holding the value and
    pins address + tag in the `Layout` (the S1 `mstore` target). Only
    `.i32` values pin; anything else is `none` (loud at call). -/
inductive BorrowRole : Type
  | owned
  | mutBorrow (region : Nat)
  | sharedBorrow
  | pinnedCell
  deriving DecidableEq, Repr

/-- A function parameter: name, type, and ownership role. -/
structure Param : Type where
  name : String
  ty : CType
  role : BorrowRole

/-- Literals of the Phase 3–4 fragment. Integer width is checked against the
    context `CType` by `validate`; `Eval` interprets `i32` as `Value.i32`,
    `u32` as `Value.u32`, `i64` as `Value.i64`, `u64` as `Value.u64`,
    and `b` as `Value.b`. -/
inductive CLit : Type
  | i32 : BitVec 32 → CLit
  | u32 : BitVec 32 → CLit
  | i64 : BitVec 64 → CLit
  | u64 : BitVec 64 → CLit
  | b : Bool → CLit
  | arr32 : List (BitVec 32) → CLit
  | nullptr : CLit
  deriving DecidableEq, Repr

/-- C expressions for the admitted fragment. `add` is signed `nsw`-checked
    addition (`cir.add nsw`, width-polymorphic over the `Value` tags:
    `i32` via `checkedAddI32`, `i64` via `checkedAddI64` — S3b);
    `uadd` is wrapping unsigned addition (plain `cir.add`, over
    `u32`/`u64`); `usub` is wrapping unsigned subtraction (plain
    `cir.sub` on unsigned, over `u32`/`u64` — N4d-iv-b1: `_M_check_len`
    length arithmetic, iterator `miEl`, `back`); `s64diff` is the fused
    `cir.ptr_diff` over `s32` (bit-exact `u64` subtraction delivered as
    `i64` — N4d-iv-b1: iterator `mi`, whose `s64` result the caller
    casts back to `u64`); `tif c t e` is the pure ternary
    (`cir.ternary`: `c` must evaluate to a `b`, otherwise `AssertFail`
    — N4d-iv-b1: `_M_check_len` length pick); `umul` is wrapping unsigned multiplication (plain
    `cir.mul` on unsigned: C unsigned arithmetic wraps, never fails);
    `ult` is unsigned comparison (`cir.cmp lt` on unsigned);
    `ueq` is width-polymorphic bit equality (`cir.cmp eq` compares
    bits regardless of signedness, so `u32`/`u64`/`i32`/`i64` pairs
    are all defined; mixed widths are `AssertFail`);
    `une` is width-polymorphic bit inequality (the `ueq` twin:
    `cir.cmp ne` — N4d-iv-b2 fuses the emplace raw-pointer guard
    to `len ≠ cap` over `u64` words);
    `idx a i` is bounded indexing (`cir.ptr_stride` + `cir.load`).
    `idxi a i` is `i32`-flavored bounded indexing over the same
    `arr32` word list (`cir.get_element` with a `u64` index, as in
    `std::array<int32_t, N>` reads — N4d; `OOB` off the end, mirroring
    `idx`).
    `optHas o` reads the engaged bit of `std::optional<int32_t>`
    `o` (`_M_is_engaged` fused: `o` must be an `optVal`); `optGet o`
    reads the payload word (`_M_get` fused: engaged `optVal` delivers
    the word, disengaged is `AssertFail` — the `cir.unreachable`
    assert made loud).
    `spanLen s` reads the extent of `std::span<const int32_t>` `s`
    (`size` / `_M_extent` fused: `s` must be a `spanVal`, delivered
    as a `u64` word); `spanAt s ie` is bounded indexing over the
    reified words (`operator[]` fused: `ie` must be a `u64`, `OOB`
    off the end, mirroring `idx`).
    `stdVecLen s` reads the length of `std::vector<int32_t>` `s`
    (`size` fused: the `_M_finish` / `_M_start` loads + `ptr_diff` +
    `cast` fuse into the read — `s` must be a `stdVecVal`, delivered
    as a `u64` word); `stdVecAt s ie` is bounded indexing over the
    reified words (`operator[]` fused: `ie` must be a `u64`, `OOB`
    off the end, mirroring `spanAt`).
    Owned-triple operations (N4d-iv-b1: `std::vector<int32_t>` growth
    leaves over `stdVecOwned` — the uniquely-owned heap triple
    `(buf, len, cap)` with `buf` a live-or-consumed `Vec32` block):
    `vgrowLen s` / `vgrowCap s` project the length / capacity as a
    `u64` word (`s` must be a `stdVecOwned`); `vgrowAt s ie` reads
    the word at `u64` offset `ie` (`OOB` at or past the length);
    `vgrowNew ce` allocates a fresh zeroed `cap`-word buffer with
    length `0` (`ce` must be a `u64`; `_M_allocate` fused — the
    `n == 0` null branch coincides with the empty triple under the
    null-iff-`cap == 0` convention, so both branches build the same
    value).
    Composer-only pure operations (N4d-iv-b2: `_M_realloc_insert` /
    `emplace_back` growth composition over the frozen b1 leaves —
    these never appear in leaf bodies, only in composer `Func`s):
    `vgrowSetLen s e` rebuilds the owned triple `s` with length `e`
    (same buffer and capacity; `s` must be a `stdVecOwned`, `e` a
    `u64` — the `_M_start` / `_M_finish` / `_M_end_of_storage`
    header stores fused, the pointer computations dropped since the
    buffer identity and capacity already thread through the fresh
    triple); `u64ofI64 e` reinterprets an `i64` word as `u64`
    (same 64 bits retagged; `e` must be an `i64` — the
    `cir.cast integral s64 -> u64` on the `mi` difference fused).
    `fget o f` is struct field projection (`cir.get_member` + `cir.load`
    fused: `o` must be a `structVal`, `f` one of its fields); `pmk x y`
    builds the S2 `Point` value from two `i32` field exprs (field-wise
    update functionalized: `q.x = …; q.y = …; return q`); `pair x y`
    builds the G1 two-output `IPair` value from two `i32` exprs
    (multi-writer functionalization: `*p = …; *q = …` returns both
    updated words; model-only until a G2 consumer admits it);
    `i32ofU64 e` narrows a `u64` index word to `i32` (wrapping mod
    2^32, C `(int)` cast on indices; V2 two-sum early `IPair`
    return over `u64` loop indices).
    `u64ofI32 e` widens an `i32` word to `u64` (sign-extension, C
    integer promotion on values read out of `int` vectors; the G5a
    pop-read twin of the narrowing cast).
    `mload s ie` (G3/S3) is the `B2` load twin of `mstore`: reads
    the `i32` word at `u64` offset `ie` of the cell pinned to slot
    `s` (address + tag from the `Layout` pin; unpinned slot, tag
    mismatch, dead block, or short read is loud). The pure
    evaluator reports `AssertFail` (no value mirror, as `mstore`).
    `pgetNext e` (L3a) loads the link of the node `e` points to:
    `e` must evaluate to a `ptrVal` (the block's own tag is used,
    so no layout pin is needed; null, missing, dead, or short
    block is loud). The pure evaluator reports `AssertFail` (no
    value mirror, as `mload`). `pgetRight e` (P1 tree kit) is the
    index-2 twin of `pgetNext` (the right link of a 3-word
    tree node); same loudness discipline, same lack of value
    mirror.
    `boxNew e` is `new Box{…}` (`cir.call @_Znwm` + bitcast + field
    store fused: `e` must be an `i32`); `boxGet b` is `p->x`
    (`cir.get_member` + `cir.load` fused: `b` must be a `boxVal`;
    use-after-`delete` is `AssertFail`).
    `viewLen s` reads the length of `std::string_view` `s`
    (`begin`/`end` fused: `s` must be a `viewVal`, delivered as a
    `u64` word); `viewAt s ie` is bounded indexing over the reified
    bytes (`ie` must be a `u64`, `OOB` off the end, mirroring
    `spanAt` — the `s8i` load + `s8i -> s32i` sext fuse into the
    read, delivered as a sign-extended `i32`).
    `nnew` is the raw 2-word `malloc` node cell (key/link);
    `nnew3` (P1 tree kit) is its 3-word twin for `Node{key,left,right}`
    (zeroed via `memAlloc m 3`). Both report `AssertFail` in the pure
    evaluator (allocation has no value mirror).
    `linkOf` encodes a live node pointer as its `linkWord` word
    (delivered as `u32`; null is `AssertFail` — the stack never
    holds null); `ptrOf` decodes a `u32` word back to a pointer
    via `addrOfWord` (both are pure computations, P1 inorder
    stack kit). `arrNew se` allocates a zeroed `se`-word `arr32`
    block (`u64` size; the local fixed-stack `alloca`, pinned
    like `vnew`) and reports `AssertFail` in the pure evaluator
    (like `nnew3`).
    Each constructor requires per-op `Eval`/`Emit` lemmas before admission
    (see docs/PIPELINE.md). -/
inductive CExpr : Type
  | lit : CLit → CExpr
  | var : String → CExpr
  | add : CExpr → CExpr → CExpr
  | uadd : CExpr → CExpr → CExpr
  | usub : CExpr → CExpr → CExpr
  | s64diff : CExpr → CExpr → CExpr
  | tif : CExpr → CExpr → CExpr → CExpr
  | umul : CExpr → CExpr → CExpr
  | neg : CExpr → CExpr
  | sdiv : CExpr → CExpr → CExpr
  | srem : CExpr → CExpr → CExpr
  | i8wrap : CExpr → CExpr
  | bxor : CExpr → CExpr → CExpr
  | band : CExpr → CExpr → CExpr
  | bor : CExpr → CExpr → CExpr
  | bshl : CExpr → CExpr → CExpr
  | bshr : CExpr → CExpr → CExpr
  | ult : CExpr → CExpr → CExpr
  | slt : CExpr → CExpr → CExpr
  | ueq : CExpr → CExpr → CExpr
  | une : CExpr → CExpr → CExpr
  | idx : String → CExpr → CExpr
  | optHas : String → CExpr
  | optGet : String → CExpr
  | spanLen : String → CExpr
  | spanAt : String → CExpr → CExpr
  | viewLen : String → CExpr
  | viewAt : String → CExpr → CExpr
  | stdVecLen : String → CExpr
  | stdVecAt : String → CExpr → CExpr
  | vgrowLen : String → CExpr
  | vgrowCap : String → CExpr
  | vgrowAt : String → CExpr → CExpr
  | vgrowNew : CExpr → CExpr
  | vgrowSetLen : String → CExpr → CExpr
  | u64ofI64 : CExpr → CExpr
  | idxi : String → CExpr → CExpr
  | idxu : String → CExpr → CExpr
  | vnew : CExpr → CExpr
  | nnew : CExpr
  | nnew3 : CExpr
  | linkOf : CExpr → CExpr
  | ptrOf : CExpr → CExpr
  | arrNew : CExpr → CExpr
  | vget : String → CExpr → CExpr
  | boxNew : CExpr → CExpr
  | boxGet : String → CExpr
  | fget : String → String → CExpr
  | pmk : CExpr → CExpr → CExpr
  | pair : CExpr → CExpr → CExpr
  | i32ofU64 : CExpr → CExpr
  | u64ofI32 : CExpr → CExpr
  | u64ofU32 : CExpr → CExpr
  | mload : String → CExpr → CExpr
  | pgetNext : CExpr → CExpr
  | pgetVal : CExpr → CExpr
  | pgetRight : CExpr → CExpr
  deriving DecidableEq, Repr

/-- Minimal statement language. `let_`/`assign` bind pure expressions and
    `return_` returns one; `if_` branches on a `Value.b` condition; `while_`
    is fuel-bounded (see `EVAL_FUEL`: loops must terminate within
    `EVAL_FUEL` iterations; exhaustion reports `AssertFail`).
    `break_`/`continue_` (S3a) are loop-scoped: `break_` exits the
    innermost `while_`, `continue_` starts its next iteration; outside a
    loop they are `AssertFail` (and `validate` admits them only in the
    exact `skip_sum` shape, so this is incompleteness, never unsoundness).
    `callRet dst f args` binds `dst` to the return value of the program
    function `f` applied to the values of `args` (S1: DAG calls into
    call-free leaves, evaluated by `evalProgStmt` in `Circe.Eval`;
    `call` stays a legacy `fellThrough` stub, never produced by
    `validate`). `callProg dst f args` is the depth-n twin of
    `callRet` (N4d-iv-b2: composer calls composer — emplace calls
    `_M_realloc_insert`, push_back calls emplace, entry calls
    push_back): the callee runs under the full program evaluator
    (`evalProgFunc` / `memEvalProgFunc`, same fuel), so arbitrarily
    deep `Prog` call DAGs evaluate; leaf calls stay `callRet`.
    Heap block statements: `vset`/`vfree` thread `Vec32` /
    `Vec64` values with an affine token; `vrealloc vec m` (M1c) resizes
    the named block to `m` words via `vecRealloc` (prefix preserved,
    growth zero-filled, never fails). `boxFree box` (M2c) consumes the
    named box via `boxFree` (double-`delete` is `AssertFail`).
    `cleanup body` (M2b) sequences a
    destructor-guarded scope: the body runs, then the `cleanup normal`
    region (a trivial-dtor call, a no-op at validation, so `cleanup`
    evaluates exactly its body; the trailing `cir.trap` marks the
    unreachable exceptional path and has no model).
    Borrowed-vector store (W): `vecSet s ie ve` stores the `i32`
    word `ve` at `u64` offset `ie` of the `stdVecVal` reified words
    `s` (non-const `at()` fused: the entry guard makes OOB
    unreachable; a stray OOB is loud `OOB`, mirroring `arrSet` —
    deliberately distinct from the entry-level `AssertFail`).
    Unlike `vgrowSet` (owned triple + `Mem` buffer), the borrow has
    no heap identity: the update is in-env only.
    Owned-triple statements (N4d-iv-b1): `vgrowSet t ie ve` stores
    the `i32` word `ve` at `u64` offset `ie` of the `stdVecOwned`
    triple `t` (`construct` fused: use-after-free is `AssertFail`,
    offset at or past the capacity is `OOB` — the slot must be live
    storage, mirroring `vset`); `vgrowFree t` consumes the triple's
    buffer (`_M_deallocate` / dtor fused: double-`free` is
    `AssertFail`, mirroring `vfree`); `fail` is the loud abort
    (noreturn-throw call sites fused: `_M_check_len`'s
    `length_error`, `new_allocator::allocate`'s `bad_alloc` /
    `bad_array_new_length` — hitting it is `AssertFail`, never a
    silent model). B2 scalar store (G3/S1): `mstore s ie ve`
    stores the `i32` word `ve` at `u64` offset `ie` of the cell
    pinned to slot `s` in the `Layout` (address + tag come from
    the pin, which S2 opt-in pinning provides; the value env is
    untouched — there is no value mirror, cell stores are
    `Mem`-space). The pure evaluator reports `AssertFail`
    (value-only by design: incompleteness, never unsoundness,
    mirroring `break_`/`continue_` outside loops); G3 open
    contracts are proved directly in `Mem` space. L-slice link
    store (L3a): `psetNext dst link` stores the encoded link `link`
    (`ptrVal`, `none` writes null) into the next field of the node
    `dst` points to (`dst` must be a live `ptrVal`; the block's own
    tag is used, so no layout pin is needed; null destination,
    missing, dead, or short block is loud). The pure evaluator
    reports `AssertFail` (value-only by design, as `mstore`).
    `psetRight dst link` (P1 tree kit) is the index-2 twin of
    `psetNext` (the right link of a 3-word tree node); same tag,
    encoding, loudness, and lack of value mirror. -/
inductive CStmt : Type
  | skip
  | seq (a b : CStmt)
  | cleanup (body : CStmt)
  | let_ (name : String) (ty : CType) (val : CExpr)
  | assign (name : String) (val : CExpr)
  | vset (vec : String) (idx val : CExpr)
  | vrealloc (vec : String) (newSize : CExpr)
  | vfree (vec : String)
  | boxFree (box : String)
  | vgrowSet (t : String) (idx val : CExpr)
  | vgrowFree (t : String)
  | arrSet (arr : String) (idx val : CExpr)
  | vecSet (s : String) (idx val : CExpr)
  | mstore (slot : String) (idx val : CExpr)
  | psetNext (dst link : CExpr)
  | psetRight (dst link : CExpr)
  | psetVal (dst val : CExpr)
  | nfree (dst : CExpr)
  | fail
  | if_ (cond : CExpr) (then_ else_ : CStmt)
  | while_ (cond : CExpr) (body : CStmt)
  | doWhile_ (cond : CExpr) (body : CStmt)
  | break_
  | continue_
  | call (func : String) (args : List String)
  | callRet (dst func : String) (args : List String)
  | callProg (dst func : String) (args : List String)
  | callShare (dst func : String) (args : List String)
  | return_ (val : CExpr)

/-- A validated function: name, params, return type, and body. -/
structure Func : Type where
  name : String
  args : List Param
  ret : CType
  body : CStmt

/-! ## Link-word codec (L-slice node links) -/

/-- Link encoding: null is the zero word; a live link `a` is the
    word `a + 1` (so every live link word is nonzero below
    `2 ^ 32). Exactness (`a + 1 < 2 ^ 32`) is an explicit side
    condition on every consumer. -/
def linkWord : Option Addr → BitVec 32
  | none => 0
  | some a => BitVec.ofNat 32 (a + 1)

theorem linkWord_none : linkWord none = 0 := rfl

theorem linkWord_some (a : Addr) :
    linkWord (some a) = BitVec.ofNat 32 (a + 1) := rfl

/-- A live link word is nonzero (exactness side condition). -/
theorem linkWord_some_ne_zero {a : Addr} (h : a + 1 < 2 ^ 32) :
    linkWord (some a) ≠ 0 := by
  rw [linkWord_some]
  intro heq
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hto
  have hz : BitVec.toNat (0 : BitVec 32) = 0 := by decide
  rw [hz] at hto
  omega

/-- Link words are injective on in-range addresses. -/
theorem linkWord_some_inj {a b : Addr}
    (ha : a + 1 < 2 ^ 32) (hb : b + 1 < 2 ^ 32)
    (h : linkWord (some a) = linkWord (some b)) : a = b := by
  rw [linkWord_some, linkWord_some] at h
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at hto
  exact Nat.add_right_cancel hto

/-- Null never collides with a live link. -/
theorem linkWord_none_ne_some {a : Addr} (h : a + 1 < 2 ^ 32) :
    linkWord none ≠ linkWord (some a) := by
  rw [linkWord_none]
  exact Ne.symm (linkWord_some_ne_zero h)

/-- Link decoding: the zero word is null, anything else is the
    address one below the word value (total; the inverse of
    `linkWord` only under the exactness side condition). -/
def addrOfWord (w : BitVec 32) : Option Addr :=
  if w = 0 then none else some (w.toNat - 1)

/-- Decoding inverts encoding on in-range addresses. -/
theorem addrOfWord_linkWord_some {a : Addr} (h : a + 1 < 2 ^ 32) :
    addrOfWord (linkWord (some a)) = some a := by
  have hne : BitVec.ofNat 32 (a + 1) ≠ 0 :=
    linkWord_some_ne_zero h
  have hto : (BitVec.ofNat 32 (a + 1)).toNat = a + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [linkWord_some, addrOfWord, ite_eq_right hne, hto,
    Nat.add_sub_cancel]

/-- Decoding inverts encoding on null, unconditionally. -/
theorem addrOfWord_linkWord_none :
    addrOfWord (linkWord none) = none := by
  rw [linkWord_none, addrOfWord]
  exact ite_eq_left rfl

/-- Encoding inverts decoding on every word (re-encoding a
    decoded link is the identity — the unlink store writes back
    exactly the loaded word). -/
theorem linkWord_addrOfWord (w : BitVec 32) :
    linkWord (addrOfWord w) = w := by
  rw [addrOfWord]
  split
  · next heq =>
    rw [heq]
    exact linkWord_none
  · next hne =>
    have hto : w.toNat ≠ 0 := by
      intro hz
      apply hne
      have hz0 : w.toNat = (0 : BitVec 32).toNat := by simpa using hz
      have heq0 := BitVec.eq_of_toNat_eq hz0
      simpa using heq0
    have hpos : 0 < w.toNat := Nat.pos_of_ne_zero hto
    have hsub : w.toNat - 1 + 1 = w.toNat := Nat.sub_add_cancel hpos
    rw [linkWord_some, hsub]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt w.isLt

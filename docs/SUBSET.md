# Circe — Admitted Subset (normative)

Anything not listed here is rejected by `validate` with a precise code:
`alias-reject`, `escape-reject`, `oob-possible`, `out-of-subset`.
In-subset divergence is P0; out-of-subset must reject loudly.

## Types

`void`, `_Bool`, `i8/i16/i32/i64`, `u8/u16/u32/u64` (proved:
loop-free `i32`/`u32` throughout plus 64-bit `add64`/`addu64` per
`DELIVERED.md` S3b and the single-block `u64` heap shape
(`vec_alloc_u64`, M1b); 8/16-bit promote to `i32` in CIRGen and are
rejected with the promotion message; 64-bit loops/arrays/structs and
multi-block `u64` heaps are future work), `T*` (disciplined only, see
below), arrays via length-paired params, structs by value (S2: `Point
{ i32 x, y }` only; no bitfields).
No `void*`, no int↔ptr casts, no `volatile`/`_Atomic`,
no unions/variadics/VLAs.

## Statements / expressions

Functions, locals, `if`/`while`/`for`/`do`, `return`,
`break`/`continue` (S3a: `skip_sum` shape only — single bounded `u32`
loop, `continue` at `i == 2`, `break` at `i == 8`), nested loops
(S3a: `nested_sum` shape only), early return in loops (S3a: `find_eq`
shape only), `switch` (S3a: `cls` shape only — equality cases on
`0`/`1` + `default`, every case a bare const `return`).
int arithmetic/logic/comparison, int↔int and bool casts,
disciplined `&`/`*`, array indexing `a[i]` with length param,
struct field access (S2: `translate` shape — by-value `Point`
reads `p.x`/`p.y`, `nsw` field adds, by-value `Point` return; M2a:
method-leaf shape — `this` reads `x`/`y`, one `nsw` add, `i32` return).
Uniquely-owned heap, `u32`-only (`vec_alloc` shape) or `u64`-only
(`vec_alloc_u64` shape, M1b monomorphized mirror): `malloc(n *
sizeof(uint32_t))` / `malloc(n * sizeof(uint64_t))`
with same-function length `n`, bounded `v[i]`, at most one `free(v)`
(leak allowed, M1d; double-`free` rejected)
(`vec_alloc` / `vec_alloc_u64` shapes) or two `malloc`s + at most two `free`s
with a fill/copy/sum discipline (M1a `vec_copy_sum` shape, `u32`-only:
both blocks live at once, disjoint by construction) or one `malloc` +
one `realloc` (to `2*n`) + at most one `free` with a fill / fill-extension /
sum discipline (M1c `vec_realloc` shape, `u32`-only: growth preserves
the `min(old, new)` prefix, zero-fills growth, never fails; the
`realloc(p, 0)` / `realloc(NULL, n)` spellings are rejected loudly).
No `goto` (`cir.br` is matched line-aware so `cir.break` never trips
it), `setjmp`, non-lowerable `switch`, no function pointers, no other
heap shapes, read-only `const`
globals only. Calls: S1 DAG into admitted leaves (recursion rejected).

## Ownership roles

- **owned**: by-value locals/params/returns (ints, structs-as-values,
  arrays-as-lists, heap blocks-as-values with affine token).
- **mutBorrow(region)**: `T *__restrict` param, unique for its region.
  Caller `f(&y)` becomes `y ← f_fwd y`.
- **sharedBorrow**: `const T *` + length param; pure `List` argument
  (copy semantics for verification).

## Rules

1. `T*` params must be `__restrict__` or oracle-proven `noalias`.
   (C++ M2: `this` / `const&` params carry `nonnull + dereferenceable
   + noundef` instead — `this` cannot carry `restrict` / `noalias`;
   see `DELIVERED.md` M2 and `PINS.md`.)
   (N2c recovery: the single live array of an admitted reader shape
   (`sum` / `sum_caller` / `find_eq`, e.g. `sum_norestrict`) needs
   neither — singleton footprint + read-only CoreIR recover noalias
   from construction; writers and multi-pointer shapes still need
   attr text or a `noalias` verdict.)
   (L-ptr exemption: an entry with exactly one live pointer param
   that is bare (no `noalias` attr / triple / recovery) AND whose
   verdict is honestly `unknown` needs neither — no uniqueness claim
   exists anywhere to corroborate, so the shape arm decides
   admission. A `noalias`/`mayAlias` verdict is itself a claim the
   text must corroborate, and two or more live pointer params can
   always alias: both keep the requirement.)
2. No two live params may alias (oracle verdict required).
3. No escaping, except the borrow-return pattern below.
4. Indexing only as `p[i]` / `*(p+i)` with `0 <= i < n`, `n` a
   same-function length argument.
5. `&x` may only feed a `restrict` call in the same scope.
6. Borrow-return (`choose`-shape): a `T*` return must be exactly one of
   the `T*` inputs. Generates forward + backward functions.
   Single-region only; nested/multiple regions rejected.
7. Loops must be length-paired (`sum_array` shape) and terminate within
   `EVAL_FUEL` (4096); exhaustion is `AssertFail` (incompleteness, never
   unsoundness); over-long lengths are `OOB`. Phase 1 spelling
   tolerance: the `sum_array` entry also admits the `cir.while`
   loop-form spelling with identical `cond`/body/step regions
   (`robust_sum_while`), emitting the same body as the `cir.for`
   spelling.
8. Heap (`vec_alloc` / `vec_copy_sum` / `vec_alloc_u64` / `vec_realloc`
    shapes):
   `malloc(n * sizeof(uint32_t))` / `malloc(n * sizeof(uint64_t))`,
   only `v[i]` for `0 <= i < n`, every block freed at most once on
   every path (M1d: leak is forgetting a value, sound; double-`free`
   rejected; more `free`s than `malloc`s is double-`free`), no escape.
   `vec_alloc`: single live `u32` allocation; `vec_alloc_u64` (M1b):
   single live `u64` allocation (monomorphized mirror, no `Vec α`
   polymorphism; mixed-width access is `AssertFail` per S3b policy);
   `vec_copy_sum` (M1a): two live `u32`
   allocations, fill `a` / copy `a` into `b` / sum `b`, `free(a)` then
   `free(b)` (each at most once; leak allowed, M1d) — disjoint by
   construction (two `malloc` results).
   `vec_realloc` (M1c): one live `u32` allocation grown by a single
   `realloc` to `m = n + n`, fill `[0,n)` / fill extension `[n,m)` /
   sum `[0,m)`, at most one `free` (leak allowed, M1d) — prefix preserved, growth zero-filled,
   never fails (no OOM path); `realloc(p, 0)` / `realloc(NULL, n)`
   spellings rejected (use `free` / `malloc` directly). Blocks
   are values + affine tokens (`Vec32.freed` / `Vec64.freed`), not addresses.
9. DAG calls (S1) + one recursive shape (P2-M8): callers target
   admitted call-free leaves only (`add`, `sum_array`); exact
   caller shapes (`add_caller`: three `i32` + two `@add` sites;
   `sum_caller`: `(ptr, n)` + one `@sum_array` site). The single
   exception is the `vec_quicksort` recursive-caller shape (exact
   multiset: nine mut `at()` + two self-calls; the self-calls are
   `callProg`, which steps fuel down per call, so recursion
   terminates by the fuel budget with exhaustion as `AssertFail`).
   G1 adds one call-in-loop shape: the `chacha20_encrypt` caller
   (exact multiset: one outer `cir.while`, two `cir.for`, one
   `cir.if`, two `cir.call @chacha20_block(` sites — one in the loop
   body, one in the tail branch; the callee is the call-free K4 leaf).
   The C1 program-threading loop already runs loop bodies under the
   program evaluator, so the call resolves by name against the
   program; fuel is the loop budget as before.
   P5.2 adds generic caller admission (`Circe.Validator.Caller`,
   phase 2 after the exact-shape phase 1, which keeps priority):
   straight-line ANF callers (alloca/store/load/copy rebinds,
   `callRet`/`if`/`return`) over already-admitted callees are
   admitted to a fixpoint; self-calls, unknown callees, cycles,
   and unadmitted callees reject with dedicated messages
   (`GoldenCaller`, 18). The first generic consumers are the
   `ini_multi` depth-2 DAG (`ini_lookup_or` / `ini_get2` over the
   P5.1 core). Stubbed (untranslated) callees are admitted since
   milestone S in `docs/ROADMAP.md` (`Circe.Validator.Slice`:
   explicit entry + stub cut-set, signature-only stub `Func`s over
   the generic-caller sorts, dedicated rejections for unknown /
   entry-is-stub / self-call / cycle / unsupported stub
   signatures), under the trust rule in `docs/SPIKES-2026-12.md` D3.
   Step 5.5 bridges slicing to the new pipeline
   (`Lower.lowerSliceOf`): the same entry/stub trust rule over
   the `CirFunc` call graph of a (possibly merged multi-TU)
   module, with signature-only stub `Func`s through the wider
   stub sorts (`lowerParam` sorts plus single-reference corpus
   vector records erased to the `std::vector<int>` object type;
   other signatures reject loudly). The R5 exemplar stubs the
   7-function Dijkstra kernel cone over the split program
   (`GoldenSlice5`; sliced proof `dijkstraShellSliced_agree`).
   All other self-calls (recursion), mutual recursion, unknown
   callees, calls in loop bodies outside this exact shape, and
   misshapen callers are rejected. Semantics:
   `callRet dst f args` binds `dst` to the callee return
   (`evalProgStmt` dispatches to `evalFuncFuel` at the same fuel;
   errors propagate).
10. Struct-by-value (S2): `translate` shape only — by-value `Point`
    + two `i32` deltas, `Point` return; `cir.get_member` reads of
    `x`/`y`, `nsw` field adds, no calls/control-flow/heap/indexing.
    Semantics: `fget o f` projects a `structVal` field, `pmk x y`
    builds the `Point` value (field-wise update functionalized).
    Misshapen struct uses (wrong arity, struct + call, passthrough,
    `get_member` on non-structs) are rejected.
11. Control flow (S3a): exact shapes only —
    `nested_sum` (two `u32` bounds, nested `cir.for`, wrapping
    `s += i * j`),
    `skip_sum` (one `u32` bound, `cir.break`/`cir.continue` at
    `i == 8`/`i == 2`, wrapping `s += i`; `continue` runs the
    `cir.for` step region, modeled by an explicit increment before
    the signal),
    `find_eq` (`noalias` pointer + length + needle, early `return` in
    a bounded loop; over-long lengths are `OOB` unless an early hit
    fires first),
    `cls` (`cir.switch` with equality cases on `0`/`1` + `default`,
    every case a bare const `return` of `10`/`20`/`30` from its own
    region, lowered to an `if_` chain),
    `cls_fall` (N6b-i: empty `case 0` falling through to `case 1`
    returning `10`, `default` `30`),
    `cls_dense` (N6b-i: equality cases on `0`..`7` + `default`, bare
    const `return`s of `0`/`10`/../`70`/`80`; dense switches stay
    `cir.switch` at CIR level — jump tables only appear at LLVM
    lowering — so the `if_` chain covers all densities),
    `cls_break` (N6b-ii: equality cases on `0`/`1` with no `default`;
    every case stores its const (`10`/`20`) to the result local and
    exits via `cir.break`; the epilogue returns the local, unmatched
    scrutinees keep the `99` initializer; lowered to guarded assigns,
    the `break`s erase over disjoint guards),
    `cls_add` (N6b-iii: two `u32`s — scrutinee + operand — equality
    cases on `0`/`1` + `default`; the compute cases answer `y + 1` /
    `y + 2` via plain wrapping `cir.add` (exactly two adds whole-text,
    one per region, no `nsw`); `default` returns `y` directly with no
    const; lowered to a `uadd` if-chain).
    No other arithmetic in case bodies (`arithOpCount == 0` for the
    const-only family, `== 2` for `cls_add`).
    Semantics: `break_`/`continue_` are loop-scoped `Outcome` signals
    (`broke`/`continued` escaping a body is `AssertFail`); older
    shapes exclude `cir.break`/`cir.continue`/`cir.switch`/`cir.case`
    via `noBreakContinueSwitch`, so a loop-exit can never validate as
    a plain loop. Misshapen uses (break outside loops, non-lowerable
    switches, wrong-signature lowerings, single-return searches,
    arithmetic in case bodies, permuted const mappings,
    `break`-switches with `default` / fallthrough-into-`break` /
    wrong arity, compute bodies with the wrong signature (dedicated
    `cls_add` message) / signed-`nsw` / non-add ops) are
    rejected with dedicated messages.
12. Widths (S3b): loop-free 64-bit adds only —
    `add64` (`!s64i` params/return, `cir.add nsw`, checked via
    `checkedAddI64`) and `addu64` (`!u64i`, plain wrapping `cir.add`).
    Semantics: `add`/`uadd`/`umul`/`ult` dispatch on the `Value`
    tags (`i32`/`i64`, `u32`/`u64`); `ueq` is width-polymorphic bit
    equality (same-width pairs always defined, N4b); mixed widths
    are `AssertFail`.
    Misshapen uses (width-mixed adds, `nsw`-less signed-64 arithmetic,
    8/16-bit promotion shapes) are rejected with dedicated messages.
13. Methods (M2a): exact shapes only —
    `_ZNK5Point3sumEv` leaf (single `this` with the single-reference
    triple, `get_member` reads of `x`/`y`, one `nsw` field add, `i32`
    return; `this` binds the `Point` value, copy semantics) and
    `_Z13point_sum_refRK5Point` entry (single `const&` with the triple,
    exactly one call site to the mangled leaf, `i32` return; S1
    `callRet` discipline with the leaf matched by (mangled) name).
    Semantics: the leaf evaluates `checkedAddI32` on the projected
    fields (`pointSum`); the entry dispatches to the leaf at the same
    fuel via `evalProgFunc`; errors propagate. Method/ctor/dtor defs
    need no oracle facts (uniqueness is the attr triple in the CIR
    text). By-value struct params (the `coerce` alloca + `bitcast`
    lowering) are deferred and rejected with a dedicated message.
    Misshapen uses (unknown callees, calls in the leaf, non-`i32`
    returns, bare pointers without the triple, extra call sites) are
    rejected with dedicated messages.
14. Ctors/dtors (M2b): exact shapes only —
    `_ZN3AccC2Ev` ctor leaf (no CoreIR params; the CIR def takes single
    `this` with the single-reference triple and the `cxx_ctor` marker,
    `get_member` + `cir.const #cir.int<0>` field-init, void return),
    `_ZN3Acc3addEi` method leaf (`this` + one `i32`, `get_member` + one
    `nsw` add, void return; the store-back is functionalized),
    `_ZNK3Acc3getEv` getter leaf (single `this`, `get_member` read with
    no arithmetic, `i32` return; identity),
    `_ZN3AccD2Ev` trivial-dtor leaf (single `this`, `cxx_dtor` marker,
    empty body, void return; no-op identity), and the `_Z7acc_twoii`
    entry (two by-value `i32`s, `i32` return; a `cleanup` scope
    sequencing 1 ctor + 2 `add` + 1 `get` + 1 dtor call closed by the
    unreachable `cir.trap`).
    Semantics: the accumulator state is a single `i32` word threaded
    functionally (`accCtor` = `0`, `accAdd` = checked add, `accGet` /
    `accDtor` = identity, `accTwo` = init + two adds); the entry
    dispatches to the leaves at the same fuel via `evalProgFunc`, with
    `cleanup` evaluating exactly its scope; errors propagate. The
    struct never crosses the boundary (all params/returns are `i32`).
    The int-only entry needs its oracle fact (like every int-only
    func); leaf defs need none (uniqueness is the attr triple).
    `cir.cleanup` / `cir.trap` are admitted only here (exact call
    multiset + no-EH pins); everywhere else they reject loudly.
    Misshapen uses (missing/extra calls, non-trivial dtor bodies,
    wrapping leaf arithmetic, bare pointers without the triple,
    non-zero ctor init) are rejected with dedicated messages.
15. `new` / `delete` (M2c): exact shape only —
    `_Z11box_throughi` (one by-value `i32`, `i32` return: `new Box{x}`
    (4-byte `!u64i` size const + `cir.call @_Znwm` + bitcast + field
    store) + read (`cir.get_member` `x`) + at most one null-guarded
    `cleanup`-scoped sized `cir.call @_ZdlPvm` (M1d: the 1-`new` /
    0-`delete` leak spelling validates to the same body; more
    `delete`s than `new`s is double-`delete`)).
    Semantics: the box is a single `i32` value plus an affine `freed`
    token threaded functionally (`boxNew` never fails, `boxGet` reads
    the value, `boxFree` consumes the token; double-`delete` /
    use-after-`delete` are `AssertFail`); the entry is total
    (`boxThrough` = identity). The box never crosses the boundary
    (param/return are `i32`). The int-only entry needs its oracle
    fact (like every int-only func). The null guard (`cir.cmp ne` vs
    `#cir.ptr<null>` + `cir.if`) is dead (`_Znwm` returns `nonnull`)
    and erased, as is the `cleanup` scope; the gate pins the guard,
    the size const, and the call multiset instead. `cir.cleanup` is
    admitted here (exact 1 + 1 multiset + guard + no-EH pins) and in
    M2b; `cir.trap` only in M2b; everywhere else both reject loudly.
    Misshapen uses (missing `new`, unguarded `delete`, double-
    `delete`, wrong size const) are rejected with dedicated messages.
16. Overloads + namespaces (N4a): mangling-scheme match, not an
    admit-list — the gate pins arity/types and is name-agnostic
    (`isAdd3Shape` / `isOverloadCallerShape` never inspect the
    spelling):
    `_Z3addii` 2-`i32` leaf (body-identical to `add`: two `i32`,
    `cir.add nsw`, `i32` return; renamed-leaf proofs reuse
    `evalFuncFuel_addAt` / `memEvalFuncFuel_addAt`),
    `_Z3addiii` 3-`i32` leaf (three `i32`, two threaded `nsw` adds
    via an explicit `let_` temp, `i32` return),
    `_Z7use_addii` entry (two `i32`, exactly one call site to the
    2-`i32` overload, `i32` return),
    `_ZN2ns3addEii` namespaced leaf (body-identical to `add` under
    the nested-name scheme) and `_Z10use_ns_addii` entry (two
    `i32`, exactly one call site to the namespaced leaf, `i32`
    return).
    Semantics: `add3` threads two `checkedAddI32` binds (ok/err
    lemmas `add3Fwd_ok/err`); entries dispatch to their leaf at the
    same fuel via `evalProgFunc` (`useAddFwd_is_call` /
    `useNsAddFwd_is_call`); errors propagate. Int-only leaves and
    entries need explicit oracle facts (pure, so the `unknown`
    verdict is unchecked — but the wiring entry is still required).
    Misshapen uses (calls to unknown mangled callees, wrong-arity
    calls into known leaves, double calls, local arithmetic beside
    the call) are rejected with dedicated messages
    (`callsOverloadWrongShape`).
17. Move + RAII (N4b): exact shapes only —
    `_Z8move_intii` (trivial move: `std::move` on `int` erases to a
    copy, body-identical to `add`; the source stays live),
    `_ZN3AccC2EOS_` move-ctor leaf (two single-reference params,
    `cxx_ctor<…, move>` marker, `get_member` + `cir.const 0`
    source-zeroing store, void return; destination takes the source
    word, destination storage never read),
    `_Z8move_accii` entry (two `i32`, nested `cleanup` scopes closed
    by `cir.trap`, exact call multiset 1 default ctor + 1 move ctor
    + 2 `add` + 1 `get` + 2 dtors; the move-ctor `o.s = 0` store is
    threaded as an `assign`, so post-move reads see the zeroed word
    and no textual no-read pin is needed),
    `_Z11scope_earlyii` entry (two `i32`, `cleanup`/`trap` scope,
    exact call multiset 1 ctor + 2 `add` + 2 `get` + 1 dtor, one
    `cir.cmp eq` + `cir.if` early return; both scope-exit dtors are
    no-ops so both returns are direct).
    Semantics: `accMoveCtor` is the source word; `moveAcc` threads
    ctor-init + two checked adds with the zeroing `assign`;
    `scopeEarly` takes the early `get` on `a == b` else the second
    checked add + `get`; errors propagate. `ueq` is
    width-polymorphic bit equality (`cir.cmp eq` is signedness-blind;
    mixed widths are still `AssertFail`). The int-only entries need
    explicit oracle facts; the move-ctor leaf validates under a
    synthetic fact (single-reference params). Misshapen uses (wrong
    call multisets, `cir.cmp` other than `eq`, `if` outside the
    exact early-return shape, move-assign `aSEOS_`, copy
    ctor/assign) are rejected with dedicated messages.
18. Templates, monomorphized (N4c): no generic reasoning — each
    instantiation is its own shape, mirroring the `Vec32`/`Vec64`
    precedent:
    `_Z4taddIiET_S0_S0_` (32-bit `tadd` monomorph: two `i32`,
    `cir.add nsw`, `i32` return; body-identical to `add`, so zero
    gate change — the gate is name-agnostic),
    `_Z4taddIlET_S0_S0_` (64-bit monomorph: two `i64`, `cir.add nsw`,
    `i64` return; body-identical to `add64`),
    `_Z10use_tadd32ii` entry (two `i32`, exactly one call site to the
    32-bit monomorph, `i32` return),
    `_Z10use_tadd64ll` entry (two `i64`, exactly one call site to the
    64-bit monomorph, `i64` return).
    Explicit instantiation definitions keep the monomorphs as (weak)
    symbols; implicit-only instantiation inlines away at `-O1` and the
    native diff driver could not call the leaves directly. The
    `weak_odr` linkage parses like `linkonce_odr` (linkage never
    gates). Int-only leaves and entries need explicit oracle facts.
    Misshapen uses (wrong-arity calls into known monomorphs, double
    calls, local arithmetic beside the call, 64-bit monomorph called
    at 32-bit width) are rejected with dedicated messages
    (`callsTemplateWrongShape`).
19. `std::array<int, 4>` reads (N4d-i): each monomorph is its own
    shape (the N4c precedent); the depth-2 call chain
    (`array_sum` → `operator[]` → `_S_ref`) functionalizes with one
    fused edge (the M2b leaf-fusion precedent):
    `_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim` unchecked-index
    leaf (single `const&` to the raw 4-word `i32` array with the
    single-reference triple, `u64` index, pointer-to-`i32` return,
    one `cir.get_element`),
    `_ZNKSt5arrayIiLm4EEixEm` entry (single `const&` to the array
    object with the single-reference triple, `u64` index,
    pointer-to-`i32` return, one `_M_elems` `cir.get_member` +
    exactly one call site to the `_S_ref` leaf; the projection +
    call fuse into the `idxi` read),
    `_Z9array_sumRKSt5arrayIiLm4EE` entry (single `const&` with the
    single-reference triple, `i32` return, exactly four call sites
    to `operator[]` at const `u64` indices 0–3 functionalized as
    `let_`-bound words, three threaded `nsw` adds).
    Semantics: `arrayRef`/`arrayAt` read the word at a live `u64`
    index (`OOB` off the end — unchecked indexing is UB, so the
    model reports it); `arraySum` threads three `checkedAddI32`
    (ok needs all three certs, each-site error propagates).
    `idxi` is the `i32`-flavored bounded index (`cir.get_element`
    with a `u64` index over an `arr32` word list, mirroring `idx`).
    All three validate under synthetic facts (single-reference
    params). Misshapen uses (double calls into `_S_ref`, extra
    indexing ops beside the call, wrong-arity calls into
    `operator[]`, wrong site counts into the entry, bare array
    pointers without the triple) are rejected with dedicated
    messages (`callsArrayWrongShape`, or `alias-reject`).
    Deferred with pins (`tests/lean/GoldenArray.lean`):
    `vector` (operator-`new` + 60-def allocator bloat).
    (`optional` graduated to item 20; only the `value` throw path
    stays deferred. `span` index-sum graduated to item 21 —
    `-std=c++20` scoped to `span_*` in `tools/emit-cir.sh`; only
    range-for stays out. `string_view` range-for graduated to
    item 29 — `-std=c++17` scoped to `view_*` in
    `tools/emit-cir.sh`.)
20. `std::optional<int32_t>` guarded deref (N4d-ii): the depth-3
    call chain (`opt_deref` → `operator*` → impl `_M_get` →
    payload `_M_get`) functionalizes with fused edges (the N4d-i
    fusion precedent):
    `_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv`
    engaged-bit leaf (single `const&` to the base-impl object with
    the single-reference triple, `bool` return, the `derived [0]` +
    `get_member [0]` (`_M_payload`) + `base [0]` + `get_member [1]`
    (`_M_engaged`) projection chain),
    `_ZNKSt22_Optional_payload_baseIiE6_M_getEv` leaf (single
    `const&` to the payload-base object with the single-reference
    triple, pointer-to-`i32` return, the `get_member [0]`
    (`_M_payload`) + `get_member [1]` (`_M_value`) projection pair),
    `_ZNKSt8optionalIiE9has_valueEv` entry (single `const&` to the
    optional object with the single-reference triple, `bool`
    return, exactly one call site to the `_M_is_engaged` leaf; the
    `base_class_addr [0]` projection + call fuse into the `optHas`
    read),
    `_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv`
    entry (single `const&` to the base-impl object with the
    single-reference triple, pointer-to-`i32` return, exactly one
    call site — the live payload-`_M_get` call; upstream folds the
    disabled-`__glibcxx_assert` to an empty `do`-`while(#false)`
    skeleton and drops the `_M_is_engaged` call — no `cir.ternary`,
    no `cir.if`, no `cir.unreachable`, the `cir.do`/`cir.condition`
    shell and single `#false` const remain — dropped downstream
    and pinned by the gate, so a live-assert variant rejects
    loudly),
    `_ZNKRSt8optionalIiEdeEv` leaf (single `const&` to the optional
    object with the single-reference triple, pointer-to-`i32`
    return, exactly one call site to impl `_M_get`; two call edges
    + the caller-side load fuse into the `optGet` read),
    `_Z9opt_derefRKSt8optionalIiE` entry (single `const&` with the
    single-reference triple, `i32` return, exactly two call sites
    — `has_value` for the guard, `operator*` for the word — the
    one-sided `cir.if` with the deref inside, the live `-1`
    sentinel const plus the stray dead `1` const, dropped
    downstream).
    Semantics: `optHas` reads the engaged bit; `optGet` reads the
    payload word on engaged and reports `AssertFail` on
    disengaged (the `unreachable` assert made loud — the payload
    word of a disengaged optional is unobservable when guarded);
    `optDeref` returns the word on engaged and the `-1` sentinel
    on disengaged. `optVal : Option (BitVec 32)` is the value
    model; memory binds the 2-word `[payload, engaged-as-1/0]`
    block at entry (reads only). `base`/`derived_class_addr` at
    `[0]` erase. All six validate under synthetic facts
    (single-reference params). Misshapen uses (double calls into
    payload `_M_get`, live-assert impl variants, wrong-arity calls
    into `has_value`, bare optional pointers without the triple)
    are rejected with dedicated messages
    (`callsOptWrongShape`, or `alias-reject`).
    O1/O2 extends this item: the checked `.value()` leaf
    (`_ZNKRSt8optionalIiE5valueEv` — the internal engaged check
    kept explicit, disengaged falls through to the `noreturn`
    `__throw_bad_optional_access` call plus `cir.trap`, no EH ops;
    modeled `.if_` + `.fail`, i.e. `AssertFail` on disengaged),
    the unconditional-abort throw helper (`.fail`, `void`), and
    the 2-site `opt_val_guarded` entry (`has_value` + `.value()` +
    one-sided `cir.if` + `-1` sentinel). The throw helper validates
    under one explicit `unknown` fact (parameterless). Unguarded
    `.value()` calls reject with the dedicated no-guard message.
    Still deferred: general exception semantics (`cir.try`).
21. `std::span<const int32_t>` index-sum (N4d-iii): the depth-2
    call chain (`span_sum` → `size` → `_M_extent` →
    the `_M_extent_value` load; `span_sum` → `operator[]` → the live
    `size` call in the dead assert arm) functionalizes with fused
    edges (the N4d-ii fusion precedent), captured with `-std=c++20`
    scoped to `span_*` in `tools/emit-cir.sh`:
    `_ZNKSt8__detail16__extent_storageILm18446744073709551615EE9_M_extentEv`
    extent leaf (single `const&` to the extent-storage object with
    the single-reference triple, `u64` return, the single
    `get_member [0]` (`_M_extent_value`) projection with the value
    load, no calls, no control flow),
    `_ZNKSt4spanIKiLm18446744073709551615EE4sizeEv` entry (single
    `const&` to the span object with the single-reference triple,
    `u64` return, exactly one call site to the `_M_extent` leaf;
    the `get_member [1]` (`_M_extent`) projection + call fuse into
    the `spanLen` read),
    `_ZNKSt4spanIKiLm18446744073709551615EEixEm` leaf (the span
    `const&` with the single-reference triple plus the `u64` index,
    pointer-to-`i32` return, no call sites — upstream folds the
    disabled assert to an empty `do`-`while(#false)` skeleton and
    drops the `size()` call — with that skeleton pinned exactly:
    no `cir.ternary`, no `cir.cmp`, no `cir.not`, no `cir.if`, no
    `cir.unreachable`; the `cir.do`/`cir.condition` shell and the
    single `#false` const remain; a variant with the assert
    enabled, or without the shell, rejects loudly; the live tail —
    `get_member [0]` (`_M_ptr`) + `ptr_stride` + both loads —
    fuses into the `spanAt` read),
    `_Z8span_sumSt4spanIKiLm18446744073709551615EE` entry (the span
    **by value** — no pointer, no aliasing question on the object
    itself — `i32` return, exactly two call sites: `size` in `cond`,
    `operator[]` in `body`; the single `cir.for` with the `lt`
    comparison, the `u64` increment, and the one `nsw` accumulation
    add; three `cir.const` — the two live `0` inits plus one stray
    dead `i32` `0`, the clang init quirk, dropped downstream).
    Semantics: `spanVal : List (BitVec 32)` is the reified viewed
    words (`sharedBorrow` snapshot, the S1 `sum_array` precedent);
    `spanLen` reads the length, `spanAt` the word at a live `u64`
    index (`OOB` off the end — unchecked indexing is UB, so the
    model reports it); `spanSum` is the checked-add fold from `0`
    over the words (loud err-propagation); memory binds the
    `[len-as-u64] ++ words` block (word0 extent, words 1+i
    elements). The entry validates under ONE explicit oracle fact
    (by value, so no synthetic-fact triple — the M2b int-only-entry
    precedent). Misshapen uses (double calls into `size`,
    live-assert `operator[]` variants, wrong-arity calls into
    `size`, bare span pointers without the triple) are rejected
    with dedicated messages (`callsSpanWrongShape`, or
    `alias-reject`).
    Containment result: index-based `size()`/`operator[]` is IN;
    the range-for form is OUT (it lowers to `begin`/`end`
    iterator calls plus pointer-chasing, outside the admitted call
    shapes — pinned in `tests/lean/GoldenSpan.lean`).
    Still deferred: `vector` growth (N4d-iv-b). (`string_view`
    range-for graduated to item 29: same lowering, but the view
    monomorph admits exactly the `begin`/`end` + chase-loop shape;
    span range-for stays OUT.)
22. `std::vector<int32_t>` reads (N4d-iv-a): the depth-2 call
    chain (`vec_read_sum` → `size` → the `_M_finish` / `_M_start`
    loads + `ptr_diff` + `cast`; `vec_read_sum` → `operator[]` →
    the `_M_start` load + `ptr_stride`) functionalizes with fused
    edges (the N4d-iii fusion precedent, one level deeper: the
    corpus entry takes the vector by `const&`, so no ctor/dtor/push
    defs reach the gate):
    `_ZNKSt6vectorIiSaIiEE4sizeEv` leaf (single `const&` to the
    vector object with the single-reference triple, `u64` return,
    no calls at all, the double `_M_impl` projection pair
    (`_M_finish` + `_M_start` loads) with exactly one `ptr_diff`
    and one integral `s64 → u64` cast, no control flow),
    `_ZNKSt6vectorIiSaIiEEixEm` leaf (the vector `const&` with the
    single-reference triple plus the `u64` index, pointer-to-`i32`
    return, no calls at all — no assert skeleton, unchecked
    indexing is UB so the model reports `OOB` — the pure
    projection chain `base [0]` + `get_member [0]` (`_M_impl`) +
    `base [0]` + `get_member [0]` (`_M_start`) + both loads + one
    `ptr_stride`; any const/cmp/branch beside the chain rejects),
    `_Z12vec_read_sumRKSt6vectorIiSaIiEE` entry (single `const&`
    with the single-reference triple — unlike span's by-value entry,
    the vector cannot pass by value without a copy ctor, so the
    triple carries uniqueness like every M2a single-reference
    param — `i32` return, exactly two call sites: `size` in `cond`,
    `operator[]` in `body`; the single `cir.for` with the `lt`
    comparison, the `u64` increment, and the one `nsw` accumulation
    add; three `cir.const` — the two live `0` inits plus one stray
    dead `i32` `0`, the clang init quirk, dropped downstream).
    Semantics: `stdVecVal : List (BitVec 32)` is the reified element
    words (`sharedBorrow` snapshot over the heap triple — the
    `_M_start` load path fuses into the read, so the triple itself
    never materializes; reads only); `stdVecLen` reads the length,
    `stdVecAt` the word at a live `u64` index (`OOB` off the end);
    `stdVecReadSum` is the checked-add fold from `0` (loud
    err-propagation); memory binds the `[(len)] ++ words` block.
    All three validate under synthetic facts (single-reference
    params). Misshapen uses (double calls into `size`, two
    `operator[]` calls with no `size`, wrong-arity calls into
    `size`, bare vector pointers without the triple) are rejected
    with dedicated messages (`callsStdVecWrongShape`, or
    `alias-reject`).
    Containment result: reads are IN; growth (`push_back` →
    reallocation) graduated in 23–27, `reserve`/`insert`/`erase`
    in 30–32 (see below); `at()` stays OUT with a deferral pin.
23. `std::vector<int32_t>` growth leaves (N4d-iv-b1): the 21
    call-free leaf bodies of the `vec_push_sum` frontier (53
    defined defs; multi-call composition graduated in 24–27:
    `_M_realloc_insert`, `emplace_back`, `push_back`, entry):
    default ctor (empty owned
    triple), erased no-ops (allocator ctors/dtors, destroy range /
    element, allocator projection — all answer zero), dtor (frees
    iff `cap > 0`, else passthrough), `max_size` chain (the
    `S64_MAX / 4` difference bound), `max`/`min`, `check_len`
    (fail past `max_size - size`, saturate on wrap, else the grown
    length), `begin`/`end`/`back` (0 / length / length − 1),
    iterator identities and differences (wrapping `usub`,
    bit-exact `s64diff`), `_M_allocate` (zeroed storage, loud past
    `max_size`), `_M_deallocate` + guard (consume, guarded by the
    word count), `construct` (placement store), `_S_relocate`
    (the `memmove` copy loop over `stdVecBlitFold`).
    Semantics: the owned-mutable triple `(buf, len, cap)` —
    iterators erase to `u64`, null iff `cap == 0`, `construct` is a
    placement store, `destroy` is a no-op, over-max is a loud
    `AssertFail`; memory binds the
    `[len-as-u32, cap-as-u32] ++ words` block with header-shifted
    (`+2`) loads/stores. Header-reading leaves (`end`, `back`,
    dtor, deallocate-guard, `check_len`) carry an `hlive` gate:
    a use-after-free header read is the one silent
    value/memory divergence, so those transfer theorems take
    liveness as a side condition. Relocation drops the
    `result + count` return (b2 recomputes it). All validate
    under per-def `.noalias` facts (erased `int*`/`s8*`/`void*`
    params need no uniqueness inside pinned shapes).
    Containment result: growth leaves are IN; multi-call growth
    composition is IN (N4d-iv-b2: all four composers graduated
    in 24–27).
    Still deferred: `at()`.
    (N7b/c/d: `reserve`/`insert`/`erase` graduated in 30–32.)
24. `std::vector<int32_t>` growth composition (N4d-iv-b2,
    `_M_realloc_insert`): the 16-site corpus def over the
    frozen b1 leaves (`check_len` → `begin` → `mi` → `allocate` →
    `construct`-at-`k` → two `_S_relocate`s → the cap-counted
    `_M_deallocate` guard, returning the reallocated triple with
    the bumped length). Prog-based composition over the shared
    `vecGrowProg` (no inlining): the value model threads the
    owned-mutable triple, the const-folded `cir.if #true` arm is
    live, the dead destroy/deallocate `cir.if #false` arm is pinned
    never-executed, the erased `u64` iterator param carries the
    offset. Memory and layout thread through unchanged (every
    call runs on its own entry block); the only memory
    obligations are the two header loads (`hlive`-gated).
    Containment result: `_M_realloc_insert`, `emplace_back`,
    `push_back`, and entry are IN (24–27).
25. `std::vector<int32_t>` `emplace_back` (N4d-iv-b2): the
    len/cap-guarded dispatch over the frozen b1 leaves and the
    shared `vecGrowProg` (no inlining) — fast `construct`-at-`len`
    when `len ≠ cap`, slow `_M_realloc_insert`-at-`len` otherwise
    (composer-calls-composer via additive `.callProg`, fuel-1).
    The guard fuses the `len`/`cap` loads; the `__args` pack fuses
    to the direct `x`; `back()` + `__retval` fuse away (the C++
    reference functionalizes as triple threading). Fuel `F=F'+1`
    with `len+2 ≤ F`, closed under `cap < 2^64` + `len < buf.length`.
    Containment result: `emplace_back`, `push_back`, and entry
    are IN (25–27).
26. `std::vector<int32_t>` `push_back` (N4d-iv-b2): the 8-site
    forwarder over the proved `emplace_back` composer — the
    `this` / `__x` spill+reload fuses to the direct `(t, x)` params,
    the single `emplace_back` call (reference result discarded
    before the void return) is a `callProg` at depth `fuel - 1`,
    and the C++ `void` functionalizes as triple threading. Fuel
    `len + 3 ≤ F` (one more `callProg` depth than `emplace_back`).
    Containment result: `push_back` and entry are IN (26–27).
27. `vec_push_sum` entry (N4d-iv-b2): the closed 17-site script
    over the proved composers — default ctor, three `push_back`
    (single-`callProg` each at depth `fuel - 1`), three non-const
    `operator[]` reads, two checked `add`s, the
    `cleanup`-normal destructor, `return` of the sum. The
    `ref.tmp` spill+reload fuses to direct `c0`/`c1`/`c2` lets,
    the `cleanup` wrapper fuses away (`cir.trap` unmodeled,
    pinned unreachable), `__retval` fuses to the direct return.
    Fuel is closed (`6 ≤ F`); memory and layout thread through
    unchanged (every call runs on its own entry block, footprints
    stay `emptyMem`/`[]`). Evaluates to `1 + 2 + 3 = 6`.
    Containment result: the full 53-def `vec_push_sum` frontier
    is IN — N4d-iv-b2 (`vector` growth composition) is complete.
28. Signed negation + division (N6a): exact shapes only —
    `neg` (one by-value `i32`, `cir.minus nsw`, `i32` return;
    `INT_MIN` overflows loud via `checkedNegI32`) and `sdiv`
    (two by-value `i32`s, `cir.div` on `!s32i`, `i32` return;
    zero divisor is `DivZero`, `INT_MIN / -1` is `Overflow` via
    `checkedDivI32`). Single-op exactness: every arithmetic leaf
    gate (`add`/`incr`/`add64`/`addu64`/`neg`/`sdiv` and the K1
    `u32` bitwise leaves below) requires `arithOpCount == 1`, so
    multi-op functions (e.g. `(a + b) + (a * b)`, previously
    silently validated to a single-op body) reject instead.
    Unsigned div/rem, sub, mul stay out, and shift/bitwise
    spellings outside the K1 leaves stay out (dedicated
    rejections via the arithmetic catalog, which runs after every
    admission so no exemptions are needed; the `intClass`
    uniformity guard keeps width-mixed signatures on their
    existing routing, and `nsw`-less `cir.minus` stays out to
    protect the `vec_push_sum` iterator helper).
28b. `u32` bitwise leaves (K1, the crypto op mix): `xor_u32` /
    `and_u32` / `or_u32` (two by-value `u32`s, `cir.xor` /
    `cir.and` / `cir.or`, total — no UB in C) and `shl_u32` /
    `shr_u32` (`cir.shift(left/right, …)`, amounts ≥ 32 are `OOB`
    via `checkedShiftU32`, the N6 shift-UB discipline). The
    rotate-left composite (`rotl_u32`: shift + sub + shift + or)
    is four ops, so single-op exactness rejects it — the quarter
    round will compose the shifts explicitly. Pinned by the K1
    `DiffArith` legs (Lean-Lean + native binaries, `OOB`
    amounts Lean-Lean only) + the `rotl` reject row.
28c. Bounded buffer-xor kernel (K2, first crypto buffer entry):
    `xor_n` (`__restrict__` out + two `__restrict__` u32 readers +
    `u64` length, void return, single bounded `cir.for`
    (`i in [0,n)`), one `cir.xor` + one word-store per iteration,
    stores only to `out[i]`). Admission is the single-`&mut`
    containment: one writer + `noalias`-verdict readers over the
    exact op-count shape (`isXorNShape`: 1 `for` / 1 `xor` /
    3 `ptr_stride` / 1 `cmp` / 1 `inc` / 2 `cast` / 5 `alloca` /
    2 align-4 loads / 1 align-4 store / 3 `llvm.noalias`, no calls),
    so no oracle change was needed — but the verdict check still
    demands the explicit `noalias` verdict (attrs are claims, the
    verdict confirms) and the 2+-pointer pair check exempts only
    the exact shape. The `Func` carries `mutBorrow` out +
    `sharedBorrow` readers; the forward is the `xorNList` prefix
    fold (`OOB` past any buffer); the rendered forward is the
    first buffer-result shape (tag-erased to a word list). Pinned
    by the `GoldenXorN` pipeline-vs-golden row + 5 containment
    rejections (inconclusive verdict, missing `__restrict__`,
    double xor, 3-param arity, `u32` length — all dedicated
    `alias-reject` codes) and the `DiffXorN` legs (eval-vs-forward
    agreement, native on in-range trials incl. garbage-out
    overwrite and partial prefixes, Lean-Lean `OOB` + past-`u32`
    lengths).
28d. Quarter-round fold (K3, pure spec — no corpus, no admission):
    a 4-writer QR leaf could never pass the 2+-pointer pair
    check, so the quarter round is only ever inlined (K4 inlines
    it into the block function) and K3 pins the fold K4 verifies
    against. `rotlU32` composes the shifts explicitly (rotl stays
    unadmitted — the `rotl_u32` reject row) grounded in the
    verified K1 shift leaves (`rotlU32_shl` / `rotlU32_shr`
    ok-projections at the fixed amounts 16/12/8/7); `qrStep` is
    the RFC 8439 §2.1 four-line macro over wrapping `+`
    (total — unsigned wrap is well-defined in C); `qrAt` applies
    it to a state vector (length preserved, outside words
    untouched). The §2.1.1 vector is pinned by computation in the
    library (`qrStep_kat`, plus the zero round and the `qrAt`
    composition check) and by the `DiffQr` KAT leg (fold vs the
    test-only native QR in `tests/diff/driver_qr.c`, which is
    scaffolding — never corpus — plus fuzz trials).
28e. ChaCha20 block kernel (K4, single-`&mut` state containment):
    `chacha20_block` (one `__restrict__` u32 state buffer, void
    return, three `cir.for` — init copy, 10 double-rounds of 8
    inlined quarter rounds, add-back — no calls). Admission is the
    same single-`&mut` containment as K2, widened to a whole-state
    writer: one writer + `noalias`-verdict over the exact op-count
    shape (`isChachaBlockShape`: 3 `for` / 33 `add` / 32 `sub` /
    32 `xor` / 64 `shift` / 32 `or` / 207 loads / 105 stores, no
    calls/branches), so no oracle change was needed — but the
    verdict check still demands the explicit `noalias` verdict
    (attrs are claims, the verdict confirms) and the local arrays
    are abstracted as whole-list `let_` copies (never address-taken).
    The `Func` threads one 16-word state list through
    `roundWhile` + `addWhile`; the forward is `chachaBlockFwd`
    over the K3 `qrAt` fold (`OOB` on short states); the RFC 8439
    §2.3.2 vector is pinned by computation in the `DiffChacha`
    KAT leg (forward agrees with the RFC keystream words, native
    agrees with both). Pinned by the `GoldenChacha`
    pipeline-vs-golden row + 3 containment rejections
    (inconclusive verdict, missing `__restrict__`, 2-param arity
    — all dedicated `alias-reject` codes) and the `DiffChacha`
    legs (eval-vs-forward agreement on every trial, native on
    16-word states incl. all-zero, Lean-Lean `OOB` on short
    states, 16-word-prefix agreement on long states, 1000 fuzz
    trials).
28f. SHA-256 compress kernel (K5, single-`&mut` state containment):
    `sha256_compress` (one `__restrict__` u32 state buffer, 24
    words: 8 digest + 16 block, void return, five `cir.for` —
    block-init, schedule, work-init, 64 compress rounds,
    add-back — no calls). Admission is the same single-`&mut`
    containment as K2/K4, widened to a digest+block writer: one
    writer + `noalias`-verdict over the exact op-count shape
    (`isSha256Shape`: 5 `for` / 11 `alloca` / 85 loads /
    26 stores / 12 `add` / 22 `sub` / 12 `xor` / 22 `shift` /
    10 `or` / 4 `and` (Ch/Maj are K1 `and_u32` leaves — unlike
    the ChaCha gate this shape allows `cir.and`) / 5 `cmp` /
    5 `condition` / 10 `cast` / 3 `ptr_stride` / 5 `inc` /
    one `cir.const_array` (the folded K-table init), no
    calls/branches), so no oracle change was needed — but the
    verdict check still demands the explicit `noalias` verdict
    (attrs are claims, the verdict confirms) and the work
    buffers are abstracted as whole-list `let_` copies (never
    address-taken). The `Func` threads one 24-word state list
    through `initWhile` + `schedWhile` + `vinitWhile` +
    `compressWhile` + `shaAddWhile`; the forward is
    `sha256CompressFwd` over the K5b fold (`OOB` on short
    states); the FIPS 180-4 §8.1.1 "abc" vector is pinned by
    computation in the `DiffSha` KAT leg (forward agrees with
    the digest words, native agrees with both). Pinned by the
    `GoldenSha` pipeline-vs-golden row + 3 containment
    rejections (inconclusive verdict, missing `__restrict__`,
    2-param arity — all dedicated `alias-reject` codes) and
    the `DiffSha` legs (eval-vs-forward agreement on every
    trial, native on 24-word states incl. all-zero, Lean-Lean
    `OOB` on short states, 24-word-prefix agreement on long
    states, 1000 fuzz trials).
28g. Two-reader admission (N2d, the N2a gate wiring): `sum_two`
    (two `const __restrict__` u32 readers + `size_t` length, `s +=
    a[i] + b[i]`, wrapping). Admission is the N2a read-only-sharing
    discipline as a text gate: `isSumTwoShape` (two `noalias`
    pointers + length, `u32` return, one `cir.for`, two
    `cir.ptr_stride`, exactly two plain `cir.add`, no `nsw`, no
    calls/branches), the pair-check exemption for the exact shape,
    and `derivedNoalias` as the second admitted two-pointer case
    (two reader blocks, disjoint by construction). The verdict
    gate still demands the explicit `noalias` verdict (attrs are
    claims, the verdict confirms); missing-`restrict`, `nsw`-add,
    and single-add variants keep dedicated `alias-reject` codes.
    Readers never write, so aliasing (`a == b`) is value-sound
    (`twoShared_alias_sound`, exercised by an aliased-readers fuzz
    leg). `OOB` fires past either array.
28h. Checked read (N4d-iv-c, over the N4d-iv-a leaves):
    `vec_at_one` (`const vector<int>&` in, `i32` out, `v.at(0)`).
    Admission is three call-free fused Funcs: the `_M_range_check`
    guard leaf (single-ref vector + `u64` index, void body, `ge`
    guard + `if`, exactly `2 × size + 1 × throw` calls, the
    `get_global`/`array_to_ptrdecay` message-materialization pair)
    + the `at()` composer (same params, `i32*` return, exactly
    guard + `operator[]` calls, no throw of its own) + the entry
    (one vector param, `i32` return, one `at()` call, both `0`
    consts). The noreturn `__throw_out_of_range_fmt` arm fuses to
    `fail`/`AssertFail` — deliberately distinct from
    `operator[]`'s catchable `OOB` (the throw aborts; OOB legs
    assert Lean-Lean agreement plus the native-abort leg). The
    message `get_global` is admitted by the exact-text
    `isVecRangeCheckExemptText` `forbiddenOp` exemption (format
    bytes are read-only data consumed by a noreturn abort — no
    readable or writable global state); `lt`-flavor guards,
    throw-less guards, guard-stripped composers, direct-throw
    composers, unchecked entries, and bare vector pointers keep
    dedicated rejections. The verdict is honestly `unknown`
    (single-ref exempt, the `vec_alloc` precedent — attrs are
    claims, here the triple itself).
28i. Checked sum (N4d-iv-d, over the N4d-iv-c read): `vec_at_sum`
    (`const vector<int>&` in, `i32` out, `s += v.at(i)` with
    `nsw` adds). Admission is one fused entry Func: single-ref
    vector param, `i32` return, the `cir.for` index loop over
    exactly one `size` + one `at()` call (one `lt` guard, one
    `inc`, one `nsw` add, three `0` consts, 4 allocas / 9 loads /
    6 stores). Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls — the checked read goes
    through `at()` only. The per-iteration guard fuses to an
    `if_` around the inherited fold body (`callRet` cannot live
    inside loop bodies); the loop bound subsumes the guard, so
    `AssertFail` is dead-but-propagated and the live failure is
    the `nsw` overflow (the forward is the inherited fold).
    Unchecked entries, guard-bypassing entries, unrolled
    multi-`at` entries, and bare vector pointers keep dedicated
    rejections. Verdict honestly `unknown` (single-ref).
28j. Sequential-writer admission (F1, first writer): `alias_reborrow`
    (`int&` in, `void`, `r += 1` then `s += 2` through two loans
    to one address, functionalized value in / updated value out —
    the `incr` precedent with two sequenced checked adds).
    Admission is one fused Func: single single-ref root param,
    `i32` return, `x + 1` let-bound then `t + 2`. Exact shape:
    3 allocas / 6 loads / 5 stores / 2 consts / 2 `nsw` adds, no
    calls / comparisons / branches / loops / scopes, the `1`/`2`
    consts consumed in order, L2-disjoint writer ranges over one
    F0-resolved address (`param0`). The fusion is licensed
    gate-side (both phases hit the same cell, disjoint in time);
    checked-add order is unobservable (uniform `.Overflow`).
    Non-exact sequential writers keep the deferred message;
    overlapping writers, wrapping adds, wrong consts, and bare
    root pointers keep dedicated rejections. Verdict honestly
    `unknown` (single-ref, no oracle facts — the M2a triple
    precedent).
28k. Disjoint writer-pair admission (G2, first multi-output):
    `wr_pair` (`int32_t *__restrict__` × 2 in, `IPair` out,
    `*p += 1` and `*q += 2`, functionalized to the updated pair —
    the `incr` precedent doubled with the G1 `pair` carrier).
    Admission is one fused Func: two mutBorrow `i32` params,
    `struct "IPair"` return, `p + 1` and `q + 2` let-bound then
    `pair` return. Exact shape: 2 allocas / 6 loads / 4 stores /
    2 consts / 2 `nsw` adds, no calls / comparisons / loops /
    branches / scopes, plus the in-order dataflow pin (each add
    feeds its in-order store into its in-order param cell from
    that same cell — rejects same-cell, swapped, and cross-read
    shapes with identical op counts). Disjoint writes commute, so
    no L2 sequencing license is needed (unlike 28j); the license
    is the dataflow pin plus the explicit `noalias` verdict (attrs
    are claims, the verdict confirms — inconclusive/`mayAlias`
    verdicts, missing-`restrict`, wrapping adds, and wrong consts
    keep dedicated rejections). Aliased callers are caller-UB
    under `noalias`: documented, never fuzzed (unlike the
    value-sound reader aliasing of the two-reader rule).
28l. Branch-writer admission (G2b): `cond_pair`
    (`int32_t *__restrict__` × 2 plus `bool` in, `IPair` out,
    `*p += 1` under `c`, `*q += 2` always — the C-pointer twin of
    the deferred `alias_cond`, made sound by the `noalias`
    verdict). Admission is one fused Func: two mutBorrow `i32`
    params plus an owned `bool`, `struct "IPair"` return,
    `c ? p + 1 : p` let-bound by the lazy `tif`, then `q + 2`
    let-bound, then `pair` return. Exact shape: `void`, 3 allocas
    (three arg inits) / 7 loads / 5 stores / 2 consts / 2 `nsw`
    adds, one scope-wrapped `cir.if`, no calls / comparisons /
    loops / switches / strides / members, plus the G2 dataflow
    pin extended with branch placement (first run strictly
    inside the `if` region into `arg0`'s cell, second run
    outside into `arg1`'s cell, condition reading the `bool`
    slot — rejects unbranched, fully-conditional, wrong-cell,
    same-cell, swapped, and cross-read shapes). The `tif`
    masks the first add (and its overflow) when `c = false`.
    Same verdict discipline as 28k (inconclusive/`mayAlias`
    verdicts, missing-`restrict`, wrapping adds, wrong consts
    keep dedicated rejections; aliased callers are caller-UB,
    never fuzzed).
28m. Unknown-verdict branch-writer admission (G3): `alias_cond`
    (`int &` × 2 plus `bool` in, `void` out, `*p += 1` under
    `c`, `*q += 2` always — the C++-reference twin of 28l,
    sound under any verdict by proof-side case split instead
    of a `noalias` claim). Admission is an open-contract
    `Func`: two `pinnedCell` `i32` params (S2 opt-in pinning
    allocates one live word each) plus an owned `bool`,
    `void` return modeled as a zero word, body `if c`
    (`mstore p`) `skip` then `mstore q` then return (S1
    `mstore` / S3 `mload` through the pins, re-reading `q`
    after the branch store). Exact shape: `void`,
    triple-bearing params, 3 allocas / 5 loads (C++ refs fuse
    the deref chain) / 5 stores / 2 consts / 2 `nsw` adds, one
    scope-wrapped `cir.if`, plus the shared dataflow pin and
    branch placement (rejects unbranched, fully-conditional,
    wrong-cell, same-cell shapes). No pure translation is
    sound (G2); the rendered `_spec` takes a caller-supplied
    `aliased` flag — taken branch runs the second add on the
    stored value with second-store-wins, masked leg reads the
    shared cell, both words read back the stored result.
    Dedicated rejections: missing triple (rule 1), wrapping
    adds, triple-less shapes; triple-param near-misses fall to
    the generic fragment tail (`oracleParams` excludes the
    triple, so the verdict gate never sees them).
28n. Binary search over `const vector<int>&` (V1, over the N4d-iv-c
    read): `vec_binary_search` (`const vector<int>&` + `int` in,
    `u64` out). Admission is one fused entry Func: single-ref
    vector + `i32` target params, `u64` return, the `cir.while`
    half-open `[lo, hi)` loop over exactly two `size` + one
    `at()` call (two `lt` guards — loop + go-left — one `eq`
    guard for hit, safe-midpoint `sub` + `shift(right` + `add`,
    second `add` for `mid + 1`, two returns — hit `mid` + miss
    `size()`, 7 allocas / 19 loads / 10 stores). The safe
    midpoint needs the u64 `bshr` evaluator arm plus the `slt`
    ctor for the `i32` element comparison (V1a). Encapsulation
    pins: no direct `operator[]` / `_M_range_check` / throw
    calls — the element read goes through `at()` only.
    `for`-loop sums, `operator[]`-direct entries, self-recursive
    entries, and bare vector pointers keep dedicated rejections.
    Sortedness is caller debt; the miss convention is `len`
    (`find_eq` house style). Verdict honestly `unknown`
    (single-ref).
28o. Brute-force two-sum over `const vector<int>&` (V2, over the
    N4d-iv-c read): `vec_two_sum` (`const vector<int>&` + `int` in,
    `IPair` out). Admission is one fused entry Func: single-ref
    vector + `i32` target params, `IPair` return, two nested
    `cir.while` loops (outer `i`, inner `j`) over exactly one
    `size` + two `at()` calls (two `lt` guards — outer + inner —
    one `eq` guard for hit, one `if`, three plain `u64` index
    `add`s + one `nsw` `i32` element `add`, four integral `cast`s
    for the explicit `(int)` narrowings, four `get_member`s for
    pair construction, two returns — hit pair + miss `(n, n)` pair,
    6 allocas / 21 loads / 11 stores). The explicit narrowings need
    the `.i32ofU64` evaluator ctor (V2a). Encapsulation pins: no
    direct `operator[]` / `_M_range_check` / throw calls — both
    element reads go through `at()` only. `for`-loop sums,
    single-`while` searches, `operator[]`-direct entries,
    self-recursive entries, and bare vector pointers keep dedicated
    rejections. Sortedness is irrelevant (brute force); the miss
    convention is the narrowed `(n, n)` (`find_eq` house style
    generalized to pairs). Overflowing element sums are loud
    (`Overflow`, Lean-Lean only in fuzz). Verdict honestly
    `unknown` (single-ref).
28p. Checked `at()` store through `vector<int>&` (W, over the
    N4d-iv-c read): `vec_at_set` (mutable-borrow vector + `u64`
    index + `i32` value in, `void` out). Admission is one fused
    entry Func: single-ref vector + `u64` index + `i32` value
    params, vector-words return, exactly one call (non-const
    `at()`), the store through its result, no guards/loops of its
    own (3 allocas / 3 loads / 4 stores / 1 void return). The store
    is the new `CStmt.vecSet`: borrowed `stdVecVal` in-env
    `List.set` (loud `OOB`, mirroring `arrSet`; `vgrowSet` stays
    owned-triple-only). The non-const leaves (`_ZN…2atEm` /
    `_ZN…ixEm`) share the const fusion verbatim: the mutable
    `operator[]` passes the existing index shape, the mutable
    `at()` has its own gate over the mutable index name and emits
    the shared guarded read (the dereferenced value is the same
    checked read; the write capability lives at the entry only).
    Encapsulation pins: no direct `operator[]` / `_M_range_check`
    / throw calls. Miss aborts loudly (`AssertFail`, native
    exit 4). Verdict honestly `unknown` (single-ref).
28q. Out-of-place two-pointer merge over `vector<int>` (M,
    merge-sort kernel): `vec_merge_into` (two `sharedBorrow` vectors
    + one single-reference vector in, `void` out, updated words
    returned by `var` — the `xor_n` out-param idiom). Admission is
    one fused entry Func: three `cir.while` loops (main two-pointer
    loop with a short-circuit `&&` guard + two drains), 14 calls (6
    const `at()` + 4 `size` + 4 non-const `at()`), one
    `cir.ternary` (first shape requiring it — all other shapes
    exclude it), five `lt` compares, one `cir.if` (6 allocas / 41
    loads / 17 stores / 1 void return). Every read goes through
    the const `at()` guarded read, every write through a
    write-guarded borrowed store (`vecSet` + per-write `k < len`
    check, the W store). The `&&` maps onto the existing pure
    ternary (`tif` — no new connective). Short `out` aborts loudly
    (`AssertFail`, native exit 4). Sortedness is caller debt
    (agreement holds regardless, the V1 precedent). Verdict
    honestly `unknown` (single-ref).
28r. Ranged segment merge + bottom-up merge sort over
    `vector<int>` (C, first calls-in-loops customer): `merge_runs`
    (one `sharedBorrow` vector + one pre-sized `mutBorrow` temp +
    three owned `u64` bounds `lo/mid/hi` in, `void` out) and
    `vec_merge_sort` (two `mutBorrow` vectors in, `void` out, the
    sorted `a` returned by `var` — the `xor_n` out-param idiom).
    Admission is two fused Funcs: the callee runs three `cir.while`
    loops (main two-pointer loop with a short-circuit `&&` guard +
    two drains), 10 calls (6 const `at()` + 4 non-const `at()`),
    one `cir.ternary`, five `lt` compares, one `cir.if` (8 allocas /
    44 loads / 19 stores / 15 consts / 1 void return); the entry
    runs three `cir.while` loops (width-doubling pass loop +
    segment loop + copy-back loop), 4 calls (one `size`, one
    `merge_runs`, two non-const `at()` for the copy-back), five `lt`
    compares, two `cir.if` width clamps, no ternary (8 allocas / 35
    loads / 14 stores / 6 consts / 1 void return). Every read goes
    through the const `at()` guarded read, every write through a
    write-guarded borrowed store (`vecSet` + per-write `k < len`
    check, the W store); the entry never grows `tmp` (caller
    pre-sizes it — indexed writes only). First shapes whose loop
    bodies contain calls (`.callProg` into the admitted callee —
    the C1 prog-threading evaluator). Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls; no recursion
    (bottom-up passes), no allocation, no `unreachable`. Short
    `tmp` aborts loudly (`AssertFail`, native exit 4). Sortedness
    is caller debt (agreement holds regardless, the V1 precedent).
    Verdict honestly `unknown` (single-ref).
28s. In-place countdown reverse over `vector<int>` (R, first
    store-inside-loop shape): `vec_reverse` (single `mutBorrow`
    vector in, `void` out, reversed words returned by `var` — the
    `xor_n` out-param idiom). Admission is one entry Func over the
    frozen `size` / checked non-const `at()` leaves: one `size`
    call + four mut-`at()` calls (two checked reads + two
    write-guarded borrowed stores per iteration), one `cir.while`
    countdown loop (`i` up / `j` down with a single `ult` guard
    and `cir.condition` — the naive `n / 2` needs unsigned `div`,
    which stays out per N6a), one `cir.inc` + one `cir.dec` (4
    allocas / 16 loads / 8 stores / 2 consts / 1 void return).
    Every read goes through the checked non-const `at()` guarded
    read, every write through a borrowed store (`vecSet`, the W
    store — the first loop whose body both calls leaves and
    stores). Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls, no self-call, no `try`.
    Indices stay in bounds by the countdown (`--j` cannot
    underflow since the guard gives `j >= 1`; `i` never reaches
    past `j - 1`), so the `AssertFail` legs are unreachable.
    Verdict honestly `unknown` (single-ref).
28t. In-place countdown segment reverse over `vector<int>` (S,
    window sibling of R): `vec_seg_reverse` (single `mutBorrow`
    vector + two owned `u64` bounds in, `void` out,
    window-reversed words returned by `var`). Admission is one
    entry Func over the frozen checked non-const `at()` leaves
    (no `size` call — the prelude binds `i ← lo`, `j ← hi` as
    pure `let`s): four mut-`at()` calls, one `cir.while`
    countdown loop (the R loop body reused verbatim — same
    `--j`, same two checked reads, same crossed `vecSet`
    writes, `++i`), 6 allocas / 17 loads / 10 stores / no
    consts / 1 void return. Caller debt `lo ≤ hi ≤ length`
    (out-of-range is a loud `AssertFail` leg, unreachable under
    the contract). Verdict honestly `unknown` (single-ref).
28u. In-place left rotation over `vector<int>` (rotate,
    three-reversal composition over S): `vec_rotate` (single
    `mutBorrow` vector + one owned `u64` shift in, `void` out,
    rotated words returned by `var`). Admission is one entry
    Func with no loop: one `size` call (the bound `n`) + three
    admitted-`vec_seg_reverse` calls with `(v, 0, k)`,
    `(v, k, n)`, `(v, 0, n)` wiring (left rotation — the
    initial right-rotation order `4 1 2 3` was caught by the
    native driver and fixed to `2 3 4 1`), 3 allocas / 8
    loads / 3 stores / 4 consts (two `u64` zeros) / 1 void
    return. Call arguments are variables, so a `0` `let`
    (`z ← 0`) feeds both `(v, 0, …)` sites. Caller debt
    `k ≤ n` (out-of-range is a loud `AssertFail` leg,
    unreachable under the contract). The pin resolves the
    three call windows off the `v`/`k`/`n` allocas plus the
    `u64`-zero consts with a unique `align(8)` store. No
    arithmetic is needed — rotation correctness is the pure
    window lemma `segWindow_rotate3` over the reused S
    forwards. Verdict honestly `unknown` (single-ref).
28v. Kadane maximum subarray (over the N4d-iv-c read):
    `max_subarray` (`const vector<int>&` in, `i32` out,
    `cur = best = v.at(0)` seeds, the `cir.for` index loop
    from `1` over exactly one `size` + three `at()` calls
    (two seeds + the `at(i)` read, one `lt` + two `gt`
    guards, one `inc`, one `nsw` add, six consts: four `0` /
    two `1`, 7 allocas / 21 loads / 11 stores). Admission
    is one fused entry Func: single-ref vector param, `i32`
    return, the two max updates as `if_`s around the
    checked-add fold (`callRet` cannot live inside loop
    bodies); the loop bound subsumes the guard, so
    `AssertFail` is dead-but-propagated and the live
    failures are the `nsw` overflow and the empty-input
    `at(0)` seed (fused `fail`). The forward is the
    dual-accumulator max fold. Encapsulation pins: no
    direct `operator[]` / `_M_range_check` / throw calls —
    the checked read goes through `at()` only. Unchecked
    entries, wrapping-add variants, single-seed variants,
    and bare vector pointers keep dedicated rejections.
    Verdict honestly `unknown` (single-ref).
28w. Visited-mark idiom (G1, over the N4d-iv-c read): `mark_count`
    (`const vector<int>&` matrix + `vector<int>&` visited, `u64`
    vertex in, `i32` out; the mut-`at()` seed write, then the
    `cir.for` index loop over exactly one `size` + one const-`at()`
    gate read + one mut-`at()` accumulator read, one `lt` + one `ne`
    guard, one `nsw` add, five consts: three s32i `0` / one s32i `1` /
    one u64i `0`, 6 allocas / 14 loads / 9 stores). Admission is one
    fused entry Func: both vectors single-ref, the gate read and the
    accumulator go through `at()` only (mut-`at()` for the visited
    vector, which is non-const). Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls. Unchecked stores,
    `at_set`-shaped single-vector entries, and bare vector pointers
    keep dedicated rejections. Verdict honestly `unknown`
    (single-ref).
28x. Char-width visited-mark idiom (G1b, over the same N4d-iv-c
    read family): `mark_count_c` (`const vector<char>&` matrix +
    `vector<char>&` visited, `u64` vertex in, `i32` out; the seed
    through the char mut-`at()`, then the same `cir.for` index loop:
    one char `size` + one char const-`at()` gate read + one char
    mut-`at()` accumulator read, one `lt` + one `ne` guard, one
    `nsw` add, six consts, 6 allocas / 14 loads / 9 stores, plus
    two `cir.cast integral %x : !s8i -> !s32i` promotions — integer
    promotion at the gate compare and the accumulation, never
    native small-width arithmetic). The leaf CoreIR is the
    width-agnostic int family (fused `stdVecLen` / `stdVecAt` over
    the reified words; the struct layout is never projected), so
    only Gate dispatch is width-aware (char callee names routing to
    the shared CoreIR under the char mangled names); the entry
    CoreIR is `vecMarkCountFunc` under its own name (the sext is
    fused into the `stdVecAt` read, the view-`at()` precedent).
    Reification contract: chars reify by sign-extension; the seed
    stores `1`, exactly representable. Encapsulation pins: no
    direct `operator[]` / `_M_range_check` / throw calls; the
    promotion needle (`!s8i -> !s32i` twice) keeps cast-free
    entries out. Verdict honestly `unknown` (single-ref).
28y. Unconditional-writer admission (U1, the missing guard
    combination): `alias_both` (`int &` × 2 in, `void` out,
    `*p += 1` then `*q += 2` always — beside `alias_cond` (28m,
    one conditional arm) and `alias_cond2` (two conditional
    arms, N15), with no branch to hide behind, so the `q`
    re-read observes `p`'s write exactly when the pair
    aliases). Admission is an open-contract `Func`: two
    `pinnedCell` `i32` params, `void` return modeled as a zero
    word, body `mstore p` then `mstore q` then return (S1
    `mstore` / S3 `mload` through the pins, re-reading `q`
    after the first store). Exact shape: `void`,
    triple-bearing params, 2 allocas / 4 loads (C++ refs fuse
    the deref chain) / 4 stores / 2 consts / 2 `nsw` adds, no
    `cir.if` / `cir.scope`, plus the in-order dataflow pin
    (rejects wrong-const, wrapping-add, same-cell, and
    cross-read shapes). No pure translation is sound (G2);
    the rendered `_spec` takes a caller-supplied `aliased`
    flag — the aliased run threads the second add on the
    stored value with second-store-wins, both words reading
    back the stored result. Callers threading caller-aliased
    addresses (the `alias_caller` corpus: disjoint forward
    vs same-variable-twice forward) stay out of the fragment
    with the dedicated call-shape rejection; both verdicts
    discharge Mem-direct (`aliasCaller_both_split` in
    `Circe.CondFrame`, pinned entry vs shared-cell caller
    `Mem` in the Diff harness), never assumed. Verdict
    independence is gated (`unknown` and `mayAlias` admit
    byte-identical text). Dedicated rejections: missing
    triple (rule 1), wrapping adds, triple-less shapes;
    triple-param near-misses fall to the generic fragment
    tail (`oracleParams` excludes the triple, so the verdict
    gate never sees them).
28z. Write-then-observe admission (Step 4.5): `alias_observe`
    (`int &` × 2 in, `i32` out, `*p += 1` then `return *q` —
    the second may-alias composition beyond the guard
    family of 28m/28y: the returned word observes the store
    exactly when the pair aliases). Admission is an
    open-contract `Func`: two `pinnedCell` `i32` params,
    `i32` return, body `mstore p` then `return (mload q)`
    (re-reading `q` after the store). Exact shape: `i32`
    return, triple-bearing params, 3 allocas / 5 loads /
    4 stores / 1 const / 1 `nsw` add, no `cir.if` /
    `cir.scope` / `cir.for`, plus the single-run dataflow
    pin (add reads and lands in cell 0, a load reads cell 1;
    rejects wrong-const, wrapping-add, and cross-read
    shapes). The rendered `_spec` takes a caller-supplied
    `aliased` flag and answers `(p′, ret)`; Mem transfer
    case-splits on the addresses natively
    (`memEvalStmt_aliasObserve_disjoint` / `_aliased` —
    the Iris escalation trigger does not fire). Both
    verdicts admit byte-identical text (`unknown` and
    `mayAlias` gated).
29. `std::string_view` range-for sum (N7a): the `begin` iterator
    leaf (single `const&` with the single-reference triple,
    pointer-to-`s8` return, one `_M_str` projection, no stride) +
    the `end` iterator leaf (same receiver, two projections
    (`_M_str` + `_M_len`) fused by one `u64`-stride `ptr_stride`)
    + the by-value `view_sum` range-for entry (one `begin` site +
    one `end` site, single `cir.for` with the pointer `ne`
    comparison, `s32`-stride advance, `s8i` load + integral
    `s8i -> s32i` sext, one `nsw` add). Positions erase to `u64`
    offsets (`begin` to `0`, `end` to `len` — the N4d-iv-b1
    iterator precedent); the chase loop normalizes to an index
    fold over `viewLen`/`viewAt`, each byte sign-extended at the
    head (x86 `char` is signed — pinned by high-bit diff cases;
    see `docs/VERIFYING.md`). The entry validates under ONE
    explicit oracle fact (by value — the M2b int-only-entry
    precedent); both leaves validate under synthetic `unknown`
    facts. Misshapen uses (double `begin`/`end` calls, strided
    `begin` bodies, sext-less `s8i` loops, bare view pointers
    without the triple) are rejected with dedicated messages
    (`callsViewWrongShape`, small-width, `escape-reject`, or
    `alias-reject`).
30. `std::vector<int32_t>::reserve` + `capacity` (N7b): the
    `capacity` leaf (the `end` twin — header word 1 fused into
    the `vgrowCap` read) + the guarded `reserve` composer
    (`max_size` throw past `max_size` lowers to `fail`;
    `cap < n` runs allocate → relocate → deallocate over the
    frozen b1 leaves and re-pins the length, otherwise the
    triple passes through) + the closed `vec_reserve_sum` entry
    (default ctor, `reserve(10)`, two fast-path `push_back`s,
    two indexed reads, one `nsw` add, dtor, returns `3`).
    Each validates under per-def `.noalias` facts (55-def
    corpus); the bare reserve stub (any other call shape)
    rejects `out-of-subset` ("outside the admitted call
    shapes").
31. `std::vector<int32_t>::insert` (N7c): the descending-blit
    shift (top word moved first into the spare slot) +
    `_M_insert_aux` (shift + store + length bump) + the
    `_M_insert_rval` router (room, incl. construct-at-`len`
    when `pos == len`, vs full reallocation) + the forwarder +
    the closed `vec_insert_sum` entry (`reserve(10)`, two
    pushes, `insert(begin() + 1, 2)`, three reads, add,
    returns `6`). Each validates under per-def `.noalias`
    facts (73-def corpus).
32. `std::vector<int32_t>::erase` (N7d): the ascending-blit
    shiftDown (bottom word moved first) + `_M_erase`
    (erase-last short-circuits to a length drop, otherwise
    shift + length drop) + the forwarder + the closed
    `vec_erase_sum` entry (`reserve(10)`, three pushes,
    `erase(begin() + 1)`, two reads, add, returns `4`).
    Each validates under per-def `.noalias` facts (72-def
    corpus).
33. `std::array<uint32_t, 4>` insertion sort (N9: one-algorithm
    user-proof case study — each monomorph is its own shape, the
    N4c precedent): u32 `_S_ref` leaf (single `const&` to the raw
    4-word `u32` array with the single-reference triple, `u64`
    index, pointer-to-`u32` return, one `cir.get_element`, no
    calls, no arithmetic, no control flow); mutating
    `operator[]` single-delegation (single `&mut` array object
    with the single-reference triple, `u64` index, exactly one
    call site into the u32 `_S_ref`, one `_M_elems` projection —
    the projection + call fuse into `idxu` on the read path and
    `arrSet` on the store path downstream); `insertion_sort`
    loop (single `&mut` array — exactly one live array so no
    second reference can collide (containment, no Iris), void
    return, one `cir.for` (`i in [1, 4)`), one `cir.while` with
    short-circuit `&&` via one `cir.ternary` + two
    `cir.condition`, exactly six call sites into the mutating
    `operator[]` (two in the condition, four in the swap), three
    `cir.cmp` (one `lt` bound, one `gt` counter, one `gt`
    elements), three `cir.sub`, one `cir.dec` (fused to
    `usub`-one downstream); no heap, no other control flow);
    closed `array_sort_sum` entry (no params, `u32` return,
    const-record init with `trailing_zeros`, exactly one call
    into `insertion_sort` + four into `operator[]`, three
    wrapping `u32` adds, no control flow).
    Semantics: `insertionSortFwd` is the sorted array
    (`insertionSortList`: ascending `Pairwise` + `List.Perm` of
    the input — the N9-iv contract); the entry evaluates to the
    sum (`6`, permutation-invariant). `idxu` is the unsigned
    bounded index and `arrSet` the bounded store (OOB off the end
    is loud on both the value and memory sides). Misshapen uses
    (wrong call-site counts, extra control flow, `nsw` adds in
    the entry, heap calls) are rejected with dedicated messages.
    Pinned by `tests/lean/GoldenArraySort.lean` + the
    `diff-sort` differential (Lean-Lean + executable-spec oracle;
    no native leg — the C++ entry prints only the sum).
    N9b second monomorph (`std::array<uint32_t, 8>`, same
    per-monomorph rule): the sort-loop op table is shared with N=4
    (six `operator[]` sites, three `cir.cmp`, three `cir.sub`, one
    `cir.dec` — only the `Lm8EE` type marker and callee differ);
    the closed `array_sort_sum8` entry inits `{3, 1, 2, 0, 7, 5, 6,
    4}` (no `trailing_zeros`), makes nine calls (one sort + eight
    `operator[]`), and evaluates to the sum (`28`) at fuel 15.
    Pinned by `tests/lean/GoldenArraySort8.lean` + the N=8
    `DiffSort` leg.
34. Flat-2D index read (G2, over the N4d-iv-c read): `mat_at`
    (`const vector<int>&` matrix + `u64` `ncols` / `i` / `j`,
    `i32` out; the single const-`at()` call on the unsigned index
    `i * ncols + j`, computed with one wrapping `cir.mul` + one
    wrapping `cir.add` on `u64` — no `nsw`, C++ unsigned
    arithmetic wraps, the S3b precedent; straight-line, no consts,
    5 allocas / 6 loads / 5 stores). Admission is one fused entry
    Func: the single-ref vector, the wrapping index computation,
    and the `at()`-fused guard (the `vec_at_one` precedent — miss
    is the `at()`-throw `AssertFail`, including wrapping index
    computations that land out of range). This is the read idiom
    the G5a flat-matrix DFS loops over. Encapsulation pins: no
    direct `operator[]` / `_M_range_check` / throw calls; `nsw`
    anywhere rejects (the computation must wrap). Verdict honestly
    `unknown` (single-ref).
35. Cursor-stack push kernel (G3, over the N4d-iv-c mut-`at()`
    composer): `stack_push` (`vector<int>&` workspace + `u64`
    cursor + `i32` value in, updated workspace out — the
    `vec_at_set` threading precedent, the `u64` cursor advance
    being pure `uadd` asserted at the Diff layer); the single
    mut-`at()` guarded store plus one wrapping `u64` add, two
    consts, 4 allocas / 5 loads / 5 stores, straight-line. The
    pop/read/empty cursor duals reuse admitted machinery
    (`usub`, const-`at()`, `== 0`), so this kernel admits the one
    genuinely new piece — the guarded workspace store — with no
    iterator values in CoreIR (the `__gnu_cxx` iterator closure
    behind `empty()` / `back()` / `pop_back()` stays deferred).
    Encapsulation pins: no direct `operator[]` / `_M_range_check`
    / throw calls; `nsw` anywhere rejects. Verdict honestly
    `unknown` (single-ref).
36. Iterative DFS over a flat row-major matrix (G5a, over the
    N4d-iv-c composers): `dfs_reachable` (`const vector<int>&`
    matrix + `vector<int>&` visited + `vector<int>&` caller stack +
    `u64` dimension + `u64` source in, `u64` reachable-count out;
    the seed marks `src` and pushes it, the outer `while` drains
    the stack, the inner `for` scans each row `v * n + u` (the G2
    index computation) pushing every unvisited non-zero neighbor
    (the G1 gated idiom — gate one `m.at(v*n+u) != 0`, gate two
    `vis.at(u) == 0`), counting each first visit; seven `at()`
    sites, `cir.while` + `cir.for`, `&&` as one `ternary` + one
    `if`, four `cir.cmp`, wrapping `mul`/`add`/`sub` (no `nsw`),
    three `cir.cast integral` (narrowing stores, widening pop),
    21 consts, 10 allocas / 29 loads / 18 stores). Admission is one
    fused entry Func: the seed guards, the pop guard, the row-scan
    guard, the two gate conditions, and the two push stores (each
    miss is the `at()`-throw `AssertFail`); the cursor and count
    advances are pure wrapping `uadd`. The stack never grows
    beyond the visited count (caller sizes it upfront, the G0
    caller-reserves-upfront decision — growth is G4). Verdict
    honestly `unknown` (single-ref).
37. Breadth-first traversal with visit-order record (B, over the
    N4d-iv-c composers): `bfs_order` (`const vector<int>&`
    matrix + `vector<int>&` visited + `vector<int>&` caller queue
    + `vector<int>&` visit-order record + `u64` dimension + `u64`
    source in, `u64` reachable-count out; the seed marks `src` and
    enqueues it, the outer `while` drains the queue (`head` vs
    `tail`), each dequeue records the visit in `order[head]`
    (`head` already counts drained vertices, so no extra cursor),
    the inner `for` scans each row `v * n + u` (the G2 index
    computation) enqueueing every unvisited non-zero neighbor (the
    G1 gated idiom), counting each first visit; eight `at()`
    sites, `cir.while` + `cir.for`, `&&` as one `ternary` + one
    `if`, four `cir.cmp`, wrapping `mul`/`add` with no `sub` (the
    head cursor only advances) and no `nsw`, four `cir.cast
    integral` (seed/visit/enqueue narrow, dequeue widen), 21
    consts, 12 allocas / 33 loads / 21 stores). Admission is one
    fused entry Func: the seed guards, the dequeue guard, the
    visit-record store, the row-scan guard, the two gate
    conditions, and the enqueue store (each miss is the
    `at()`-throw `AssertFail`); the cursor and count advances are
    pure wrapping `uadd`. The queue never grows beyond `n`
    (caller sizes `q` and `order` upfront, the G0
    caller-reserves-upfront decision — growth stays out, exactly
    like G5a). Visit order (the dequeue sequence) is what sets
    this apart from G5a: on the diamond 0->1, 0->2, 1->3, 2->3,
    BFS visits 0,1,2,3 where DFS visits 0,2,3,1. Encapsulation
    pins: no direct `operator[]` / `_M_range_check` / throw calls;
    `nsw` anywhere rejects. Verdict honestly `unknown`
    (single-ref).
38. Index-linked in-place reversal (J, over the N4d-iv-c
    composers): `list_rev` (`vector<int>&` payloads +
    `vector<int>&` successor links + `u64` head + `u64` node
    count / end sentinel in, `u64` new head out; the seed binds
    the sentinels, the single `while` (`cur != n`) chases `cur`
    through `nxt`, rewiring each visited link to its predecessor
    (widening read, narrowing store); two mut-`at()` sites, one
    `cir.while`, one `cir.cmp` (`ne`-`u64`), no `for`/`if`/
    `ternary`/`mul`/`add`/`sub` of its own (one seed literal:
    the `nxt_cur = 0` init is a `cir.const` `s32`/`u64` pair,
    the G5a init-all-loop-vars convention), two `cir.cast
    integral` (read widen `s32 -> u64`, store narrow `u64 ->
    s32`), 9 allocas / 14 loads / 12 stores). Admission is one
    fused entry Func: the
    read guard, the store guard, and the drain condition (each
    miss is the `at()`-throw `AssertFail`; cyclic input just
    exhausts fuel, the S3a contract). The payload vector is
    deliberately untouched (payload-agnosticism, pinned by golden
    edges). Encapsulation pins: no direct `operator[]` /
    `_M_range_check` / throw calls; `nsw` anywhere rejects.
    Verdict honestly `unknown` (single-ref).
39. In-place ascending heapsort (H, over the N4d-iv-c
    composers): `heap_sort` (`vector<int>&` + `u64` heap length
    in, `void` out; down-counting heapify from `n` (`usub`,
    leaves are no-ops — no `n/2`, no division) plus extract-max,
    each sifting with `child = 2*root+1` (`umul`/`uadd`);
    twenty mut-`at()` sites (bound checks, child picks,
    compares, `at()`-ptr swap stores), four `cir.while` (two
    drains + two sifts), six `cir.if` (bound-breaks, nested
    child-pick, heap-breaks), two `cir.ternary` (the `&&`
    child-pick guards), four `cir.break`, ten `cir.cmp`
    (`ne`/`ge`/`lt`-`u64` cursor guards + `gt`/`ge`-`s32`
    payload compares), `mul` 2 / `add` 4 / `sub` 2, no `nsw`,
    30 consts, no `cir.cast`, 13 allocas / 78 loads / 25
    stores). Admission is one fused entry Func: the drain
    conditions, the bound-break guards, the child-pick guards,
    and the swap read/write guards (each miss is the
    `at()`-throw `AssertFail`). The tail past `n` is
    deliberately untouched. Encapsulation pins: no direct
    `operator[]` / `_M_range_check` / throw calls; `nsw`
    anywhere rejects. Verdict honestly `unknown` (single-ref).
40. Raw-pointer in-place list reversal (L, first dynamic shape):
    `list_reverse` (`Node*` head in, `Node*` new head out, nodes
    caller-owned — the entry never allocates). The single
    `while` (`cur != nullptr`) chases `cur` through `next`,
    swinging each visited link to its predecessor (two
    `cir.get_member` `[1]` projections: read `cur->next`, store
    `cur->next`), one `cir.cmp` (`ne` on `!cir.ptr<!rec_Node>`
    vs `#cir.ptr<null>`), two null consts, no `for`/`if`/
    `ternary`/`casts`/`mul`/`add`/`sub` of its own, no `nsw`,
    5 allocas / 10 loads / 8 stores, no calls at all (no
    `at()`, no `new`/`delete` in the entry). Admission is one
    fused entry Func: the drain condition plus the two link
    projections (a null dereference is loud). Payloads are
    deliberately untouched. Encapsulation pins: `!rec_Node`
    pointee on the param/return (bare `!cir.ptr` without the
    struct rejects); no `cir.call @malloc` / `@free(` /
    `@_Znwm` / `@_ZdlPvm` in the entry (allocation lives in
    the driver); `cir.try`/`cir.unreachable` reject.
    Verdict honestly `unknown` (raw pointer, nullable by
    design — the M2a attr triple does not apply).
41. Raw-pointer one-pointer list family (L-ptr2 + P1-*):
    the L-ptr node (`!rec_Node`, payload at `[0]`, `next`
    at `[1]`, over the bump-region memory with loud
    faults) with exactly one live pointer param under the
    rule-1 single-pointer exemption (two or more live
    pointers keep the `noalias` requirement). Exact
    shapes only, each pinned by its `is*Shape` in
    `Circe/Validator/Shapes.lean` + Gate arm, with the
    `ListSeg`/`chaseN` kit (`Circe.Mem.LinkedList`):
    read-only `list_length` / `list_find` queries,
    `list_append` / `push_front` writers, first-match
    `list_erase` and whole-chain `list_clear` (the
    deallocating shapes, `free` counted per shape),
    allocating `list_copy` (per-element `malloc`),
    ordered `list_sorted_insert`, two-input
    `list_merge`, remove-if `list_filter`,
    adjacent-duplicate `list_unique`, in-place
    `list_rotate_left`, and the two-speed middle chase
    `list_middle` (slow advances one link per step, fast
    advances two with a null-guarded second hop;
    `isListMiddleShape` + Gate arm; middle = node at
    `len / 2`, null on empty). Oracles and closing
    contracts per shape in `DELIVERED.md` §§ L-ptr2,
    P1-push, P1-erase, P1-find, P1-copy, P1-clear,
    P1-sortedinsert, P1-merge, P1-filter, P1-unique,
    P1-rotate, G6-middle. Cyclic input exhausts fuel
    (loud), null dereference faults loud; payload
    discipline per shape pin.
42. Binary-search-tree kit (P1-bst): the 3-word node
    (`key`/`left`/`right` at `[0]`/`[1]`/`[2]`, null =
    word `0`, live link `a` = word `a + 1`;
    `Circe.Mem.BinaryTree`) with exact shapes only:
    `bst_search` (iterative membership, read-only),
    `bst_insert` (descent + one fresh 3-word `malloc`
    on miss, duplicate returns the old root), and
    `bst_inorder` (iterative flatten into a caller
    buffer via a 64-entry local stack; `-1` on
    stack/out overflow). Pins: `isBstSearchShape` /
    `isBstInsertShape` / `isBstInorderShape` +
    Gate arms; proofs `bstSearchFunc_correct` /
    `bstInsertFunc_correct` / `bstInorderFunc_correct`
    (see `DELIVERED.md` § P1-bst).
43. `std::vector<int>` algorithm family (P2-M9..M21):
    single-`mutBorrow` / caller-record shapes over the
    checked `at()` read/write kit, exact shapes only,
    each pinned by its `is*Shape` + Gate arm with
    equality- and memory-transfer contracts against
    independent oracles: erase-compress `vec_remove`,
    prefix-sum `vec_partial_sum`, sorted-range
    `vec_intersect` / `vec_union` / `vec_difference`,
    out-of-place `vec_copy_if`, in-place `vec_unique`,
    caller-record `vec_unique_copy` / `vec_reverse_copy` /
    `vec_partition_copy`, and the read-only queries
    `vec_mismatch` / `vec_search` / `vec_find`.
    Caller-debt side conditions (record sizes, new
    logical lengths) are part of each shape's contract;
    short records fail loud. Details per shape in
    `DELIVERED.md` §§ P2-M9..P2-M21.
44. INI-like config lookup (P5 slice 1): `ini_lookup`
    (read-only `string_view` text/section/key + `i32` dflt in,
    `i32` out — single-char section/key, single-digit values;
    `#`/`;` comments, blank lines, space/tab/CR whitespace
    skipped). Flat single-`while` char state machine
    (line-start, comment, section-open/char, after-key,
    after-`=`, to-EOL) with early return on match (the
    `vec_find` precedent) and loud abort (`std::abort`) on
    malformed lines (bad headers, multi-char names, missing
    `=`, empty/non-digit values, trailing junk) or truncated
    openers; missing key returns `dflt`. Entry validates under
    size guards (section/key length 1) with the pure forward
    scan proved against the independent line-based oracle
    (`iniLookupFwdEq`, clean inputs only — match-with-trailing-
    junk is lenient-return in the machine vs reject in the
    oracle, a documented scope limit). Single translation
    unit; no manifest, no stubbed inputs.

45. Mutex-guarded single-cell increment (C slice 1):
    `conc_incr_guarded` (bare `int *p` cell + bare
    `pthread_mutex_t *mu`, void return: one `pthread_mutex_lock` +
    one `pthread_mutex_unlock` (lock before unlock) bracketing one
    `nsw` load-add-store of `1`, five loads + three stores, flat
    body, SC only). Admits through the parallel `validateConc` path
    (not `validate`: the sequential gate rejects with
    `alias-reject`, two bare live pointers) to exactly
    `guardedBody` (`lock; aload; aincr; astore` over cell `(0, 0)`);
    the two-thread program binds it onto a fresh 1-word `Mem`.
    Lock discipline replaces disjointness, so the oracle verdict is
    irrelevant beyond name wiring. The racy twin (`conc_incr_racy`:
    bare cell param, no lock/unlock) is rejected with the
    racy-discipline message; missing lock/unlock, swapped order,
    and relaxed orderings (`atomic` text) reject with dedicated
    messages; `volatile` and fences stay out. Single translation
    unit; no thread creation (the two-thread program is assembled
    at the `Circe.Conc` layer, not admitted pthread code).

46. Struct-element reads over `std::vector<Pt>` (Step 3.7):
    single-delegation entries `vec_pt_at_x` / `vec_pt_at_y`
    (single `const&` vector + `u64` index, exactly one call
    into the `operator[]` leaf, one `get_member` at index
    `0` / `1`, `i32` return; no arithmetic, control, or
    `cir.ptr_stride` in the entry). The vector value is the
    flattened `BitVec 32` word list `[x0, y0, x1, y1, …]`;
    the entry fuses to the guarded word read at `2*n` /
    `2*n + 1` (`ult` on `n` against the flattened length,
    `AssertFail` past the guard, `OOB` in the doubled
    tail). The `operator[]` leaf itself keeps rejecting
    (`escapeReject`, pointer return). Const-index
    array-of-struct `arr_pt0_x` (`Pt[4]&`, one const
    `get_element` + `get_member[0]`) erases the array to
    the flattened eight-word array and reads word `0`.
    Variable-index array-of-struct reads stay out (no
    dynamic-length array value).

47. Struct type-name generalization (Step 3.8): a struct
    resolving to exactly two `i32` fields erases to the
    `Point` tag at signature lowering (the `stdVecObjTy`
    precedent). The method-sum family pins resolved fields
    instead of the `Point` name and computes the expected
    `<len><Name>3sumEv` callee mangling; the matcher
    accepts any such callee shape. (3.1–3.3 shapes under a
    renamed class; `translate` under a renamed class takes
    the same erasure path but has no consumer yet.)

48. RAII guard over a single-`i32`-field class (Step 3.9):
    arg-taking ctor (field-init store from the param; the
    literal-init Acc ctor is unchanged), identity getter,
    trivial dtor (the Acc leaf family generalized from the
    `Acc` name to any single-`i32`-field resolved struct),
    and the entry `guard_get` (ctor + `get` + dtor through
    one `cir.cleanup.scope`, trailing trap stripped;
    callees computed from the ctor mangling). Words thread
    by value as in rule 2.11/Acc; by-reference ownership
    stays Phase 4.

49. Interior pointers over const blocks (Step 4.1–4.3):
    `cursor_deref` (checked `.idxi` at a converted i64
    offset; loud `OOB` past the block), `cursor_sum`
    (pointer-cursor loop as the checked index fold; fold
    errors propagate, length past the block is `OOB`),
    `arr_pt_at_x/y` (raw `Pt*` struct-element reads as the
    flattened `vec_pt_at` word reads), and `iter_deref` /
    `iter_next_deref` (`begin` + `de`, resp. `++it` between,
    as guarded reads at 0 / 1; short vectors abort loud).
    Admission is by fused entry frags pinning the exact
    callee/op shapes; generic pointer arithmetic outside
    these shapes still rejects (`oobPossible`).
    `cursor_fill` (Step 4.4: mutating cursor loop
    `for (q = p; q < p + n; ++q) *q = v;` as the checked
    index-write fold over the reified array, `.cursorFill`
    canonical at word level — the `scale` writer-loop
    precedent; length past the block is loud `OOB` at the
    offending write). A returned interior pointer
    (`return p + k;`) stays `escapeReject` (rule 6): the
    functionalization covers dereference and write-through
    cursors, not pointer values escaping the entry.

## Admitted CIR ops (raw CIRGen shape)

`cir.func`, `cir.alloca`/`load`/`store` (functionalizable shape),
`cir.cast` (int/bool), `cir.binop`/`cmp`/`unary`, `cir.cond_br`
(`cir.br` from `goto` rejected), `cir.return`, `cir.call`
(`@malloc`/`@free` in the vec/vec2/vec64/vecRealloc shapes only,
`@realloc` in the vecRealloc shape only; `@add`/`@sum_array` in the exact
S1 caller shapes only; `@_ZNK5Point3sumEv` in the exact M2a entry shape
only; `@_ZN3AccC2Ev` / `@_ZN3Acc3addEi` / `@_ZNK3Acc3getEv` /
`@_ZN3AccD2Ev` in the exact M2b entry shape only (1 + 2 + 1 + 1 sites);
`@_Znwm` / `@_ZdlPvm` in the exact M2c entry shape only (1 + at most 1
sites: leak allowed, double-`delete` rejected);
`@_Z3addii` in the exact N4a `use_add` entry shape only (1 site);
`@_ZN2ns3addEii` in the exact N4a `use_ns_add` entry shape only (1 site);
`@_ZN3AccC2EOS_` in the exact N4b `move_acc` entry shape only (1 site);
`@_Z4taddIiET_S0_S0_` in the exact N4c `use_tadd32` entry shape only
(1 site); `@_Z4taddIlET_S0_S0_` in the exact N4c `use_tadd64` entry
shape only (1 site);
`@_ZNSt14__array_traitsIiLm4EE6_S_refERA4_Kim` in the exact N4d-i
`array_at` entry shape only (1 site);
`@_ZNKSt5arrayIiLm4EEixEm` in the exact N4d-i `array_sum` entry shape
only (4 sites);
`@_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE13_M_is_engagedEv`
in the exact N4d-ii `opt_has_value` entry shape only (1 site) —
no longer in `opt_impl_get` (upstream dropped the assert call);
`@_ZNKSt22_Optional_payload_baseIiE6_M_getEv` in the exact N4d-ii
`opt_impl_get` entry shape only (1 site);
`@_ZNKSt19_Optional_base_implIiSt14_Optional_baseIiLb1ELb1EEE6_M_getEv`
in the exact N4d-ii `opt_deref_op` leaf shape only (1 site);
`@_ZNKSt8optionalIiE9has_valueEv` / `@_ZNKRSt8optionalIiEdeEv` in the
exact N4d-ii `opt_deref` entry shape only (1 + 1 sites);
`@_ZNSt14__array_traitsIjLm4EE6_S_refERA4_Kjm` in the exact N9
mutating `operator[]` shape only (1 site);
`@_ZNSt5arrayIjLm4EEixEm` in the exact N9 `insertion_sort` loop
shape only (6 sites) and in the exact N9 `array_sort_sum` entry
shape only (4 sites);
`@_Z14insertion_sortRSt5arrayIjLm4EE` in the exact N9
`array_sort_sum` entry shape only (1 site);
`@pthread_mutex_lock` / `@pthread_mutex_unlock` in the exact C
`conc_incr_guarded` shape only (1 + 1 sites, lock before unlock)),
`cir.const`, `cir.get_member` (S2 `translate`
shape only: `Point` field reads with `nsw` adds; M2a method-leaf shape
only: single-`this` field reads with one `nsw` add; M2b `Acc` leaf
shapes only: `cxx_ctor` const-`0` init / `add` one-`nsw`-add /
`get` identity read; M2c `box_through` entry shape only: `Box` field
`x` write + read; N4d-i `array_at` entry shape only: one `_M_elems`
projection beside the single `_S_ref` call; N4d-ii `opt_has` leaf
shape only: the `derived [0]` + `_M_payload [0]` + `base [0]` +
`_M_engaged [1]` chain, `opt_get` leaf shape only: the
`_M_payload [0]` + `_M_value [1]` pair, `opt_impl_get` entry shape
only: one live `_M_payload [0]` beside the payload call; N9
mutating `operator[]` shape only: one `_M_elems` projection
beside the single `_S_ref` call; all other
struct uses rejected), `cir.continue` (S3a `skip_sum` shape
only), `cir.switch`/`cir.case` (S3a `cls` shape only: equality cases
on pinned consts + `default`; N6b-i `cls_fall` (empty `case 0` into
`case 1`) + `cls_dense` (`0`..`7` + `default`); N6b-ii `cls_break`
(`0`/`1`, no `default`, store + `cir.break` per case, single-epilogue
return); N6b-iii `cls_add` (`0`/`1` + `default`, wrapping `y + 1` /
`y + 2` / `y`); all other switches rejected), `cir.break` (S3a
`skip_sum` shape + N6b-ii `cls_break` shape only; `cir.continue`
still `skip_sum`-only),
`cir.mul` (plain unsigned, S3a `nested_sum` shape only),
plain unsigned `cir.add` (S3a `nested_sum`/`skip_sum` loop shapes +
N6b-iii `cls_add` case bodies only),
`cir.minus` (`nsw`, N6a `neg` shape only),
`cir.div` (`!s32i`, N6a `sdiv` shape only; all other spellings rejected),
`get_element` (bounded: the N4d-i `_S_ref` leaf shape + the N9
u32 `_S_ref` leaf shape only) /
`ptr_stride` (bounded),
`cir.if`/`ternary`/`while`/`for` + `cir.condition`/`cir.inc`
(`cir.if` carries the M2c null guard (`cir.cmp ne` vs
`#cir.ptr<null>`), the N4b early return (`cir.cmp eq` on `i32`
in the exact `scope_early` shape only), the N4d-ii guarded deref
(one-sided with the deref inside, exact `opt_deref` shape only),
and the dead one-sided assert (exact `opt_impl_get` shape only);
`cir.ternary` + `cir.unreachable` + `cir.do`/`cir.condition` in the
exact dead-assert skeleton of `opt_impl_get` only;
`cir.ternary` (one short-circuit `&&`) + `cir.condition` (two:
bound guard, element compare) in the exact N9 `insertion_sort`
loop shape only; `cir.for` (one, `i in [1, 4)`) + `cir.while`
(one, inner shift) in the exact N9 `insertion_sort` loop shape
only),
`cir.scope`/`cir.yield`, `cir.const #cir.int<N>`
(`#cir.int<4> : !u64i` pinned in the M2c shape; the `-1` sentinel +
stray dead `1` pinned in the exact `opt_deref` shape (2 consts);
three `#false` consts with no `#cir.int` pinned in the exact
`opt_impl_get` shape).
`cir.cleanup.scope` / `cleanup normal` + `cir.trap` in the exact M2b
`acc_two` entry shape only (single `cleanup` scope, exact 1 + 2 + 1 + 1
call multiset, no `cir.try` / `personality` / `cleanup eh` / heap)
and in the exact N4b `move_acc` (nested scopes, exact
1 + 1 + 2 + 1 + 2 call multiset) and `scope_early` (exact
1 + 2 + 2 + 1 call multiset + `cir.cmp eq`/`cir.if`) entry shapes;
`cir.cleanup.scope` / `cleanup normal` (no `cir.trap`) in the exact M2c
`box_through` entry shape only (null-guarded, exact 1 + 1 call
multiset, 4-byte size const, no `cir.try` / `personality` /
`cleanup eh` / C heap).
`cir.get_global @malloc/@free` plumbing allowed in vec/vec2/vec64/vecRealloc
shapes only (`@realloc` in vecRealloc only).
`cir.cast bitcast` (`void` ↔ `Box`) in the M2c shape only.
64-bit spellings (`!s64i`/`!u64i` + long forms) in the S3b `add64` /
`addu64` shapes only (plus the M2c 4-byte `!u64i` size const); 8/16-bit spellings always rejected (promotion).

## Rejected (loud, with dedicated messages)

`cir.try`/cleanup/EH (except the exact M2b `acc_two` entry scope and
the exact M2c `box_through` entry scope),
vtables, atomics, `volatile`, float,
inline asm, `void*`/int-ptr casts, escaping address-of, unbounded
pointer arithmetic, non-admitted heap uses, `setjmp`/`longjmp`,
globals, function pointers, VLAs, variadics, non-lowerable
`cir.switch`, `goto` (`cir.br`, matched line-aware so `cir.break`
never trips it), bitfields, signed wrapping arithmetic without `nsw`
(per-line check, `i32` + `i64`).
Aliasing rejections are per-cause (N2b), not catch-all: writer+reader
(two or more live pointer params outside `choose`, `alias-reject`),
escaping-borrow (pointer return with no pointer inputs,
`escape-reject`), borrow-after-free (`free`/`delete` plus a pointer
return, `escape-reject`); missing `__restrict__`/triple evidence and
inconclusive oracle verdicts keep their `alias-reject` messages, and
the ambiguous-inputs escape keeps the borrow-return `escape-reject`.
Coverage: `tests/lean/GoldenPhase4.lean` (19) + `GoldenPhase6.lean` (18) + `GoldenPhase7.lean` (6)
+ `GoldenCalls.lean` (7) + `GoldenStruct.lean` (5)
+ `GoldenFlow.lean` (23: 8 pipeline + 15 rejection) + `GoldenWidth.lean` (5) + `GoldenVec2.lean` (6)
+ `GoldenVec64.lean` (6) + `GoldenVecRealloc.lean` (7)
+ `GoldenFreeDiscipline.lean` (13) + `GoldenM2Setup.lean` (5)
+ `GoldenMethod.lean` (8) + `GoldenAcc.lean` (12) + `GoldenBox.lean` (9)
+ `GoldenReadOnly.lean` (5) + `GoldenRejectCatalog.lean` (13: 5 alias/escape + 8 arithmetic)
+ `GoldenSumTwo.lean` (8: 1 pipeline + 2 verdicts + 3 adversaries + 1 probe + 1 shape-exactness).

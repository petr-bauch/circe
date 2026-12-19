/-
Circe.Mem.Agree — per-leaf transfer instances (`oracleNoalias →
memEval = Eval`), statement-agreement combinators, lockstep bridges,
and the N4d-iv-b1 statement agreement, over `Circe.Mem.Model`.
-/
import Circe.Base
import Circe.CoreIR
import Circe.Eval
import Circe.Mem.Model

/-! ## Per-leaf transfer (`oracleNoalias → memEval = Eval`) -/

/-- `add` binding: owned scalars, empty layout. -/
theorem bindMemArgs_add (a b : BitVec 32) :
    bindMemArgs [{ name := "a", ty := .i 32, role := .owned },
                 { name := "b", ty := .i 32, role := .owned }]
      [.i32 a, .i32 b] emptyMem =
      some ([("a", .i32 a), ("b", .i32 b)], emptyMem, []) := by
  rfl

/-- `add` entry footprints are trivially disjoint (nothing pinned). -/
theorem oracleNoalias_add (a b : BitVec 32) :
    oracleNoalias
      ⟨"add", [{ name := "a", ty := .i 32, role := .owned },
               { name := "b", ty := .i 32, role := .owned }], .i 32,
       .return_ (.add (.var "a") (.var "b"))⟩ [.i32 a, .i32 b] := by
  exact ⟨_, _, _, bindMemArgs_add a b, layoutNoAlias_nil⟩

/-- Transfer for `add` (any fuel): the body is a pure `return_`, so
    memory is untouched and both sides reduce identically. -/
theorem memTransfer_add (F : Nat) (a b : BitVec 32)
    (_h : oracleNoalias
      ⟨"add", [{ name := "a", ty := .i 32, role := .owned },
               { name := "b", ty := .i 32, role := .owned }], .i 32,
       .return_ (.add (.var "a") (.var "b"))⟩ [.i32 a, .i32 b]) :
    memEvalFuncFuel F
      ⟨"add", [{ name := "a", ty := .i 32, role := .owned },
               { name := "b", ty := .i 32, role := .owned }], .i 32,
       .return_ (.add (.var "a") (.var "b"))⟩ [.i32 a, .i32 b] =
    evalFuncFuel F
      ⟨"add", [{ name := "a", ty := .i 32, role := .owned },
               { name := "b", ty := .i 32, role := .owned }], .i 32,
       .return_ (.add (.var "a") (.var "b"))⟩ [.i32 a, .i32 b] := by
  have hb := bindMemArgs_add a b
  have ha : envLookup [("a", .i32 a), ("b", .i32 b)] "a" = some (.i32 a) := by
    simp [envLookup]
  have hbb : envLookup [("a", .i32 a), ("b", .i32 b)] "b" = some (.i32 b) := by
    simp [envLookup, show ("b" : String) ≠ "a" by decide]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      ha, hbb] <;>
    (cases h : checkedAddI32 a b <;> rfl)

/-- `incr` binding: the borrow is functionalized (value in, value out),
    so there is no footprint and the layout is empty. -/
theorem bindMemArgs_incr (p : BitVec 32) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .mutBorrow 0 }]
      [.i32 p] emptyMem =
      some ([("p", .i32 p)], emptyMem, []) := by
  rfl

/-- Transfer for `incr` (any fuel): same pure shape as `add`. -/
theorem memTransfer_incr (F : Nat) (p : BitVec 32)
    (_h : oracleNoalias
      ⟨"incr", [{ name := "p", ty := .i 32, role := .mutBorrow 0 }], .i 32,
       .return_ (.add (.var "p") (.lit (.i32 1)))⟩ [.i32 p]) :
    memEvalFuncFuel F
      ⟨"incr", [{ name := "p", ty := .i 32, role := .mutBorrow 0 }], .i 32,
       .return_ (.add (.var "p") (.lit (.i32 1)))⟩ [.i32 p] =
    evalFuncFuel F
      ⟨"incr", [{ name := "p", ty := .i 32, role := .mutBorrow 0 }], .i 32,
       .return_ (.add (.var "p") (.lit (.i32 1)))⟩ [.i32 p] := by
  have hb := bindMemArgs_incr p
  have hp : envLookup [("p", .i32 p)] "p" = some (.i32 p) := by
    simp [envLookup]
  simp only [memEvalFuncFuel, evalFuncFuel, bindArgs, hb]
  cases F <;>
    simp only [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      evalStmtFuel, evalStmtZero, evalStmtWith, memEvalExpr, evalExpr,
      litVal, hp] <;>
    (cases h : checkedAddI32 p 1#32 <;> rfl)

/-- `reborrow` binding pins nothing (sequential reborrows
    functionalized to a value; the sequencing license is gate-side). -/
theorem bindMemArgs_reborrow (x : BitVec 32) :
    bindMemArgs [{ name := "x", ty := .i 32, role := .mutBorrow 0 }]
      [.i32 x] emptyMem =
      some ([("x", .i32 x)], emptyMem, []) := by
  rfl

/-- `reborrow34` binding pins nothing (same shape, `3`/`4` consts). -/
theorem bindMemArgs_reborrow34 (x : BitVec 32) :
    bindMemArgs [{ name := "x", ty := .i 32, role := .mutBorrow 0 }]
      [.i32 x] emptyMem =
      some ([("x", .i32 x)], emptyMem, []) := by
  rfl

/-- `wr_pair` binding pins nothing (two disjoint writers
    functionalized to values; the disjointness license — the
    in-order dataflow pin over different param cells plus the
    `noalias` verdict — is gate-side). -/
theorem bindMemArgs_wrPair (p q : BitVec 32) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
      { name := "q", ty := .i 32, role := .mutBorrow 0 }]
      [.i32 p, .i32 q] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q)], emptyMem, []) := by
  rfl

/-- `cond_pair` binding pins nothing (branch-masked writer plus
    unconditional writer, functionalized to values; the license —
    branch placement plus in-order dataflow plus the `noalias`
    verdict — is gate-side). -/
theorem bindMemArgs_condPair (p q : BitVec 32) (c : Bool) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .mutBorrow 0 },
      { name := "q", ty := .i 32, role := .mutBorrow 0 },
      { name := "c", ty := .bool, role := .owned }]
      [.i32 p, .i32 q, .b c] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q), ("c", .b c)], emptyMem,
        []) := by
  rfl

/-- `pinnedCell` binding allocates a live 1-word cell holding the
    value and pins address + tag in the `Layout` (G3/S2 opt-in
    pinning, the S1 `mstore` target). -/
theorem bindMemArgs_pinnedCell (n : String) (x : BitVec 32) :
    bindMemArgs [{ name := n, ty := .i 32, role := .pinnedCell }]
      [.i32 x] emptyMem =
      some ([(n, .i32 x)], ⟨1, [(0, ⟨0, true, [x]⟩)], []⟩,
        [(n, 0, 0)]) := by
  rfl

/-- Non-`i32` values do not pin (loud at call). -/
theorem bindMemArgs_pinnedCell_reject (n : String) (x : BitVec 32) :
    bindMemArgs [{ name := n, ty := .i 32, role := .pinnedCell }]
      [.u32 x] emptyMem = none := by
  rfl

/-- Disjoint pinned pair (the `alias_cond` noalias-verdict entry:
    tail binds first, so `q` takes address 0 and `p` address 1). -/
theorem bindMemArgs_pinnedCell_pair (p q : BitVec 32) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .pinnedCell },
      { name := "q", ty := .i 32, role := .pinnedCell }]
      [.i32 p, .i32 q] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]) := by
  rfl

/-- Three-param entry (`alias_cond`: pinned writers plus the owned
    condition — the fallthrough arm threads `c` with no footprint,
    so the pins match the pair above). -/
theorem bindMemArgs_aliasCond (p q : BitVec 32) (c : Bool) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .pinnedCell },
      { name := "q", ty := .i 32, role := .pinnedCell },
      { name := "c", ty := .bool, role := .owned }]
      [.i32 p, .i32 q, .b c] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q), ("c", .b c)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]) := by
  rfl

/-- Four-param entry (`alias_cond2`: pinned writers plus two owned
    conditions — the fallthrough arms thread `c`/`d` with no
    footprint, so the pins match the pair above). -/
theorem bindMemArgs_aliasCond2 (p q : BitVec 32) (c d : Bool) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .pinnedCell },
      { name := "q", ty := .i 32, role := .pinnedCell },
      { name := "c", ty := .bool, role := .owned },
      { name := "d", ty := .bool, role := .owned }]
      [.i32 p, .i32 q, .b c, .b d] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q), ("c", .b c), ("d", .b d)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]) := by
  rfl

/-- Two-param entry (`alias_both`: two pinned writers, no owned
    params — the pins match the disjoint pair above). -/
theorem bindMemArgs_aliasBoth (p q : BitVec 32) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .pinnedCell },
      { name := "q", ty := .i 32, role := .pinnedCell }]
      [.i32 p, .i32 q] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]) := by
  rfl

/-- Two-param entry (`alias_observe`: two pinned writers,
    `i32` return — the pins match the disjoint pair). -/
theorem bindMemArgs_aliasObserve (p q : BitVec 32) :
    bindMemArgs [{ name := "p", ty := .i 32, role := .pinnedCell },
      { name := "q", ty := .i 32, role := .pinnedCell }]
      [.i32 p, .i32 q] emptyMem =
      some ([("p", .i32 p), ("q", .i32 q)],
        ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩,
        [("p", 1, 1), ("q", 0, 0)]) := by
  rfl

/-- Pin lookups for the disjoint pair. -/
theorem pinnedCell_pair_lookup :
    layoutLookup [("p", 1, 1), ("q", 0, 0)] "p" = some (1, 1) ∧
      layoutLookup [("p", 1, 1), ("q", 0, 0)] "q" = some (0, 0) := by
  refine ⟨?_, ?_⟩ <;> rfl

/-- Both cells read back (first binding wins). -/
theorem pinnedCell_pair_find (p q : BitVec 32)
    (m : Mem)
    (h : m = ⟨2, [(1, ⟨1, true, [p]⟩), (0, ⟨0, true, [q]⟩)], []⟩) :
    memFind m 1 = some ⟨1, true, [p]⟩ ∧
      memFind m 0 = some ⟨0, true, [q]⟩ := by
  subst h
  refine ⟨?_, ?_⟩ <;> simp [memFind]

/-- Freshness: the two pinned addresses differ (gate-side `hne`). -/
theorem pinnedCell_pair_fresh : (0 : Addr) ≠ 1 := by decide

/-! ## Statement agreement combinators (straight-line code) -/

/-- `skip` agrees with memory untouched. -/
theorem memEvalStmtFuel_skip (f : Nat) (ρ : Env) (m : Mem) (π : Layout) :
    memEvalStmtFuel f .skip ρ m π =
      ((evalStmtFuel f .skip ρ).map fun (ρ', o) => ((ρ', m, π), o)) := by
  cases f <;> rfl

/-- `seq` agrees when both components do (memory threaded). -/
theorem memEvalStmtFuel_seq (f : Nat) (a b : CStmt) (ρ : Env)
    (m : Mem) (π : Layout) (ρ₁ : Env) (m₁ : Mem) (π₁ : Layout)
    (ρ₂ : Env) (m₂ : Mem) (π₂ : Layout) (o : Outcome)
    (ha : memEvalStmtFuel f a ρ m π = .ok ((ρ₁, m₁, π₁), .fellThrough))
    (hb : memEvalStmtFuel f b ρ₁ m₁ π₁ = .ok ((ρ₂, m₂, π₂), o)) :
    memEvalStmtFuel f (.seq a b) ρ m π = .ok ((ρ₂, m₂, π₂), o) := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at ha hb ⊢
    simp only [memEvalStmtWith, ha, hb]
  | succ n =>
    simp only [memEvalStmtFuel] at ha hb ⊢
    simp only [memEvalStmtWith, ha, hb]

/-- `seq` propagates first-statement errors (any fuel; mirrors
    `evalStmtFuel_seq_err`). -/
theorem memEvalStmtFuel_seq_err (f : Nat) (a b : CStmt) (ρ : Env)
    (m : Mem) (π : Layout) (e : Panic)
    (h : memEvalStmtFuel f a ρ m π = .error e) :
    memEvalStmtFuel f (.seq a b) ρ m π = .error e := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at h ⊢
    simp only [memEvalStmtWith, h]
  | succ g =>
    simp only [memEvalStmtFuel] at h ⊢
    simp only [memEvalStmtWith, h]

/-- `seq` threads the environment on fall-through (any fuel, no
    condition on the second statement; mirrors
    `evalStmtFuel_seq_fallthrough`). -/
theorem memEvalStmtFuel_seq_fallthrough (f : Nat) (a b : CStmt) (ρ : Env)
    (m : Mem) (π : Layout) (ρ₁ : Env) (m₁ : Mem) (π₁ : Layout)
    (ha : memEvalStmtFuel f a ρ m π = .ok ((ρ₁, m₁, π₁), .fellThrough)) :
    memEvalStmtFuel f (.seq a b) ρ m π =
      memEvalStmtFuel f b ρ₁ m₁ π₁ := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at ha ⊢
    simp only [memEvalStmtWith, ha]
  | succ g =>
    simp only [memEvalStmtFuel] at ha ⊢
    simp only [memEvalStmtWith, ha]

/-- `seq` fall-through chained with the second statement's run
    (Mem level): collapses the
    `(memEvalStmtFuel_seq_fallthrough ...).trans h₂` pattern to
    one application. -/
theorem memEvalStmtFuel_seq_fallthrough_trans (f : Nat) (a b : CStmt)
    (ρ : Env) (m : Mem) (π : Layout) (ρ₁ : Env) (m₁ : Mem)
    (π₁ : Layout) (r : Result ((Env × Mem × Layout) × Outcome))
    (h₁ : memEvalStmtFuel f a ρ m π = .ok ((ρ₁, m₁, π₁), .fellThrough))
    (h₂ : memEvalStmtFuel f b ρ₁ m₁ π₁ = r) :
    memEvalStmtFuel f (.seq a b) ρ m π = r :=
  (memEvalStmtFuel_seq_fallthrough f a b ρ m π ρ₁ m₁ π₁ h₁).trans h₂

/-- `seq` short-circuits on `returned` in the first component (any
    fuel): the second statement is skipped and the value propagates
    with the threaded state (mirrors `evalStmtFuel_seq_return`). -/
theorem memEvalStmtFuel_seq_return (f : Nat) (a b : CStmt) (ρ : Env)
    (m : Mem) (π : Layout) (ρ₁ : Env) (m₁ : Mem) (π₁ : Layout)
    (v : Value)
    (ha : memEvalStmtFuel f a ρ m π = .ok ((ρ₁, m₁, π₁), .returned v)) :
    memEvalStmtFuel f (.seq a b) ρ m π =
      .ok ((ρ₁, m₁, π₁), .returned v) := by
  cases f with
  | zero =>
    simp only [memEvalStmtFuel, memEvalStmtZero] at ha ⊢
    simp only [memEvalStmtWith, ha]
  | succ g =>
    simp only [memEvalStmtFuel] at ha ⊢
    simp only [memEvalStmtWith, ha]

/-- Pure `let_` agrees when the bound expression does (`vnew` takes
    the allocating arm instead — see `memEvalStmtFuel_let_vnew`;
    `boxNew` takes its own allocating arm — see
    `memEvalStmtFuel_let_boxNew`; `nnew` takes its own allocating
    arm — see `memEvalStmtFuel_let_nnew`). `nnew3` needs no
    exclusion hypothesis: it errors in the pure evaluator always,
    so `hv` derives `e ≠ .nnew3` internally (the `hN3` below, which
    also discharges the catch-all equation's side condition —
    contrast `memEvalStmtFuel_let_err`, where the error hypothesis
    IS satisfiable for `.nnew3` and `hnotN3` is load-bearing). -/
theorem memEvalStmtFuel_let_pure (f : Nat) (x : String) (ty : CType)
    (e : CExpr) (ρ : Env) (m : Mem) (π : Layout) (v : Value)
    (hnot : ∀ se, e ≠ .vnew se)
    (hnotBox : ∀ se, e ≠ .boxNew se)
    (hnotGrow : ∀ ce, e ≠ .vgrowNew ce)
    (hnotN : e ≠ .nnew)
    (h : memEvalExpr e ρ m π = evalExpr e ρ)
    (hv : evalExpr e ρ = .ok v) :
    memEvalStmtFuel f (.let_ x ty e) ρ m π =
      .ok ((((x, v) :: ρ, m, π)), .fellThrough) := by
  have hN3 : e ≠ .nnew3 := by
    intro hcon; subst hcon; simp [evalExpr] at hv
  have hNArr : ∀ se, e ≠ .arrNew se := by
    intro se hcon; subst hcon; simp [evalExpr] at hv
  match e with
  | .vnew se => exact absurd rfl (hnot se)
  | .boxNew se => exact absurd rfl (hnotBox se)
  | .vgrowNew ce => exact absurd rfl (hnotGrow ce)
  | .nnew => exact absurd rfl hnotN
  | .nnew3 => exact absurd rfl hN3
  | .arrNew se => exact absurd rfl (hNArr se)
  | _ =>
    cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hv, hN3, hNArr]

/-- Pure `let_` propagates expression errors (any fuel; mirrors
    `evalStmtFuel_let_err`; allocating arms are excluded as in
    `memEvalStmtFuel_let_pure`). `hnotN3` is load-bearing here
    (unlike the ok-path): the error hypothesis IS satisfiable for
    `.nnew3`, so the exclusion must be stated. It defaults to
    `decide` — call-site `e` is always a closed constructor once
    elaboration unifies it, and an accidental `.nnew3` fails loudly
    instead of masking. -/
theorem memEvalStmtFuel_let_err (f : Nat) (x : String) (ty : CType)
    (e : CExpr) (ρ : Env) (m : Mem) (π : Layout) (err : Panic)
    (hnot : ∀ se, e ≠ .vnew se)
    (hnotBox : ∀ se, e ≠ .boxNew se)
    (hnotGrow : ∀ ce, e ≠ .vgrowNew ce)
    (hnotN : e ≠ .nnew)
    (h : memEvalExpr e ρ m π = .error err)
    (hnotN3 : e ≠ .nnew3 := by decide)
    (hnotArr : ∀ se, e ≠ .arrNew se := by intro _ h; cases h) :
    memEvalStmtFuel f (.let_ x ty e) ρ m π = .error err := by
  match e with
  | .vnew se => exact absurd rfl (hnot se)
  | .boxNew se => exact absurd rfl (hnotBox se)
  | .vgrowNew ce => exact absurd rfl (hnotGrow ce)
  | .nnew => exact absurd rfl hnotN
  | .nnew3 => exact absurd rfl hnotN3
  | .arrNew se => exact absurd rfl (hnotArr se)
  | _ =>
    cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h]

/-- `mstore` runs the `Layout` pin to `memStore` (G3/S1 B2 scalar
    store, any fuel): the value env and layout are untouched —
    there is no value mirror. -/
theorem memEvalStmtFuel_mstore_ok (f : Nat) (s : String) (ie ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (i : BitVec 64) (xv : BitVec 32) (a t : Nat) (m' : Mem)
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 xv))
    (hlay : layoutLookup π s = some (a, t))
    (hstore : memStore m a t i.toNat xv = .ok m') :
    memEvalStmtFuel f (.mstore s ie ve) ρ m π =
      .ok (((ρ, m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hi, hv, hlay, hstore]

/-- `mstore` propagates `memStore` errors (any fuel). -/
theorem memEvalStmtFuel_mstore_err (f : Nat) (s : String) (ie ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (i : BitVec 64) (xv : BitVec 32) (a t : Nat) (e : Panic)
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 xv))
    (hlay : layoutLookup π s = some (a, t))
    (hstore : memStore m a t i.toNat xv = .error e) :
    memEvalStmtFuel f (.mstore s ie ve) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hi, hv, hlay, hstore]

/-- `psetNext` stores the encoded link at index 1 (L3a: the link
    swing — the value env and layout are untouched, as `mstore`;
    any fuel). -/
theorem memEvalStmtFuel_psetNext_ok (f : Nat) (dst link : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (n : Option Addr) (b : Block) (m' : Mem)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hl : memEvalExpr link ρ m π = .ok (.ptrVal n))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 1 (linkWord n) = .ok m') :
    memEvalStmtFuel f (.psetNext dst link) ρ m π =
      .ok (((ρ, m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hl, hfind, hstore]

/-- `assign` of a `Mem`-space value (any fuel): the general form of
    `memEvalStmtFuel_assign` without the pure-agreement hypothesis,
    for right-hand sides with no value mirror (`pgetNext`). -/
theorem memEvalStmtFuel_assign_mem (f : Nat) (x : String) (e : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (v : Value) (ρ' : Env)
    (hv : memEvalExpr e ρ m π = .ok v)
    (hu : envUpdate ρ x v = some ρ') :
    memEvalStmtFuel f (.assign x e) ρ m π =
      .ok ((ρ', m, π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, hv, hu]

/-- `assign` propagates right-hand-side errors (any fuel). -/
theorem memEvalStmtFuel_assign_err (f : Nat) (x : String) (e : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (err : Panic)
    (he : memEvalExpr e ρ m π = .error err) :
    memEvalStmtFuel f (.assign x e) ρ m π = .error err := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, he]

/-- `psetNext` propagates `memStore` errors (any fuel). -/
theorem memEvalStmtFuel_psetNext_err (f : Nat) (dst link : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (n : Option Addr) (b : Block) (e : Panic)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hl : memEvalExpr link ρ m π = .ok (.ptrVal n))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 1 (linkWord n) = .error e) :
    memEvalStmtFuel f (.psetNext dst link) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hl, hfind, hstore]

/-- `psetRight` stores the encoded link at index 2 (P1 tree kit:
    the index-2 twin of `psetNext_ok` — the value env and layout
    are untouched; any fuel). -/
theorem memEvalStmtFuel_psetRight_ok (f : Nat) (dst link : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (n : Option Addr) (b : Block) (m' : Mem)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hl : memEvalExpr link ρ m π = .ok (.ptrVal n))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 2 (linkWord n) = .ok m') :
    memEvalStmtFuel f (.psetRight dst link) ρ m π =
      .ok (((ρ, m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hl, hfind, hstore]

/-- `psetRight` propagates `memStore` errors (any fuel). -/
theorem memEvalStmtFuel_psetRight_err (f : Nat) (dst link : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (n : Option Addr) (b : Block) (e : Panic)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hl : memEvalExpr link ρ m π = .ok (.ptrVal n))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 2 (linkWord n) = .error e) :
    memEvalStmtFuel f (.psetRight dst link) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hl, hfind, hstore]

/-- `psetVal` stores the payload at index 0 (the `memEvalStmtFuel`
    twin of `psetNext_ok`: value env and layout untouched; any
    fuel). -/
theorem memEvalStmtFuel_psetVal_ok (f : Nat) (dst ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (x : BitVec 32) (b : Block) (m' : Mem)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 x))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 0 x = .ok m') :
    memEvalStmtFuel f (.psetVal dst ve) ρ m π =
      .ok (((ρ, m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hv, hfind, hstore]

/-- `psetVal` propagates `memStore` errors (any fuel). -/
theorem memEvalStmtFuel_psetVal_err (f : Nat) (dst ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (x : BitVec 32) (b : Block) (e : Panic)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 x))
    (hfind : memFind m a = some b)
    (hstore : memStore m a b.tag 0 x = .error e) :
    memEvalStmtFuel f (.psetVal dst ve) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hv, hfind, hstore]

/-- `nfree` frees the addressed cell (the `memEvalStmtFuel` twin
    of the `boxFree` memory leg, with the tag resolved through
    `memFind` like `psetNext`: value env and layout untouched;
    any fuel). -/
theorem memEvalStmtFuel_nfree_ok (f : Nat) (dst : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (b : Block) (m' : Mem)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hfree : memFree m a b.tag = .ok m') :
    memEvalStmtFuel f (.nfree dst) ρ m π =
      .ok (((ρ, m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hfind, hfree]

/-- `nfree` propagates `memFree` errors (miss, tag mismatch,
    double-free — all loud; any fuel). -/
theorem memEvalStmtFuel_nfree_err (f : Nat) (dst : CExpr)
    (ρ : Env) (m : Mem) (π : Layout)
    (a : Addr) (b : Block) (e : Panic)
    (hd : memEvalExpr dst ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hfree : memFree m a b.tag = .error e) :
    memEvalStmtFuel f (.nfree dst) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hd, hfind, hfree]

/-- Allocating `let_` (`vnew`): the value side runs `vecNew`, the
    memory side additionally pins a fresh block holding the same words,
    extending the layout. -/
theorem memEvalStmtFuel_let_vnew (f : Nat) (x : String) (ty : CType)
    (se : CExpr) (ρ : Env) (m : Mem) (π : Layout) (n : BitVec 32)
    (v : Vec32)
    (h : memEvalExpr se ρ m π = evalExpr se ρ)
    (hse : evalExpr se ρ = .ok (.u32 n))
    (hnew : vecNew n.toNat = .ok v) :
    memEvalStmtFuel f (.let_ x ty (.vnew se)) ρ m π =
      let (m', a) := memAllocData m v.val
      .ok (((x, .vecVal v) :: ρ, m', (x, a, a) :: π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hse, hnew]

/-- Allocating `let_` (`vnew` over a `u64` size): the value side runs
    `vecNew64`, the memory side pins a fresh 64-bit block. -/
theorem memEvalStmtFuel_let_vnew64 (f : Nat) (x : String) (ty : CType)
    (se : CExpr) (ρ : Env) (m : Mem) (π : Layout) (n : BitVec 64)
    (v : Vec64)
    (h : memEvalExpr se ρ m π = evalExpr se ρ)
    (hse : evalExpr se ρ = .ok (.u64 n))
    (hnew : vecNew64 n.toNat = .ok v) :
    memEvalStmtFuel f (.let_ x ty (.vnew se)) ρ m π =
      let (m', a) := memAllocData64 m v.val
      .ok (((x, .vecVal64 v) :: ρ, m', (x, a, a) :: π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hse, hnew]

/-- Allocating `let_` (`boxNew`): the value side runs `boxNew`, the
    memory side additionally pins a fresh single-word block holding
    the box value, extending the layout (M2c). -/
theorem memEvalStmtFuel_let_boxNew (f : Nat) (x : String) (ty : CType)
    (se : CExpr) (ρ : Env) (m : Mem) (π : Layout) (xv : BitVec 32)
    (b : Box32)
    (h : memEvalExpr se ρ m π = evalExpr se ρ)
    (hse : evalExpr se ρ = .ok (.i32 xv))
    (hnew : boxNew xv = .ok b) :
    memEvalStmtFuel f (.let_ x ty (.boxNew se)) ρ m π =
      let (m', a) := memAllocData m [b.val]
      .ok (((x, .boxVal b) :: ρ, m', (x, a, a) :: π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hse, hnew]

/-- Allocating `let_` (`nnew`: the raw 2-word `malloc` node cell):
    the memory side pins a fresh zeroed 2-word block and binds the
    fresh address as a raw pointer; the layout is untouched (there is
    no value mirror for raw pointers). -/
theorem memEvalStmtFuel_let_nnew (f : Nat) (x : String) (ty : CType)
    (ρ : Env) (m : Mem) (π : Layout) :
    memEvalStmtFuel f (.let_ x ty .nnew) ρ m π =
      let (m', a) := memAlloc m 2
      .ok (((x, .ptrVal (some a)) :: ρ, m', π), .fellThrough) := by
  cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]

/-- Allocating `let_` (`nnew3`: the raw 3-word `malloc` tree node
    cell — the `nnew` twin for `Node{key,left,right}`): the memory
    side pins a fresh zeroed 3-word block and binds the fresh
    address as a raw pointer; the layout is untouched (there is no
    value mirror for raw pointers). -/
theorem memEvalStmtFuel_let_nnew3 (f : Nat) (x : String) (ty : CType)
    (ρ : Env) (m : Mem) (π : Layout) :
    memEvalStmtFuel f (.let_ x ty .nnew3) ρ m π =
      let (m', a) := memAlloc m 3
      .ok (((x, .ptrVal (some a)) :: ρ, m', π), .fellThrough) := by
  cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]

/-- Allocating `let_` (`arrNew` over a `u64` size: the local
    fixed-stack `alloca`): the memory side pins a fresh zeroed
    block and binds it as an `arr32` value with a fresh layout
    pin (P1 inorder stack kit; mirrors `memEvalStmtFuel_let_vnew`
    with plain zeros instead of a `Vec32`). -/
theorem memEvalStmtFuel_let_arrNew (f : Nat) (x : String) (ty : CType)
    (se : CExpr) (ρ : Env) (m : Mem) (π : Layout) (n : BitVec 64)
    (h : memEvalExpr se ρ m π = evalExpr se ρ)
    (hse : evalExpr se ρ = .ok (.u64 n)) :
    memEvalStmtFuel f (.let_ x ty (.arrNew se)) ρ m π =
      let (m', a) := memAllocData m (List.replicate n.toNat 0)
      .ok (((x, .arr32 (List.replicate n.toNat 0)) :: ρ, m',
        (x, a, a) :: π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hse]

/-- Allocating `let_` (`vgrowNew` over a `u64` capacity): the value
    side builds the empty triple over fresh zeroed storage, the memory
    side pins a fresh block holding the two header words plus the
    storage words (N4d-iv-b1). -/
theorem memEvalStmtFuel_let_vgrowNew (f : Nat) (x : String) (ty : CType)
    (ce : CExpr) (ρ : Env) (m : Mem) (π : Layout) (n : BitVec 64)
    (v : Vec32)
    (h : memEvalExpr ce ρ m π = evalExpr ce ρ)
    (hce : evalExpr ce ρ = .ok (.u64 n))
    (hnew : vecNew n.toNat = .ok v) :
    memEvalStmtFuel f (.let_ x ty (.vgrowNew ce)) ρ m π =
      let (m', a) := memAllocData m
        ((BitVec.ofNat 32 0) :: (BitVec.ofNat 32 n.toNat) :: v.val)
      .ok (((x, .stdVecOwned v 0 n.toNat) :: ρ, m', (x, a, a) :: π),
        .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h, hce, hnew]

/-! ## Lockstep bridges (value op ⟺ memory op under the pin invariant) -/

/-- Pin invariant for one heap block: the layout pins `x` to `(a, a)`,
    the block carries the matching tag, is live, holds exactly the
    value's words, and the value token is live. Preserved by lockstep
    writes, consumed by `vfree`. -/
def VecPinInvariant (m : Mem) (a : Addr) (x : String) (blk : Vec32)
    (π : Layout) : Prop :=
  memFind m a = some ⟨a, true, blk.val⟩ ∧
  layoutLookup π x = some (a, a) ∧
  blk.freed = false

/-- Lookup after a shadowing update at `a` finds the new block
    (updates cons, newest binding wins; stale entries underneath are
    unreachable since allocation never reuses an address). -/
theorem memFind_cons_hit (n : Nat) (bs : List (Nat × Block))
    (g64 : List (Nat × Block64)) (a : Addr)
    (b : Block) :
    memFind ⟨n, (a, b) :: bs, g64⟩ a = some b := by
  simp [memFind]

/-- Shadowing updates preserve every other address. -/
theorem memFind_cons_miss (n : Nat) (bs : List (Nat × Block))
    (g64 : List (Nat × Block64)) (a a' : Addr)
    (b : Block) (h : a' ≠ a) :
    memFind ⟨n, (a, b) :: bs, g64⟩ a' = memFind ⟨n, bs, g64⟩ a' := by
  have hbe : (a' == a) = false := by
    cases heq : (a' == a) with
    | true => exact absurd (beq_iff_eq.mp heq) h
    | false => rfl
  simp [memFind, hbe]

/-- Allocation preserves every other lookup (the fresh binding
    sits at the head of the block list, so a different address
    skips it; the bumped counter is irrelevant to lookup). -/
theorem memFind_memAllocData_other (m : Mem) (d : List (BitVec 32))
    (a : Addr) (hne : a ≠ m.next) :
    memFind (memAllocData m d).1 a = memFind m a := by
  obtain ⟨n, bs, g⟩ := m
  have hne' : a ≠ n := hne
  have e1 : (memAllocData ⟨n, bs, g⟩ d).1 =
      ⟨n + 1, (n, ⟨n, true, d⟩) :: bs, g⟩ := rfl
  rw [e1, memFind_cons_miss _ _ _ _ _ _ hne']
  exact memFind_next_irrelevant _ _ _ _ _ _

/-- Shadowing 64-bit updates hit. -/
theorem memFind64_cons_hit (n : Nat) (bs : List (Nat × Block))
    (g64 : List (Nat × Block64)) (a : Addr)
    (b : Block64) :
    memFind64 ⟨n, bs, (a, b) :: g64⟩ a = some b := by
  simp [memFind64]

/-- Shadowing 64-bit updates preserve every other address. -/
theorem memFind64_cons_miss (n : Nat) (bs : List (Nat × Block))
    (g64 : List (Nat × Block64)) (a a' : Addr)
    (b : Block64) (h : a' ≠ a) :
    memFind64 ⟨n, bs, (a, b) :: g64⟩ a' = memFind64 ⟨n, bs, g64⟩ a' := by
  have hbe : (a' == a) = false := by
    cases heq : (a' == a) with
    | true => exact absurd (beq_iff_eq.mp heq) h
    | false => rfl
  simp [memFind64, hbe]

/-- `memStore` preserves every other address (two-block loops: writing
    one block never disturbs the other's pin fact). -/
theorem memFind_memStore_other (m m' : Mem) (a b : Addr) (t i : Nat)
    (x : BitVec 32)
    (hstore : memStore m a t i x = .ok m') (hne : b ≠ a) :
    memFind m' b = memFind m b := by
  unfold memStore at hstore
  split at hstore
  · cases hstore
  · next blk hfind =>
    split at hstore
    · cases hstore
    · next htag =>
      split at hstore
      · cases hstore
      · next hlive =>
        split at hstore
        · next hblen =>
          cases hstore
          exact memFind_cons_miss _ _ _ _ _ _ hne
        · cases hstore

/-- `memFree` preserves every other address (freeing one block never
    disturbs the other's pin fact). -/
theorem memFind_memFree_other (m m' : Mem) (a b : Addr) (t : Nat)
    (hfree : memFree m a t = .ok m') (hne : b ≠ a) :
    memFind m' b = memFind m b := by
  unfold memFree at hfree
  split at hfree
  · cases hfree
  · next blk hfind =>
    split at hfree
    · cases hfree
    · next htag =>
      split at hfree
      · cases hfree
      · next hlive =>
        cases hfree
        exact memFind_cons_miss _ _ _ _ _ _ hne

/-- `memStore64` preserves every other 64-bit address. -/
theorem memFind64_memStore64_other (m m' : Mem) (a b : Addr) (t i : Nat)
    (x : BitVec 64)
    (hstore : memStore64 m a t i x = .ok m') (hne : b ≠ a) :
    memFind64 m' b = memFind64 m b := by
  unfold memStore64 at hstore
  split at hstore
  · cases hstore
  · next blk hfind =>
    split at hstore
    · cases hstore
    · next htag =>
      split at hstore
      · cases hstore
      · next hlive =>
        split at hstore
        · next hblen =>
          cases hstore
          exact memFind64_cons_miss _ _ _ _ _ _ hne
        · cases hstore

/-- `memFree64` preserves every other 64-bit address. -/
theorem memFind64_memFree64_other (m m' : Mem) (a b : Addr) (t : Nat)
    (hfree : memFree64 m a t = .ok m') (hne : b ≠ a) :
    memFind64 m' b = memFind64 m b := by
  unfold memFree64 at hfree
  split at hfree
  · cases hfree
  · next blk hfind =>
    split at hfree
    · cases hfree
    · next htag =>
      split at hfree
      · cases hfree
      · next hlive =>
        cases hfree
        exact memFind64_cons_miss _ _ _ _ _ _ hne

/-- A live 1-word `i32` cell holding `v` (promoted from the
    F2 report-only spike: admitted gallery proofs and
    `htriple_mstore_frame` stand on this kit, so it lives in the
    maintained library now). -/
def cellAt (m : Mem) (a : Addr) (t : Nat) (v : BitVec 32) : Prop :=
  memFind m a = some ⟨t, true, [v]⟩

/-- Storing to a known live 1-word cell succeeds with the updated
    block pushed on top (proved once and reused wherever a store
    needs its equation — this threading is what a
    separation-logic frame rule would automate). -/
theorem memStore_cell (m : Mem) (a t : Nat) (p x : BitVec 32)
    (hp : cellAt m a t p) :
    memStore m a t 0 x =
      .ok ⟨m.next, (a, ⟨t, true, [x]⟩) :: m.blocks, m.blocks64⟩ := by
  unfold cellAt at hp
  unfold memStore
  rw [hp]
  simp

/-- Reading back the cell just stored (the write leg). -/
theorem memFind_cell_store (m : Mem) (a t : Nat) (p x : BitVec 32)
    (hp : cellAt m a t p) (m' : Mem)
    (hstore : memStore m a t 0 x = .ok m') :
    cellAt m' a t x := by
  have h := memStore_cell m a t p x hp
  rw [hstore] at h
  cases h
  unfold cellAt
  simp [memFind]

/-- A live `i32`-word cell holding a whole word list (A-track):
    `cellAt` is the singleton case. Array loops thread this
    instead of one fact per index. -/
def cellsAt (m : Mem) (a : Addr) (t : Nat)
    (l : List (BitVec 32)) : Prop :=
  memFind m a = some ⟨t, true, l⟩

/-- Singleton bridge, both directions. -/
theorem cellAt_cellsAt (m : Mem) (a : Addr) (t : Nat)
    (v : BitVec 32) :
    cellAt m a t v ↔ cellsAt m a t [v] := by
  simp [cellAt, cellsAt]

/-- Storing into a known live multi-word cell succeeds with the
    `List.set` block pushed on top (generalizes `memStore_cell`,
    which is the index-0 singleton case). -/
theorem memStore_cellsAt (m : Mem) (a t i : Nat)
    (l : List (BitVec 32)) (x : BitVec 32)
    (hl : cellsAt m a t l) (hlt : i < l.length) :
    memStore m a t i x =
      .ok ⟨m.next, (a, ⟨t, true, l.set i x⟩) :: m.blocks,
        m.blocks64⟩ := by
  unfold cellsAt at hl
  unfold memStore
  rw [hl]
  simp [hlt]

/-- Reading back the list just stored into (the multi-word write
    leg; mirrors `memFind_cell_store`). -/
theorem memFind_cellsAt_store (m : Mem) (a t i : Nat)
    (l : List (BitVec 32)) (x : BitVec 32) (m' : Mem)
    (hl : cellsAt m a t l) (hlt : i < l.length)
    (hstore : memStore m a t i x = .ok m') :
    cellsAt m' a t (l.set i x) := by
  have h := memStore_cellsAt m a t i l x hl hlt
  rw [hstore] at h
  cases h
  unfold cellsAt
  simp [memFind]

/-- Single `vecSet`-lockstep store on a `cellsAt`-pinned block, closed in one
    step: store past the length word and re-pin the shadowed snapshot.
    Packages `memStore_cellsAt` + `memFind_cellsAt_store` +
    `List.set_cons_succ` (the store leg repeated across core-eval transfers).
    The conclusion keeps the word-index form; callers needing the `Nat`
    form rewrite with their index bridge. -/
theorem memStore_cellsAt_pin (m : Mem) (a t : Nat) {n : BitVec 32}
    {l : List (BitVec 32)} {xB : BitVec 64} (w : BitVec 32)
    (hmem : cellsAt m a t (n :: l)) (hlt : xB.toNat + 1 < (n :: l).length) :
    ∃ m', memStore m a t (xB.toNat + 1) w = .ok m' ∧
      memFind m' a = some ⟨t, true, n :: l.set xB.toNat w⟩ := by
  have hstore :=
    memStore_cellsAt m a t (xB.toNat + 1) (n :: l) w hmem hlt
  have hcells :=
    memFind_cellsAt_store m a t (xB.toNat + 1) (n :: l) w _ hmem hlt hstore
  have e : (n :: l).set (xB.toNat + 1) w = n :: l.set xB.toNat w :=
    List.set_cons_succ
  rw [e] at hcells
  exact ⟨_, hstore, hcells⟩

/-- Loading from a known live multi-word cell at a present index
    (the array-loop read leg, via `getElem?`). -/
theorem memLoad_cellsAt (m : Mem) (a t i : Nat)
    (l : List (BitVec 32)) (x : BitVec 32)
    (hl : cellsAt m a t l) (hget : l[i]? = some x) :
    memLoad m a t i = .ok x := by
  unfold cellsAt at hl
  unfold memLoad
  rw [hl]
  simp [hget]

/-- Visited-prefix lookup: the frontier word of the evolving
    prefix shape is the unvisited list word (array-loop read). -/
theorem take_map_drop_getElem (l : List (BitVec 32)) (n : Nat)
    (h : n < l.length) :
    (((l.take n).map (· + 1) ++ l.drop n)[n]? = some l[n]) := by
  have hlenA : ((l.take n).map (· + 1)).length = n := by
    simp only [List.length_map, List.length_take]; omega
  rw [List.getElem?_append_right (by omega), hlenA, Nat.sub_self,
    List.getElem?_drop, Nat.add_zero]
  exact List.getElem?_eq_getElem h

/-- Drop-head under `set 0`: replacing the head of a dropped
    suffix is consing over the deeper drop (prefix-bridge step). -/
theorem drop_set_zero_cons (l : List (BitVec 32)) (n : Nat)
    (h : n < l.length) (x : BitVec 32) :
    ((l.drop n).set 0 x = x :: l.drop (n + 1)) := by
  apply List.ext_getElem?
  intro i
  cases i with
  | zero =>
    have hne : l.length - n ≠ 0 := by omega
    simp [List.getElem?_set, hne]
  | succ i =>
    simp only [List.getElem?_set, show ¬(0 = i + 1) from by omega, ite_false,
      List.getElem?_cons_succ, List.getElem?_drop]
    congr 1
    omega

/-- Visited-prefix bridge: storing the incremented word at the
    frontier turns the current prefix shape into the next one
    (take/map/drop is the spec shape, `set` the residue). -/
theorem take_map_drop_set_succ (l : List (BitVec 32)) (n : Nat)
    (h : n < l.length) :
    (((l.take n).map (· + 1) ++ l.drop n).set n (l[n] + 1) =
     ((l.take (n + 1)).map (· + 1) ++ l.drop (n + 1))) := by
  have hlenA : ((l.take n).map (· + 1)).length = n := by
    simp only [List.length_map, List.length_take]; omega
  have hget : l[n]? = some l[n] := List.getElem?_eq_getElem h
  rw [List.set_append_right n _ (by omega), hlenA, Nat.sub_self,
    drop_set_zero_cons l n h, List.take_add_one, List.map_append, hget,
    Option.toList_some, List.map_cons, List.map_nil, List.append_assoc]
  rfl

/-- A successful `vecSet` carries its bounds + liveness. -/
theorem vecSet_ok_bound (b : Vec32) (i : Nat) (x : BitVec 32) (b' : Vec32)
    (h : vecSet b i x = .ok b') : i < b.val.length ∧ b.freed = false := by
  unfold vecSet at h
  by_cases hf : b.freed = true
  · simp [hf] at h
  · by_cases hb : i < b.val.length
    · exact ⟨hb, Bool.eq_false_iff.mpr hf⟩
    · simp [hf, hb] at h

/-- A successful 64-bit `vecSet64` carries its bounds + liveness. -/
theorem vecSet64_ok_bound (b : Vec64) (i : Nat) (x : BitVec 64) (b' : Vec64)
    (h : vecSet64 b i x = .ok b') : i < b.val.length ∧ b.freed = false := by
  unfold vecSet64 at h
  by_cases hf : b.freed = true
  · simp [hf] at h
  · by_cases hb : i < b.val.length
    · exact ⟨hb, Bool.eq_false_iff.mpr hf⟩
    · simp [hf, hb] at h

/-- 64-bit `vset` lockstep: `vecSet64` and `memStore64` succeed together
    with synced state. -/
theorem vset64_lockstep (m : Mem) (a t : Nat) (b : Vec64) (i : Nat)
    (x : BitVec 64) (blk : Block64) (b' : Vec64)
    (hfind : memFind64 m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = b.val)
    (hunfreed : b.freed = false)
    (hset : vecSet64 b i x = .ok b') :
    ∃ m', memStore64 m a t i x = .ok m' ∧
      memFind64 m' a = some ⟨t, true, b'.val⟩ := by
  obtain ⟨hb, _⟩ := vecSet64_ok_bound b i x b' hset
  have hset' : vecSet64 b i x = .ok ⟨b.val.set i x, false⟩ :=
    vecSet64_ok b i x hunfreed hb
  rw [hset'] at hset
  cases hset
  show ∃ m', memStore64 m a t i x = .ok m' ∧
    memFind64 m' a = some ⟨t, true, (b.val.set i x)⟩
  have hblen : i < blk.data.length := by rw [hdata]; exact hb
  have hstore : memStore64 m a t i x =
      .ok ⟨m.next, m.blocks,
        (a, ⟨blk.tag, blk.live, blk.data.set i x⟩) ::
        m.blocks64⟩ := by
    simp [memStore64, hfind, htag, hlive, hblen]
  refine ⟨_, hstore, ?_⟩
  have hhit := memFind64_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, blk.live, blk.data.set i x⟩
  simpa only [htag, hlive, hdata] using hhit

/-- 64-bit `vfree` lockstep: `vecFree64` and `memFree64` consume their
    tokens together. -/
theorem vfree64_lockstep (m : Mem) (a t : Nat) (b : Vec64) (blk : Block64)
    (b' : Vec64)
    (hfind : memFind64 m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = b.val)
    (hunfreed : b.freed = false)
    (hfree : vecFree64 b = .ok b') :
    ∃ m', memFree64 m a t = .ok m' ∧
      memFind64 m' a = some ⟨t, false, b.val⟩ := by
  have hfree' : b' = ⟨b.val, true⟩ := by
    rw [vecFree64_ok b hunfreed] at hfree
    cases hfree
    rfl
  subst hfree'
  show ∃ m', memFree64 m a t = .ok m' ∧
    memFind64 m' a = some ⟨t, false, b.val⟩
  have hmfree : memFree64 m a t =
      .ok ⟨m.next, m.blocks, (a, ⟨blk.tag, false, blk.data⟩) ::
        m.blocks64⟩ := by
    simp [memFree64, hfind, htag, hlive]
  refine ⟨_, hmfree, ?_⟩
  have hhit := memFind64_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, false, blk.data⟩
  simpa only [htag, hdata] using hhit

/-- `vset` lockstep: under the pin invariant (matching tag, live block,
    block data = value words, live token), `vecSet` and `memStore`
    succeed together with synced state. -/
theorem vset_lockstep (m : Mem) (a t : Nat) (b : Vec32) (i : Nat)
    (x : BitVec 32) (blk : Block) (b' : Vec32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = b.val)
    (hunfreed : b.freed = false)
    (hset : vecSet b i x = .ok b') :
    ∃ m', memStore m a t i x = .ok m' ∧
      memFind m' a = some ⟨t, true, b'.val⟩ := by
  obtain ⟨hb, _⟩ := vecSet_ok_bound b i x b' hset
  have hset' : vecSet b i x = .ok ⟨b.val.set i x, false⟩ :=
    vecSet_ok b i x hunfreed hb
  rw [hset'] at hset
  cases hset
  show ∃ m', memStore m a t i x = .ok m' ∧
    memFind m' a = some ⟨t, true, (b.val.set i x)⟩
  have hblen : i < blk.data.length := by rw [hdata]; exact hb
  have hstore : memStore m a t i x =
      .ok ⟨m.next, (a, ⟨blk.tag, blk.live, blk.data.set i x⟩) ::
        m.blocks, m.blocks64⟩ := by
    simp [memStore, hfind, htag, hlive, hblen]
  refine ⟨_, hstore, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, blk.live, blk.data.set i x⟩
  simpa only [htag, hlive, hdata] using hhit

/-- `vfree` lockstep: under the pin invariant, `vecFree` and `memFree`
    consume their tokens together. -/
theorem vfree_lockstep (m : Mem) (a t : Nat) (b : Vec32) (blk : Block)
    (b' : Vec32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = b.val)
    (hunfreed : b.freed = false)
    (hfree : vecFree b = .ok b') :
    ∃ m', memFree m a t = .ok m' ∧
      memFind m' a = some ⟨t, false, b.val⟩ := by
  have hfree' : b' = ⟨b.val, true⟩ := by
    rw [vecFree_ok b hunfreed] at hfree
    cases hfree
    rfl
  subst hfree'
  show ∃ m', memFree m a t = .ok m' ∧
    memFind m' a = some ⟨t, false, b.val⟩
  have hmfree : memFree m a t =
      .ok ⟨m.next, (a, ⟨blk.tag, false, blk.data⟩) :: m.blocks,
        m.blocks64⟩ := by
    simp [memFree, hfind, htag, hlive]
  refine ⟨_, hmfree, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, false, blk.data⟩
  simpa only [htag, hdata] using hhit

/-- `arrSet` lockstep: under the pin invariant (matching tag, live
    block, block data = value words), the value-level `List.set` and
    `memStore` succeed together with synced state (N9: the
    insertion-sort swap writes; mirrors `vset_lockstep` without the
    vector header/token discipline). -/
theorem arrSet_lockstep (m : Mem) (a t : Nat) (l : List (BitVec 32))
    (i : Nat) (x y : BitVec 32) (blk : Block)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = l)
    (hget : l[i]? = some y) :
    ∃ m', memStore m a t i x = .ok m' ∧
      memFind m' a = some ⟨t, true, l.set i x⟩ := by
  have hblen : i < blk.data.length := by
    rw [hdata]
    rcases Nat.lt_or_ge i l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hget
      cases hget
  have hstore : memStore m a t i x =
      .ok ⟨m.next, (a, ⟨blk.tag, blk.live, blk.data.set i x⟩) ::
        m.blocks, m.blocks64⟩ := by
    simp [memStore, hfind, htag, hlive, hblen]
  refine ⟨_, hstore, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, blk.live, blk.data.set i x⟩
  simpa only [htag, hlive, hdata] using hhit

/-- Setting past the two header words preserves them: the store lands
    in the storage suffix exactly where `vecSet` lands in `b.val`
    (N4d-iv-b1). -/
theorem header_set_succ (l c : BitVec 32) (w : List (BitVec 32))
    (i : Nat) (x : BitVec 32) :
    (l :: c :: w).set (i + 2) x = l :: c :: (w.set i x) := by
  have e : i + 2 = (i + 1) + 1 := by omega
  rw [e, List.set_cons_succ, List.set_cons_succ]

/-- Reading past the two header words lands in the storage suffix
    exactly where the buffer list is read (N4d-iv-b1; the `get?`
    sibling of `header_set_succ`). -/
theorem header_get_succ (l c : BitVec 32) (w : List (BitVec 32))
    (i : Nat) :
    (l :: c :: w)[i + 2]? = w[i]? := by
  cases i with
  | zero => rfl
  | succ _ => rfl

/-- `vgrowSet` lockstep: under the triple pin invariant (matching tag,
    live block, header words plus exactly the buffer words), `vecSet`
    and the header-shifted `memStore` update together (N4d-iv-b1;
    mirrors `vset_lockstep`). -/
theorem vgrowSet_lockstep (m : Mem) (a t : Nat) (b : Vec32)
    (len cap i : Nat) (x : BitVec 32) (blk : Block) (b' : Vec32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true)
    (hdata : blk.data = (BitVec.ofNat 32 len) ::
      (BitVec.ofNat 32 cap) :: b.val)
    (hunfreed : b.freed = false)
    (hset : vecSet b i x = .ok b') :
    ∃ m', memStore m a t (i + 2) x = .ok m' ∧
      memFind m' a = some ⟨t, true, (BitVec.ofNat 32 len) ::
        (BitVec.ofNat 32 cap) :: b'.val⟩ := by
  obtain ⟨hb, _⟩ := vecSet_ok_bound b i x b' hset
  have hset' : vecSet b i x = .ok ⟨b.val.set i x, false⟩ :=
    vecSet_ok b i x hunfreed hb
  rw [hset'] at hset
  cases hset
  show ∃ m', memStore m a t (i + 2) x = .ok m' ∧
    memFind m' a = some ⟨t, true, (BitVec.ofNat 32 len) ::
      (BitVec.ofNat 32 cap) :: (b.val.set i x)⟩
  have hblen : i + 2 < blk.data.length := by rw [hdata]; simp; omega
  have hstore : memStore m a t (i + 2) x =
      .ok ⟨m.next, (a, ⟨blk.tag, blk.live, blk.data.set (i + 2) x⟩) ::
        m.blocks, m.blocks64⟩ := by
    simp [memStore, hfind, htag, hlive, hblen]
  rw [hdata, header_set_succ] at hstore
  refine ⟨_, hstore, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, blk.live, blk.data.set (i + 2) x⟩
  rw [hdata, header_set_succ] at hhit
  simpa only [htag, hlive] using hhit

/-- `vgrowFree` lockstep: under the triple pin invariant, `vecFree`
    and `memFree` consume their tokens together, keeping the header
    words (N4d-iv-b1; mirrors `vfree_lockstep`). -/
theorem vgrowFree_lockstep (m : Mem) (a t : Nat) (b : Vec32)
    (len cap : Nat) (blk : Block) (b' : Vec32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true)
    (hdata : blk.data = (BitVec.ofNat 32 len) ::
      (BitVec.ofNat 32 cap) :: b.val)
    (hunfreed : b.freed = false)
    (hfree : vecFree b = .ok b') :
    ∃ m', memFree m a t = .ok m' ∧
      memFind m' a = some ⟨t, false, (BitVec.ofNat 32 len) ::
        (BitVec.ofNat 32 cap) :: b.val⟩ := by
  have hfree' : b' = ⟨b.val, true⟩ := by
    rw [vecFree_ok b hunfreed] at hfree
    cases hfree
    rfl
  subst hfree'
  show ∃ m', memFree m a t = .ok m' ∧
    memFind m' a = some ⟨t, false, (BitVec.ofNat 32 len) ::
      (BitVec.ofNat 32 cap) :: b.val⟩
  have hmfree : memFree m a t =
      .ok ⟨m.next, (a, ⟨blk.tag, false, blk.data⟩) :: m.blocks,
        m.blocks64⟩ := by
    simp [memFree, hfind, htag, hlive]
  refine ⟨_, hmfree, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, false, blk.data⟩
  simpa only [htag, hdata] using hhit

/-- `boxFree` lockstep: `boxFree` and `memFree` consume their tokens
    together over the single-word block (M2c). -/
theorem vboxFree_lockstep (m : Mem) (a t : Nat) (b : Box32) (blk : Block)
    (b' : Box32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = [b.val])
    (hunfreed : b.freed = false)
    (hfree : boxFree b = .ok b') :
    ∃ m', memFree m a t = .ok m' ∧
      memFind m' a = some ⟨t, false, [b.val]⟩ := by
  have hfree' : b' = ⟨b.val, true⟩ := by
    rw [boxFree_ok b hunfreed] at hfree
    cases hfree
    rfl
  subst hfree'
  show ∃ m', memFree m a t = .ok m' ∧
    memFind m' a = some ⟨t, false, [b.val]⟩
  have hmfree : memFree m a t =
      .ok ⟨m.next, (a, ⟨blk.tag, false, blk.data⟩) :: m.blocks,
        m.blocks64⟩ := by
    simp [memFree, hfind, htag, hlive]
  refine ⟨_, hmfree, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, false, blk.data⟩
  simpa only [htag, hdata] using hhit

/-- `boxFree` consumes the token and updates the binding, freeing the
    single-word block (M2c, any fuel; mirrors `evalStmtFuel_boxFree`). -/
theorem memEvalStmtFuel_boxFree (f : Nat) (x : String) (ρ : Env)
    (m : Mem) (π : Layout) (a t : Nat)
    (b b' : Box32) (ρ' : Env) (m' : Mem)
    (harr : envLookup ρ x = some (.boxVal b))
    (hlay : layoutLookup π x = some (a, t))
    (hfree : boxFree b = .ok b')
    (hmfree : memFree m a t = .ok m')
    (hup : envUpdate ρ x (.boxVal b') = some ρ') :
    memEvalStmtFuel f (.boxFree x) ρ m π =
      .ok ((ρ', m', π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      harr, hlay, hfree, hmfree, hup]

/-- `vrealloc` lockstep: under the pin invariant, `vecRealloc` and
    `memRealloc` resize together with synced state (tag kept, live,
    resized words). -/
theorem vrealloc_lockstep (m : Mem) (a t : Nat) (b : Vec32) (newSize : Nat)
    (blk : Block) (b' : Vec32)
    (hfind : memFind m a = some blk) (htag : blk.tag = t)
    (hlive : blk.live = true) (hdata : blk.data = b.val)
    (hunfreed : b.freed = false)
    (hre : vecRealloc b newSize = .ok b') :
    ∃ m', memRealloc m a t newSize = .ok m' ∧
      memFind m' a = some ⟨t, true, b'.val⟩ := by
  have hre' : vecRealloc b newSize =
      .ok ⟨b.val.take newSize ++
        List.replicate (newSize - b.val.length) 0, false⟩ :=
    vecRealloc_ok b newSize hunfreed
  rw [hre'] at hre
  cases hre
  show ∃ m', memRealloc m a t newSize = .ok m' ∧
    memFind m' a =
      some ⟨t, true, b.val.take newSize ++
        List.replicate (newSize - b.val.length) 0⟩
  have hmre : memRealloc m a t newSize =
      .ok ⟨m.next, (a, ⟨blk.tag, true, blk.data.take newSize ++
        List.replicate (newSize - blk.data.length) 0⟩) :: m.blocks,
        m.blocks64⟩ := by
    simp [memRealloc, hfind, htag, hlive]
  refine ⟨_, hmre, ?_⟩
  have hhit := memFind_cons_hit m.next m.blocks m.blocks64 a
    ⟨blk.tag, true, blk.data.take newSize ++
      List.replicate (newSize - blk.data.length) 0⟩
  simpa only [htag, hdata] using hhit

/-- `vrealloc` statement on memory (any fuel): the size expression runs
    on memory, the value side resizes via `vecRealloc`, the memory side
    via `memRealloc` in lockstep (mirrors `evalStmtFuel_vrealloc`). -/
theorem memEvalStmtFuel_vrealloc (f : Nat) (x : String) (se : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (n : BitVec 32)
    (a t : Addr) (b b' : Vec32) (m' : Mem) (ρ' : Env)
    (hse : memEvalExpr se ρ m π = .ok (.u32 n))
    (harr : envLookup ρ x = some (.vecVal b))
    (hlay : layoutLookup π x = some (a, t))
    (hre : vecRealloc b n.toNat = .ok b')
    (hmre : memRealloc m a t n.toNat = .ok m')
    (hup : envUpdate ρ x (.vecVal b') = some ρ') :
    memEvalStmtFuel f (.vrealloc x se) ρ m π =
      .ok (((ρ', m', π)), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hse, harr, hlay, hre, hmre, hup]

/-! ## N4d-iv-b1 statement agreement (`if_` / `fail` / `vgrowSet` / `vgrowFree`) -/

/-- `if_` on `true` takes the then-branch (any fuel; mirrors
    `evalStmtFuel_if_true`). -/
theorem memEvalStmtFuel_if_true (f : Nat) (c : CExpr) (t e : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b true)) :
    memEvalStmtFuel f (.if_ c t e) ρ m π =
      memEvalStmtFuel f t ρ m π := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h]

/-- `if_` on `false` takes the else-branch (any fuel; mirrors
    `evalStmtFuel_if_false`). -/
theorem memEvalStmtFuel_if_false (f : Nat) (c : CExpr) (t e : CStmt)
    (ρ : Env) (m : Mem) (π : Layout)
    (h : memEvalExpr c ρ m π = .ok (.b false)) :
    memEvalStmtFuel f (.if_ c t e) ρ m π =
      memEvalStmtFuel f e ρ m π := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith, h]

/-- `fail` aborts loudly at any fuel (mirrors `evalStmtFuel_fail`). -/
theorem memEvalStmtFuel_fail (f : Nat) (ρ : Env) (m : Mem) (π : Layout) :
    memEvalStmtFuel f .fail ρ m π = .error .AssertFail := by
  cases f <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]

/-- `vgrowSet` statement on memory (any fuel): the index/value
    expressions run on memory, the value side stores via `vecSet`, the
    memory side via the header-shifted `memStore` in lockstep (mirrors
    `evalStmtFuel_vgrowSet`; the `+ 2` skips the length/capacity
    header words). -/
theorem memEvalStmtFuel_vgrowSet (f : Nat) (x : String) (ie ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (i : BitVec 64) (xv : BitVec 32)
    (a t : Nat) (b b' : Vec32) (len cap : Nat) (m' : Mem) (ρ' : Env)
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 xv))
    (harr : envLookup ρ x = some (.stdVecOwned b len cap))
    (hlay : layoutLookup π x = some (a, t))
    (hset : vecSet b i.toNat xv = .ok b')
    (hmstore : memStore m a t (i.toNat + 2) xv = .ok m')
    (hup : envUpdate ρ x (.stdVecOwned b' len cap) = some ρ') :
    memEvalStmtFuel f (.vgrowSet x ie ve) ρ m π =
      .ok ((ρ', m', π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hi, hv, harr, hlay, hset, hmstore, hup]

/-- `vecSet` statement on memory (any fuel): the index/value
    expressions run on memory, the value side stores via `List.set`,
    the memory side via the snapshot-shifted `memStore` in lockstep
    (mirrors `evalStmtFuel_vecSet`; the `+ 1` skips the length word). -/
theorem memEvalStmtFuel_vecSet (f : Nat) (x : String) (ie ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (i : BitVec 64) (xv : BitVec 32)
    (a t : Nat) (l : List (BitVec 32)) (w : BitVec 32)
    (m' : Mem) (ρ' : Env)
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 xv))
    (hvec : envLookup ρ x = some (.stdVecVal l))
    (hlay : layoutLookup π x = some (a, t))
    (hget : l[i.toNat]? = some w)
    (hmstore : memStore m a t (i.toNat + 1) xv = .ok m')
    (hup : envUpdate ρ x (.stdVecVal (l.set i.toNat xv)) = some ρ') :
    memEvalStmtFuel f (.vecSet x ie ve) ρ m π =
      .ok ((ρ', m', π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hi, hv, hvec, hlay, hget, hmstore, hup]

/-- `vgrowSet` errors propagate (any fuel; mirrors
    `evalStmtFuel_vgrowSet_err`). -/
theorem memEvalStmtFuel_vgrowSet_err (f : Nat) (x : String) (ie ve : CExpr)
    (ρ : Env) (m : Mem) (π : Layout) (i : BitVec 64) (xv : BitVec 32)
    (a t : Nat) (b : Vec32) (len cap : Nat) (e : Panic)
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hv : memEvalExpr ve ρ m π = .ok (.i32 xv))
    (harr : envLookup ρ x = some (.stdVecOwned b len cap))
    (hlay : layoutLookup π x = some (a, t))
    (hset : vecSet b i.toNat xv = .error e) :
    memEvalStmtFuel f (.vgrowSet x ie ve) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      hi, hv, harr, hlay, hset]

/-- `vgrowFree` statement on memory (any fuel): the value side consumes
    via `vecFree`, the memory side via `memFree` in lockstep (mirrors
    `evalStmtFuel_vgrowFree`). -/
theorem memEvalStmtFuel_vgrowFree (f : Nat) (x : String)
    (ρ : Env) (m : Mem) (π : Layout)
    (a t : Nat) (b b' : Vec32) (len cap : Nat) (m' : Mem) (ρ' : Env)
    (harr : envLookup ρ x = some (.stdVecOwned b len cap))
    (hlay : layoutLookup π x = some (a, t))
    (hfree : vecFree b = .ok b')
    (hmfree : memFree m a t = .ok m')
    (hup : envUpdate ρ x (.stdVecOwned b' len cap) = some ρ') :
    memEvalStmtFuel f (.vgrowFree x) ρ m π =
      .ok ((ρ', m', π), .fellThrough) := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      harr, hlay, hfree, hmfree, hup]

/-- `vgrowFree` errors (double-free) propagate (any fuel; mirrors
    `evalStmtFuel_vgrowFree_err`). -/
theorem memEvalStmtFuel_vgrowFree_err (f : Nat) (x : String)
    (ρ : Env) (m : Mem) (π : Layout)
    (a t : Nat) (b : Vec32) (len cap : Nat) (e : Panic)
    (harr : envLookup ρ x = some (.stdVecOwned b len cap))
    (hlay : layoutLookup π x = some (a, t))
    (hfree : vecFree b = .error e) :
    memEvalStmtFuel f (.vgrowFree x) ρ m π = .error e := by
  cases f <;>
    simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith,
      harr, hlay, hfree]

/-- A successful `vecGet` carries its list read + liveness, so the
    mirrored memory load agrees. -/
theorem memLoad_of_vecGet (m : Mem) (a : Addr) (blk : Vec32) (j : Nat)
    (hfind : memFind m a = some ⟨a, true, blk.val⟩)
    (hget : vecGet blk j = .ok (BitVec.ofNat 32 j)) :
    memLoad m a a j = .ok (BitVec.ofNat 32 j) := by
  have hlive_v : blk.freed = false := by
    cases hbf : blk.freed with
    | true => rw [vecGet_freed blk j hbf] at hget; simp at hget
    | false => rfl
  have hgetl : blk.val[j]? = some (BitVec.ofNat 32 j) := by
    match hm : blk.val[j]? with
    | some z =>
      have h2 : vecGet blk j = .ok z := vecGet_ok blk j z hlive_v hm
      have hzy : z = BitVec.ofNat 32 j := by
        rw [h2] at hget
        simpa using hget
      exact congrArg some hzy
    | none =>
      have h2 : vecGet blk j = .error .OOB := vecGet_oob blk j hlive_v hm
      rw [h2] at hget
      simp at hget
  exact memLoad_hit m a a j _ _ hfind rfl rfl hgetl

/-- A live single-word box block reads its value back at index `0`. -/
theorem memLoad_box_hit (m : Mem) (a : Addr) (x : BitVec 32)
    (hfind : memFind m a = some ⟨a, true, [x]⟩) :
    memLoad m a a 0 = .ok x := by
  exact memLoad_hit m a a 0 _ _ hfind rfl rfl rfl

/-- A successful 64-bit `vecGet64` carries its list read + liveness, so
    the mirrored memory load agrees. -/
theorem memLoad64_of_vecGet64 (m : Mem) (a : Addr) (blk : Vec64) (j : Nat)
    (hfind : memFind64 m a = some ⟨a, true, blk.val⟩)
    (hget : vecGet64 blk j = .ok (BitVec.ofNat 64 j)) :
    memLoad64 m a a j = .ok (BitVec.ofNat 64 j) := by
  have hlive_v : blk.freed = false := by
    cases hbf : blk.freed with
    | true => rw [vecGet64_freed blk j hbf] at hget; simp at hget
    | false => rfl
  have hgetl : blk.val[j]? = some (BitVec.ofNat 64 j) := by
    match hm : blk.val[j]? with
    | some z =>
      have h2 : vecGet64 blk j = .ok z := vecGet64_ok blk j z hlive_v hm
      have hzy : z = BitVec.ofNat 64 j := by
        rw [h2] at hget
        simpa using hget
      exact congrArg some hzy
    | none =>
      have h2 : vecGet64 blk j = .error .OOB := vecGet64_oob blk j hlive_v hm
      rw [h2] at hget
      simp at hget
  exact memLoad64_hit m a a j _ _ hfind rfl rfl hgetl

/-- The M3c goal, stated (M3a proves the per-leaf instances above and
    `Transfer` proves `sum` / `vec_alloc`; M3c discharges the general
    fragment): entry-footprint disjointness implies memory/value
    agreement at any fuel. A `Prop`-valued statement, not an axiom —
    nothing trusts it until M3c proves it. -/
def m3c_transfer_statement (f : Func) (args : List Value) (F : Nat) : Prop :=
  oracleNoalias f args → memEvalFuncFuel F f args = evalFuncFuel F f args

/-- M3a memory fuel: its own bound alongside `EVAL_FUEL` (equal value
    today; separate name so M3c can generalize them independently). -/
def MEM_FUEL : Nat := 4096

theorem MEM_FUEL_eq : MEM_FUEL = EVAL_FUEL := rfl

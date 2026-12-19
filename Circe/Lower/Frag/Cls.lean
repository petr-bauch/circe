/-
Circe.Lower.Frag.Cls — cls* switch leaves admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape

namespace Lower

open CirParse CirNorm

/-- A bare `cir.yield` (no operands): region terminator / fallthrough marker. -/
def isBareYield (op : CirOp) : Bool :=
  op.name == "cir.yield" && headPctToks op.head == []

/-- The single `cir.switch`'s case ops (exactly one switch; trailing
    bare yields skipped, anything else fails closed). Strictness
    beyond the old text (which never counts switches) is deliberate:
    post-switch code is dead, so extra switches can only be dead code
    the canonical would silently drop. -/
def switchCases (f : CirFunc) : Option (List CirOp) :=
  match f.allOps.filter (fun op => op.name == "cir.switch") with
  | [sw] =>
    match sw.regions with
    | [r] =>
      let cases := r.ops.filter (fun op => op.name == "cir.case")
      let rest := r.ops.filter (fun op => op.name != "cir.case")
      if rest.all isBareYield then some cases else none
    | _ => none
  | _ => none

/-- Parse a `cir.case` head: kind plus optional `#cir.int<N>` value.
    Only `equal` (single const) and `default` (empty) occur; anything
    else fails closed. -/
def parseCaseHead : List HeadClause → Option (String × Option String)
  | [] => none
  | .tok (.word kind) :: rest =>
    if kind == "default" then some (kind, none)
    else if kind != "equal" then none
    else match findIntConst rest with
    | none => none
    | some n => some (kind, some n)
  -- Heads open with `(equal, …)` / `(default, …)`: skip the delimiter
  -- tokens to the kind word (mirrors the old substring matching).
  | _ :: rest => parseCaseHead rest
where findIntConst : List HeadClause → Option String
  | [] => none
  | .tok (.hash "cir.int") :: .tok .openA :: .tok (.word n) :: _ => some n
  | _ :: rest => findIntConst rest

/-- A `cir.case`'s single body region. -/
def caseBody (op : CirOp) : Option CirRegion :=
  match op.regions with
  | [r] => some r
  | _ => none

/-- Fallthrough-empty region: only bare yields (or nothing at all). -/
def regionIsEmpty (r : CirRegion) : Bool :=
  r.ops.all isBareYield

/-- Region contains `cir.const #cir.int<v>` (render needle, as in the
    old text checks). -/
def regionHasConst (r : CirRegion) (v : String) : Bool :=
  r.ops.any fun op => op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ v ++ ">")

/-- Region contains an op with the given name. -/
def regionHasOp (r : CirRegion) (n : String) : Bool :=
  r.ops.any (fun op => op.name == n)

/-- `cir.case` matches kind + header const, and its body region holds
    a wrapping `cir.add`, the pinned const, and a `cir.return`. -/
def matchCaseAdd (op : CirOp) (kind : String) (hval : Option String)
    (cval : String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    regionHasConst r cval &&
    r.ops.any (fun o => o.name == "cir.add") &&
    regionHasOp r "cir.return"
  | _, _ => false

/-- Default case returning the bare operand (no const). -/
def matchCaseDefaultBare (op : CirOp) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some ("default", none), some r =>
    regionHasOp r "cir.return" &&
    !(r.ops.any (fun o => o.name == "cir.const"))
  | _, _ => false

/-- A `cir.case` with an `assign`-style body: the pinned const, a
    store, and a `cir.break`, but no `cir.return` or `cir.load`. -/
def matchCaseBreak (op : CirOp) (kind : String) (hval : Option String)
    (cval : String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    regionHasConst r cval &&
    regionHasOp r "cir.store" &&
    regionHasOp r "cir.break" &&
    !regionHasOp r "cir.return" &&
    !regionHasOp r "cir.load"
  | _, _ => false

/-- No `default` case. -/
def noDefaultCase (f : CirFunc) : Bool :=
  !(f.allOps.any fun op => op.name == "cir.case" &&
    match parseCaseHead op.head with
    | some ("default", _) => true
    | _ => false)

/-- Number of `cir.break` ops. -/
def countBreaks (f : CirFunc) : Nat :=
  (f.allOps.filter (fun op => op.name == "cir.break")).length

/-- An `alloca` with the given slot name exists. -/
def hasAllocaNamed (f : CirFunc) (nm : String) : Bool :=
  f.allOps.any fun op => op.name == "cir.alloca" &&
    headFirstStr op.head == some nm

/-- A `cir.const #cir.int<v>` exists (any type suffix). -/
def hasConstInt (f : CirFunc) (v : String) : Bool :=
  f.allOps.any fun op => op.name == "cir.const" &&
    containsSubstr (renderHead op.head) ("#cir.int<" ++ v ++ ">")

/-- One `cir.case` matches kind + header const, and its body region
    contains each pinned const plus a `cir.return`. -/
def matchCase (op : CirOp) (kind : String) (hval : Option String)
    (consts : List String) : Bool :=
  op.name == "cir.case" &&
  match parseCaseHead op.head, caseBody op with
  | some (k, hv), some r =>
    k == kind && hv == hval &&
    consts.all (regionHasConst r) &&
    regionHasOp r "cir.return"
  | _, _ => false

/-- Shared exclusions for the threaded switch leaves (mirrors the
    old per-shape lists; `cir.switch`/`cir.case`/`cir.yield` are
    never excluded). -/
def clsExclusions (f : CirFunc) : Bool :=
  !hasNonHeapCallAST f &&
  !hasMallocFreeText f &&
  !containsSubstr (renderNormFunc f) "nsw" &&
  !f.allNames.contains "cir.ternary" &&
  !f.allNames.contains "cir.for" &&
  !f.allNames.contains "cir.if" &&
  !f.allNames.contains "cir.while" &&
  !f.allNames.contains "cir.cond_br" &&
  !f.allNames.contains "cir.ptr_stride" &&
  !f.allNames.contains "cir.get_member" &&
  !f.allNames.contains "cir.break" &&
  !f.allNames.contains "cir.continue" &&
  !f.allNames.contains "cir.mul"

/-- `cls`: one `u32` scrutinee, `u32` return, equality cases on
    `0`/`1` + `default`, const returns `10`/`20`/`30`. -/
def isClsFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      matchCase c0 "equal" (some "0") ["10"] &&
      matchCase c1 "equal" (some "1") ["20"] &&
      matchCase cd "default" none ["30"]
    | _ => false
  | _ => false

/-- `switch_calc` (Phase 2.5): signed `i32` scrutinee, equality
    cases `0`/`1` + default with *computed* bodies (add/mul).
    The lowered if-chain is the canonical fragment body. -/
def isSwitchCalcFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isI32 x.ctype && isI32 f.sig.ret &&
    !hasNonHeapCallAST f && !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    f.allNames.contains "cir.switch" &&
    match switchCases f with
    | some [c0, c1, cd] =>
      matchCase c0 "equal" (some "0") ["10"] &&
      matchCaseAdd c1 "equal" (some "1") "1" &&
      (match parseCaseHead cd.head, caseBody cd with
       | some ("default", none), some r =>
         regionHasOp r "cir.mul" && regionHasOp r "cir.return"
       | _, _ => false)
    | _ => false
  | _ => false

/-- `cls_fall`: like `cls`, but the `case 0` region is empty
    (fallthrough) and both live cases return their pinned consts. -/
def isClsFallFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      (match parseCaseHead c0.head, caseBody c0 with
      | some ("equal", some "0"), some r0 => regionIsEmpty r0
      | _, _ => false) &&
      matchCase c1 "equal" (some "1") ["10"] &&
      matchCase cd "default" none ["30"]
    | _ => false
  | _ => false

/-- `switch_fall` (Step 3.0c): statement-position `i32` switch
    with a stacked empty case and one fallthrough case
    (`case 2` carries no `cir.break` — pinned by its absence);
    computed bodies store into a local. -/
def isSwitchFallFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isI32 x.ctype && isI32 f.sig.ret &&
    !hasNonHeapCallAST f && !hasMallocFreeText f &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    f.allNames.contains "cir.switch" &&
    match switchCases f with
    | some [c0, c1, c2, c3, cd] =>
      (match parseCaseHead c0.head, caseBody c0 with
       | some ("equal", some "0"), some r0 => regionIsEmpty r0
       | _, _ => false) &&
      (match parseCaseHead c1.head, caseBody c1 with
       | some ("equal", some "1"), some r1 =>
         regionHasConst r1 "1" && regionHasOp r1 "cir.add" &&
         regionHasOp r1 "cir.break"
       | _, _ => false) &&
      (match parseCaseHead c2.head, caseBody c2 with
       | some ("equal", some "2"), some r2 =>
         regionHasConst r2 "10" && regionHasOp r2 "cir.add" &&
         !regionHasOp r2 "cir.break"
       | _, _ => false) &&
      (match parseCaseHead c3.head, caseBody c3 with
       | some ("equal", some "3"), some r3 =>
         regionHasConst r3 "100" && regionHasOp r3 "cir.add" &&
         regionHasOp r3 "cir.break"
       | _, _ => false) &&
      (match parseCaseHead cd.head, caseBody cd with
       | some ("default", none), some r =>
         regionHasOp r "cir.mul" && regionHasOp r "cir.break"
       | _, _ => false)
    | _ => false
  | _ => false

/-- `cls_dense`: one `u32` scrutinee, `u32` return, equality cases on
    `0`..`7` + `default`, const returns `0`/`10`/…/`70`/`80`. -/
def isClsDenseFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 0 &&
    match switchCases f with
    | some [c0, c1, c2, c3, c4, c5, c6, c7, cd] =>
      matchCase c0 "equal" (some "0") ["0"] &&
      matchCase c1 "equal" (some "1") ["10"] &&
      matchCase c2 "equal" (some "2") ["20"] &&
      matchCase c3 "equal" (some "3") ["30"] &&
      matchCase c4 "equal" (some "4") ["40"] &&
      matchCase c5 "equal" (some "5") ["50"] &&
      matchCase c6 "equal" (some "6") ["60"] &&
      matchCase c7 "equal" (some "7") ["70"] &&
      matchCase cd "default" none ["80"]
    | _ => false
  | _ => false

/-- `cls_add`: two `u32`s (scrutinee + operand), `u32` return,
    wrapping adds in cases `0`/`1`, bare-operand default. -/
def isClsAddFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x, y] =>
    isU32 x.ctype && isU32 y.ctype && isU32 f.sig.ret &&
    clsExclusions f &&
    arithOpCountAST f == 2 &&
    match switchCases f with
    | some [c0, c1, cd] =>
      matchCaseAdd c0 "equal" (some "0") "1" &&
      matchCaseAdd c1 "equal" (some "1") "2" &&
      matchCaseDefaultBare cd
    | _ => false
  | _ => false


/-- `cls_break`: one `u32` scrutinee, `u32` return, two equality cases
    writing the result slot and exiting via `cir.break`, with an
    epilogue returning the `99`-initialized local (fused: the
    threaded machine has no assign-regions). -/
def isClsBreakFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [x] =>
    isU32 x.ctype && isU32 f.sig.ret &&
    !hasNonHeapCallAST f &&
    !hasMallocFreeText f &&
    !containsSubstr (renderNormFunc f) "nsw" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.for" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.ptr_stride" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.continue" &&
    !f.allNames.contains "cir.mul" &&
    match switchCases f with
    | some [c0, c1] =>
      matchCaseBreak c0 "equal" (some "0") "10" &&
      matchCaseBreak c1 "equal" (some "1") "20" &&
      noDefaultCase f &&
      countBreaks f == 2 &&
      hasAllocaNamed f "r" &&
      hasConstInt f "99"
    | _ => false
  | _ => false

end Lower

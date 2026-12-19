/-
Circe.Lower — compositional CIR → CoreIR lowering entry (Step 2).

`lowerFunc` runs the safety pre-pass (byte-identical rejections),
then the allowlist, then the slot-machine lowering:
- allowlisted shapes (2.1: `addFunc`/`incrFunc`/`chooseFunc`
  families; 2.2: `methodSumFunc`/`pointSumRefFunc`/`translateFunc`
  struct shapes; 2.3: `wrPairFunc`; 2.4: `condPairFunc`;
  2.5: `add64Func`/`addu64Func`;
  2.6: N6 leaves (`negFunc`/`sdivFunc`/u32 bitwise);
  2.7: `addCallerFunc` + singleRef `incr`;
  2.8: `add3Func`; 2.9: reborrow leaves;
  2.10: M2b leaves (fused); 2.11: `accTwoFunc`;
  2.12: `scopeEarlyFunc` + fused `moveAccFunc`;
  2.13: reject parity; 2.14: `cls*` switch leaves;
  2.15: fused `boxThroughFunc` (M2c);
  2.16: fused `sumFunc` / `sumTwoFunc` + threaded `sumCallerFunc`;
  2.17: fused S3a loops (`nestedFunc` / `skipFunc` / `findEqFunc`);
  2.18: fused N4d-i array (`arrayRefFunc` / `arrayAtFunc` / `arraySumFunc`);
  2.19: fixed `incr` sig (bare L-ptr `conc_incr_racy`);
  2.20: K2 `xor_n` writer loop (fused `xorNFunc`, first `arrSet`/`idxu`);
  2.21: N9 `std::array<uint32_t, 4>` sort (fused leaves + `insertion_sort`);
  2.22: N9b 8-word monomorph (fused `insertion_sort8` + closed entry);
  2.23: crypto trio (fused `chacha20_block` / `sha256` / `chacha20_encrypt`);
  2.24: S1 alias entries (fused `alias_cond` / `alias_cond2` / `alias_both`);
  2.25: span reads (`spanExtent` / `spanSize` / `spanIndex` / `span_sum`);
  2.26: vec read path (fused leaves + `vec_at_one` / `vec_at_sum` / `vec_read_sum` / `vec_at_set`))
  lower to byte-identical `Func`s (proved by the dual-run suite).
- anything else (or any unhandled construct inside) fails closed
  with the generic out-of-subset rejection — never a silent
  mis-model. In particular the old gate's silent dropping of dead
  code with dataflow effects (e.g. stray `cir.cmp`) becomes a loud
  rejection here.

`lowerModule` threads oracle facts like `validateModule` (same
wiring rules: per-def lookup, synthetic `unknown` for single-ref /
single-pointer entries, wiring-error otherwise). The call-graph
fixpoint over callees is 2.4; until then multi-def modules lower
each definition independently.
-/
import Circe.Lower.Safety
import Circe.Lower.Sig
import Circe.Lower.Body
import Circe.Lower.Frag
import Circe.Validator.Features
import Circe.Oracle

namespace Lower

open CirParse

open CirParse

/-- Generic fallback: the exact old message for admitted-by-nothing. -/
def genericFallback (name : String) : Rejection :=
  let message :=
    s!"out-of-subset: function '{name}' is not in the admitted Phase-4 fragment (see `matchFrag` contract in `Circe.Emit`)"
  { func := name, code := .outOfSubset, message }

/-- The admission allowlist as a table: every family the slot
    machine lowers, each checked on the AST exactly as the old gate
    checks it on text. One predicate per family, first match wins
    (same order as the old `||` chain; predicates are disjoint so
    order is documentary). New families append an entry instead of
    extending the chain. (The M2b leaves are fused separately in
    `lowerFunc`, not threaded through the machine.) -/
def lowerableLeafTable : List (CirFunc → Bool) := [
  isAddFrag, isAddZeroFrag, isMaxFrag, isAbsFrag, isClampFrag, isIncrFrag, isChooseFrag,
  isMethodSumFrag, isPointSumRefFrag, isTwiceSumFrag, isTranslateFrag, isTripleSumFrag,
  isWrPairFrag, isCondPairFrag,
  isAdd64Frag, isAddu64Frag,
  isNegFrag, isSdivFrag, isSremFrag, isGcdFrag, isAddI8Frag,
  isBitwiseFrag "cir.xor", isBitwiseFrag "cir.and",
  isBitwiseFrag "cir.or", isShlFrag, isShrFrag,
  isAddCallerFrag, isAdd3Frag,
  isReborrowFrag, isReborrow34Frag,
  isAccTwoFrag, isGuardGetFrag, isScopeEarlyFrag, isMoveAccFrag,
  isClsFrag, isSwitchCalcFrag, isSwitchFallFrag, isClsFallFrag, isClsDenseFrag, isClsAddFrag,
  isClsBreakFrag, isBoxThroughFrag,
  isSumFrag, isSumBreakFrag, isSumContinueFrag, isFindFirstFrag, isSumDoFrag, isCountEqFrag, isSumTwoFrag, isSumCallerFrag,
  isNestedFrag, isSkipFrag, isFindEqFrag,
  isArrayRefFrag, isArrayAtFrag, isArraySumFrag, isBagRefFrag, isArrPt0XFrag, isCursorDerefFrag, isCursorSumFrag, isCursorFillFrag, isArrPtAtXFrag, isArrPtAtYFrag,
  isXorNFrag, isScaleFrag,
  isArrayAtU32_8Frag, isInsertionSort8Frag, isArraySortSum8Frag,
  isArrayRefU32Frag, isArrayAtU32Frag, isInsertionSortFrag,
  isArraySortSumFrag,
  isChachaBlockFrag, isSha256Frag, isChacha20EncryptFrag,
  isAliasCondFrag, isAliasCond2Frag, isAliasBothFrag, isAliasObserveFrag,
  isStdVecSizeFrag, isStdVecIndexFrag, isStdVecIndex64Frag, isStdVecRangeCheckFrag,
  isStdVecAtFrag, isVecAtOneFrag, isVecAtSumFrag, isV64SizeFrag, isV64AtFrag,
  isVecPtAtXFrag, isVecPtAtYFrag, isIterDerefFrag, isIterNextDerefFrag,
  isVecReadSumFrag, isVecRangeSumFrag, isVecAtSetFrag,
  isSpanExtentFrag, isSpanSizeFrag, isSpanIndexFrag,
  isSpanSumFrag,
  isViewBeginFrag, isViewEndFrag, isViewSizeFrag,
  isViewAtFrag, isViewSumFrag, isIniLookupFrag,
  isOptHasFrag, isOptGetFrag, isOptHasValueFrag,
  isOptImplGetFrag, isOptDerefOpFrag, isOptValueOpFrag,
  isOptThrowFrag, isOptDerefFrag, isOptValueFrag,
  isVecBinarySearchFrag, isVecFindFrag, isVecMismatchFrag,
  isVecSearchFrag, isVecTwoSumFrag, isVecKadaneFrag,
  isMatAtFrag, isVecMarkCountFrag, isVecStackPushFrag,
  isVecMinIndexFrag, isVecSelectionSortFrag,
  isVecRemoveFrag, isVecPartialSumFrag, isVecTransformAddFrag,
  isVecPartitionFrag, isVecCopyIfFrag, isVecReverseCopyFrag,
  isVecReverseFrag, isVecSegReverseFrag, isVecRotateFrag,
  isVecUnionFrag, isVecDifferenceFrag, isVecIntersectFrag,
  isVecMergeIntoFrag, isVecMergeRunsFrag, isVecMergeSortFrag,
  isVecPartitionCopyFrag, isVecUniqueFrag, isVecUniqueCopyFrag,
  isVecQuicksortFrag, isVecDfsFrag, isVecBfsFrag,
  isVecDijkstraFrag, isVecHeapSortFrag,
  isLinkedReverseFrag, isListLengthFrag, isListFindFrag,
  isListCopyFrag, isListClearFrag, isListEraseFrag,
  isListFilterFrag, isListMiddleFrag, isListUniqueFrag,
  isListSortedInsertFrag, isListRotateLeftFrag, isPushFrontFrag,
  isBstSearchFrag, isBstInsertFrag, isBstInorderFrag,
  isStdVecEmptyCtorFrag, isStdVecUnitFrag, isStdVecDtorFrag,
  isStdVecDestroyNoopFrag, isStdVecDestroyPtrFrag, isStdVecGetTpFrag,
  isStdVecDiffMaxFrag, isStdVecMaxFrag, isStdVecMinFrag,
  isStdVecCheckLenFrag, isStdVecBeginFrag, isStdVecEndFrag,
  isStdVecBackFrag, isStdVecIterIdFrag, isStdVecMinusElFrag,
  isStdVecMinusFrag, isStdVecPlusElFrag, isStdVecIterEqFrag,
  isStdVecIterNeFrag, isStdVecAllocFrag, isStdVecDeallocFrag,
  isStdVecDeallocGuardFrag, isStdVecConstructFrag, isStdVecRelocFrag,
  isStdVecGrowCapacityFrag, isStdVecShiftBackFrag, isStdVecShiftDownFrag,
  isListAppendFrag, isListMergeFrag, isListRevFrag,
  isCharVecRangeCheckFrag, isCharVecAtFrag, isCharVecAtMutFrag,
  isCharMarkCountFrag, isCharVecIndexFrag,
  isIniLookupOrFrag, isIniLookupGet2Frag,
  isVecAllocEntryFrag, isVecCopySumEntryFrag,
  isVecAllocU64EntryFrag, isVecReallocEntryFrag,
  isUseAddFrag, isUseNsAddFrag, isUseTadd32Frag, isUseTadd64Frag, isDelegateConstFrag,
  isStdVecReallocInsertFrag, isStdVecEmplaceBackFrag, isStdVecPushBackFrag,
  isVecPushSumEntryFrag, isStdVecReserveFrag, isVecReserveSumEntryFrag,
  isStdVecInsertAuxFrag, isStdVecInsertRvalFrag, isStdVecInsertFrag,
  isVecInsertSumEntryFrag, isStdVecEraseCoreFrag, isStdVecEraseFrag,
  isVecEraseSumEntryFrag, isDfsGrowFrag,
]

/-- The admission allowlist: every family the slot machine lowers,
    each checked on the AST exactly as the old gate checks it on
    text. (The M2b leaves are fused separately in `lowerFunc`, not
    threaded through the machine.) -/
def isLowerableLeaf (f : CirFunc) : Bool :=
  lowerableLeafTable.any (fun p => p f)

/-- An M2b leaf shape (fused emission, never threaded). -/
def isAccLeaf (f : CirFunc) : Bool :=
  isAccCtorFrag f || isAccAddFrag f || isAccGetFrag f || isAccDtorFrag f ||
  isAccMoveCtorFrag f

/-! ## Phase 2.1: `sum` canonicalisation

The generic slot machine lowers spelling variants of `sum_array`
(rename locals/params, a dead literal local, a hoisted element
temporary) to alpha/let variants of the canonical body, which the
emitter's exact `sum` matcher refuses. These helpers canonicalise
a lowered `sum` body back to the canonical shape (positional
renaming, dead literal `let_` drop, single-use `let_` inline in
the loop body), fail-closed: any shape the decomposition does not
recognise exactly is left unchanged (and still emit-rejects
loudly). Scoped to `isSumFrag` functions in `lowerBodyNames`; the
canonical body is a fixed point, so tuned goldens do not move. -/

/-- Leading `let_` chain of a `seq` nest, plus the remaining stmt. -/
def sumSeqLets : CStmt → List (String × CType × CExpr) × CStmt
  | .seq (.let_ n ty e) rest =>
      let (ls, s) := sumSeqLets rest
      ((n, ty, e) :: ls, s)
  | s => ([], s)

/-- Flatten a `seq` nest into statements. -/
def sumSeqStmts : CStmt → List CStmt
  | .seq a b => sumSeqStmts a ++ sumSeqStmts b
  | s => [s]

/-- Variable occurrences in the small expression fragment the
    canonicaliser rewrites; `none` outside it (fail-closed). -/
def sumVars : CExpr → Option (List String)
  | .var v => some [v]
  | .lit _ => some []
  | .uadd a b => do let xs ← sumVars a; let ys ← sumVars b; pure (xs ++ ys)
  | .add a b => do let xs ← sumVars a; let ys ← sumVars b; pure (xs ++ ys)
  | .ult a b => do let xs ← sumVars a; let ys ← sumVars b; pure (xs ++ ys)
  | .ueq a b => do let xs ← sumVars a; let ys ← sumVars b; pure (xs ++ ys)
  | .une a b => do let xs ← sumVars a; let ys ← sumVars b; pure (xs ++ ys)
  | .idx _ i => sumVars i
  | .tif c t e => do
      let xs ← sumVars c; let ys ← sumVars t; let zs ← sumVars e
      pure (xs ++ ys ++ zs)
  | _ => none

/-- Substitute a variable in the small fragment; `none` outside it. -/
def sumSubst : CExpr → String → CExpr → Option CExpr
  | .var v, x, e => some (if v == x then e else .var v)
  | .lit l, _, _ => some (.lit l)
  | .uadd a b, x, e => do
      let a' ← sumSubst a x e; let b' ← sumSubst b x e; pure (.uadd a' b')
  | .add a b, x, e => do
      let a' ← sumSubst a x e; let b' ← sumSubst b x e; pure (.add a' b')
  | .ult a b, x, e => do
      let a' ← sumSubst a x e; let b' ← sumSubst b x e; pure (.ult a' b')
  | .ueq a b, x, e => do
      let a' ← sumSubst a x e; let b' ← sumSubst b x e; pure (.ueq a' b')
  | .une a b, x, e => do
      let a' ← sumSubst a x e; let b' ← sumSubst b x e; pure (.une a' b')
  | .idx a i, x, e =>
      if a == x then none
      else do let i' ← sumSubst i x e; pure (.idx a i')
  | .tif c t f, x, e => do
      let c' ← sumSubst c x e; let t' ← sumSubst t x e; let f' ← sumSubst f x e
      pure (.tif c' t' f')
  | _, _, _ => none

/-- Process loop-body leading `let_`s: drop unused literal lets,
    inline single-use lets, fail otherwise. `roles` are the names
    a loop-body let may not shadow. -/
def canonLoopLets (roles : List String) :
    List (String × CType × CExpr) → CExpr → CExpr → Option (CExpr × CExpr)
  | [], ae, ie => some (ae, ie)
  | (v, _, e) :: rest, ae, ie =>
    if roles.contains v then none
    else do
      let xs ← sumVars ae
      let ys ← sumVars ie
      let uses := (xs ++ ys).count v
      if uses == 0 then
        match e with
        | .lit _ => canonLoopLets roles rest ae ie
        | _ => none
      else if uses == 1 then do
        let ae' ← sumSubst ae v e
        let ie' ← sumSubst ie v e
        canonLoopLets roles rest ae' ie'
      else none

/-- Pairwise-distinct variable names. -/
def sumNodup : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && sumNodup xs

/-- Canonicalise a lowered `sum` body; `none` = leave unchanged. -/
def canonSumBody (body : CStmt) : Option CStmt := do
  let (lets, rest) := sumSeqLets body
  let (cond, loopBody, acc) ← match rest with
    | .seq (.while_ c b) (.return_ (.var a)) => some (c, b, a)
    | _ => none
  let (idxv, lenv) ← match cond with
    | .ult (.var i) (.var n) => some (i, n)
    | _ => none
  let (loopLets, loopRest) := sumSeqLets loopBody
  let (accT, accE0, idxT, idxE0) ← match sumSeqStmts loopRest with
    | [.assign aT ae, .assign iT ie] => some (aT, ae, iT, ie)
    | _ => none
  if !(accT == acc && idxT == idxv) then none else pure ()
  let (accE, idxE) ← canonLoopLets [acc, idxv, lenv] loopLets accE0 idxE0
  let arr ← match accE with
    | .uadd (.var a1) (.idx arrN (.var i1)) =>
        if a1 == acc && i1 == idxv then some arrN else none
    | _ => none
  if !sumNodup [acc, idxv, lenv, arr] then none else pure ()
  let (one, tyAcc, s0) ← match idxE, lets.find? (fun l => l.1 == acc) with
    | .uadd (.var i1) (.lit (.u32 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv then some (n1, ty, n0) else none
    | .uadd (.var i1) (.lit (.u64 n1)), some (_, ty, .lit (.u32 n0)) =>
        -- Phase 2.2: in-body `i = i + 1` on the `size_t` slot
        -- lowers with a `u64` literal against the narrowed `u32`
        -- slot; value-verified 1, rebuilt as the canonical `u32`.
        if i1 == idxv && n1.toNat == 1 then
          some (BitVec.ofNat 32 1, ty, n0) else none
    | _, _ => none
  let (tyIdx, i0) ← match lets.find? (fun l => l.1 == idxv) with
    | some (_, ty, .lit (.u32 n0)) => some (ty, n0)
    | _ => none
  if one.toNat != 1 || s0.toNat != 0 || i0.toNat != 0 then none else pure ()
  if !sumNodup (lets.map (·.1)) then none else pure ()
  if lets.any (fun l => !(l.1 == acc || l.1 == idxv ||
      (match l.2.2 with | .lit _ => !(l.1 == lenv || l.1 == arr) | _ => false)))
    then none else pure ()
  pure (.seq (.let_ "s" tyAcc (.lit (.u32 s0)))
    (.seq (.let_ "i" tyIdx (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
        (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
          (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
        (.return_ (.var "s")))))


/-- Loop-body leading `let_`s for the three-expression break-loop
    shape (`canonSumBreakBody`): like `canonLoopLets`, with the
    sentinel condition substituted too. -/
def canonBreakLoopLets (roles : List String) :
    List (String × CType × CExpr) → CExpr → CExpr → CExpr →
      Option (CExpr × CExpr × CExpr)
  | [], se, ae, ie => some (se, ae, ie)
  | (v, _, e) :: rest, se, ae, ie =>
    if roles.contains v then none
    else do
      let xs ← sumVars se
      let ys ← sumVars ae
      let zs ← sumVars ie
      let uses := (xs ++ ys ++ zs).count v
      if uses == 0 then
        match e with
        | .lit _ => canonBreakLoopLets roles rest se ae ie
        | _ => none
      else if uses == 1 then do
        let se' ← sumSubst se v e
        let ae' ← sumSubst ae v e
        let ie' ← sumSubst ie v e
        canonBreakLoopLets roles rest se' ae' ie'
      else none

/-- Canonicalise a lowered `sum_break` body; `none` = leave
    unchanged. Mirrors `canonSumBody` with the sentinel
    `if (a[i] == 0) break;` statement pinned (zero verified). -/
def canonSumBreakBody (body : CStmt) : Option CStmt := do
  let (lets, rest) := sumSeqLets body
  let (cond, loopBody, acc) ← match rest with
    | .seq (.while_ c b) (.return_ (.var a)) => some (c, b, a)
    | _ => none
  let (idxv, lenv) ← match cond with
    | .ult (.var i) (.var n) => some (i, n)
    | _ => none
  let (loopLets, loopRest) := sumSeqLets loopBody
  let (sentE0, accT, accE0, idxT, idxE0) ← match sumSeqStmts loopRest with
    | [.if_ se .break_ .skip, .assign aT ae, .assign iT ie] =>
        some (se, aT, ae, iT, ie)
    | _ => none
  if !(accT == acc && idxT == idxv) then none else pure ()
  let (sentE, accE, idxE) ←
    canonBreakLoopLets [acc, idxv, lenv] loopLets sentE0 accE0 idxE0
  let (arrS, z) ← match sentE with
    | .ueq (.idx arrN (.var i1)) (.lit (.u32 z0)) =>
        if i1 == idxv then some (arrN, z0) else none
    | _ => none
  if z.toNat != 0 then none else pure ()
  let arr ← match accE with
    | .uadd (.var a1) (.idx arrN (.var i1)) =>
        if a1 == acc && i1 == idxv && arrN == arrS then some arrN else none
    | _ => none
  if !sumNodup [acc, idxv, lenv, arr] then none else pure ()
  let (one, tyAcc, s0) ← match idxE, lets.find? (fun l => l.1 == acc) with
    | .uadd (.var i1) (.lit (.u32 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv then some (n1, ty, n0) else none
    | .uadd (.var i1) (.lit (.u64 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv && n1.toNat == 1 then
          some (BitVec.ofNat 32 1, ty, n0) else none
    | _, _ => none
  let (tyIdx, i0) ← match lets.find? (fun l => l.1 == idxv) with
    | some (_, ty, .lit (.u32 n0)) => some (ty, n0)
    | _ => none
  if one.toNat != 1 || s0.toNat != 0 || i0.toNat != 0 then none else pure ()
  if !sumNodup (lets.map (·.1)) then none else pure ()
  if lets.any (fun l => !(l.1 == acc || l.1 == idxv ||
      (match l.2.2 with | .lit _ => !(l.1 == lenv || l.1 == arr) | _ => false)))
    then none else pure ()
  pure (.seq (.let_ "s" tyAcc (.lit (.u32 s0)))
    (.seq (.let_ "i" tyIdx (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
        (.seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 z)))
                .break_ .skip)
          (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                (.assign "i" (.uadd (.var "i") (.lit (.u32 one)))))))
        (.return_ (.var "s")))))


/-- Canonicalise a lowered `gcd` body (ternary statement-form
    artifact + value `callRet` self-call) to the canonical
    `callProg` shape; `none` = leave unchanged. Zero literals
    are value-verified; applied only under `isGcdFrag`. -/
def canonGcdBody (body : CStmt) : Option CStmt := do
  let (av, bv, tv, dv) ← match body with
    | .seq (.if_ (.ueq (.var b1) (.lit (.i32 z))) .skip
            (.seq (.let_ tv _ (.srem (.var a1) (.var b2)))
                  (.callRet dv _ [b3, t3])))
        (.if_ (.ueq (.var b4) (.lit (.i32 z2))) (.return_ (.var a2))
              (.return_ (.var d2))) =>
        if b2 == b1 && b3 == b1 && t3 == tv && b4 == b1 && z.toNat == 0 &&
            z2.toNat == 0 && a2 == a1 && d2 == dv && a1 != b1
        then some (a1, b1, tv, dv) else none
    | _ => none
  pure (.if_ (.ueq (.var "b") (.lit (.i32 0#32))) (.return_ (.var "a"))
    (.seq (.let_ "t" (.i 32) (.srem (.var "a") (.var "b")))
          (.seq (.callProg "s" "gcd" ["b", "t"]) (.return_ (.var "s")))))


/-- Canonicalise a lowered `sum_continue` body; mirrors
    `canonSumBreakBody` with the continue branch (step, then
    `continue`) pinned. -/
def canonSumContinueBody (body : CStmt) : Option CStmt := do
  let (lets, rest) := sumSeqLets body
  let (cond, loopBody, acc) ← match rest with
    | .seq (.while_ c b) (.return_ (.var a)) => some (c, b, a)
    | _ => none
  let (idxv, lenv) ← match cond with
    | .ult (.var i) (.var n) => some (i, n)
    | _ => none
  let (loopLets, loopRest) := sumSeqLets loopBody
  let (sentE0, accT, accE0, idxT, idxE0, idxT2, idxE2) ←
    match sumSeqStmts loopRest with
    | [.if_ se (.seq (.assign iT ie) .continue_) .skip,
       .assign aT ae, .assign iT2 ie2] =>
        some (se, aT, ae, iT, ie, iT2, ie2)
    | _ => none
  if !(accT == acc && idxT == idxv && idxT2 == idxv && idxE0 == idxE2)
    then none else pure ()
  let (sentE, accE, idxE) ←
    canonBreakLoopLets [acc, idxv, lenv] loopLets sentE0 accE0 idxE0
  let (arrS, z) ← match sentE with
    | .ueq (.idx arrN (.var i1)) (.lit (.u32 z0)) =>
        if i1 == idxv then some (arrN, z0) else none
    | _ => none
  if z.toNat != 0 then none else pure ()
  let arr ← match accE with
    | .uadd (.var a1) (.idx arrN (.var i1)) =>
        if a1 == acc && i1 == idxv && arrN == arrS then some arrN else none
    | _ => none
  if !sumNodup [acc, idxv, lenv, arr] then none else pure ()
  let (one, tyAcc, s0) ← match idxE, lets.find? (fun l => l.1 == acc) with
    | .uadd (.var i1) (.lit (.u32 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv then some (n1, ty, n0) else none
    | .uadd (.var i1) (.lit (.u64 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv && n1.toNat == 1 then
          some (BitVec.ofNat 32 1, ty, n0) else none
    | _, _ => none
  let (tyIdx, i0) ← match lets.find? (fun l => l.1 == idxv) with
    | some (_, ty, .lit (.u32 n0)) => some (ty, n0)
    | _ => none
  if one.toNat != 1 || s0.toNat != 0 || i0.toNat != 0 then none else pure ()
  if !sumNodup (lets.map (·.1)) then none else pure ()
  if lets.any (fun l => !(l.1 == acc || l.1 == idxv ||
      (match l.2.2 with | .lit _ => !(l.1 == lenv || l.1 == arr) | _ => false)))
    then none else pure ()
  pure (.seq (.let_ "s" tyAcc (.lit (.u32 s0)))
    (.seq (.let_ "i" tyIdx (.lit (.u32 i0)))
      (.seq (.while_ (.ult (.var "i") (.var "n"))
        (.seq (.if_ (.ueq (.idx "a" (.var "i")) (.lit (.u32 z)))
                (.seq (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))
                      .continue_)
                .skip)
          (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
                (.assign "i" (.uadd (.var "i") (.lit (.u32 one)))))))
        (.return_ (.var "s")))))


/-- Canonicalise a lowered `sum_do` body; mirrors `canonSumBody`
    with the `cir.do` loop form (body runs once unconditionally). -/
def canonSumDoBody (body : CStmt) : Option CStmt := do
  let (lets, rest) := sumSeqLets body
  let (cond, loopBody, acc) ← match rest with
    | .seq (.doWhile_ c b) (.return_ (.var a)) => some (c, b, a)
    | _ => none
  let (idxv, lenv) ← match cond with
    | .ult (.var i) (.var n) => some (i, n)
    | _ => none
  let (loopLets, loopRest) := sumSeqLets loopBody
  let (accT, accE0, idxT, idxE0) ← match sumSeqStmts loopRest with
    | [.assign aT ae, .assign iT ie] => some (aT, ae, iT, ie)
    | _ => none
  if !(accT == acc && idxT == idxv) then none else pure ()
  let (accE, idxE) ← canonLoopLets [acc, idxv, lenv] loopLets accE0 idxE0
  let arr ← match accE with
    | .uadd (.var a1) (.idx arrN (.var i1)) =>
        if a1 == acc && i1 == idxv then some arrN else none
    | _ => none
  if !sumNodup [acc, idxv, lenv, arr] then none else pure ()
  let (one, tyAcc, s0) ← match idxE, lets.find? (fun l => l.1 == acc) with
    | .uadd (.var i1) (.lit (.u32 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv then some (n1, ty, n0) else none
    | .uadd (.var i1) (.lit (.u64 n1)), some (_, ty, .lit (.u32 n0)) =>
        if i1 == idxv && n1.toNat == 1 then
          some (BitVec.ofNat 32 1, ty, n0) else none
    | _, _ => none
  let (tyIdx, i0) ← match lets.find? (fun l => l.1 == idxv) with
    | some (_, ty, .lit (.u32 n0)) => some (ty, n0)
    | _ => none
  if one.toNat != 1 || s0.toNat != 0 || i0.toNat != 0 then none else pure ()
  if !sumNodup (lets.map (·.1)) then none else pure ()
  if lets.any (fun l => !(l.1 == acc || l.1 == idxv ||
      (match l.2.2 with | .lit _ => !(l.1 == lenv || l.1 == arr) | _ => false)))
    then none else pure ()
  pure (.seq (.let_ "s" tyAcc (.lit (.u32 s0)))
    (.seq (.let_ "i" tyIdx (.lit (.u32 i0)))
      (.seq (.doWhile_ (.ult (.var "i") (.var "n"))
        (.seq (.assign "s" (.uadd (.var "s") (.idx "a" (.var "i"))))
          (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
        (.return_ (.var "s")))))


/-- Canonicalise a lowered `find_first` body; mirrors
    `canonSumContinueBody` with the early-return sentinel pinned
    (return the index at the first nonzero, else step; tail
    return is the bound). -/
def canonFindFirstBody (body : CStmt) : Option CStmt := do
  let (lets, rest) := sumSeqLets body
  let (cond, loopBody, retv) ← match rest with
    | .seq (.while_ c b) (.return_ (.var r)) => some (c, b, r)
    | _ => none
  let (idxv, lenv) ← match cond with
    | .ult (.var i) (.var n) => some (i, n)
    | _ => none
  if !(retv == lenv) then none else pure ()
  let (loopLets, loopRest) := sumSeqLets loopBody
  let (sentE0, retE0, idxT, idxE0) ←
    match sumSeqStmts loopRest with
    | [.if_ se (.return_ re) .skip, .assign iT ie] =>
        some (se, re, iT, ie)
    | _ => none
  if !(idxT == idxv) then none else pure ()
  let (sentE, retE, idxE) ←
    canonBreakLoopLets [idxv, lenv] loopLets sentE0 retE0 idxE0
  let (arr, z) ← match sentE with
    | .une (.idx arrN (.var i1)) (.lit (.u32 z0)) =>
        if i1 == idxv then some (arrN, z0) else none
    | _ => none
  match retE with
    | .var r1 => if !(r1 == idxv) then none else pure ()
    | _ => none
  if z.toNat != 0 then none else pure ()
  if !sumNodup [idxv, lenv, arr] then none else pure ()
  let one ← match idxE with
    | .uadd (.var i1) (.lit (.u32 n1)) =>
        if i1 == idxv then some n1 else none
    | .uadd (.var i1) (.lit (.u64 n1)) =>
        if i1 == idxv && n1.toNat == 1 then
          some (BitVec.ofNat 32 1) else none
    | _ => none
  let (tyIdx, i0) ← match lets.find? (fun l => l.1 == idxv) with
    | some (_, ty, .lit (.u32 n0)) => some (ty, n0)
    | _ => none
  if one.toNat != 1 || i0.toNat != 0 then none else pure ()
  if !sumNodup (lets.map (·.1)) then none else pure ()
  if lets.any (fun l => !(l.1 == idxv ||
      (match l.2.2 with | .lit _ => !(l.1 == lenv || l.1 == arr) | _ => false)))
    then none else pure ()
  pure (.seq (.let_ "i" tyIdx (.lit (.u32 i0)))
    (.seq (.while_ (.ult (.var "i") (.var "n"))
      (.seq (.if_ (.une (.idx "a" (.var "i")) (.lit (.u32 z)))
              (.return_ (.var "i")) .skip)
        (.assign "i" (.uadd (.var "i") (.lit (.u32 one))))))
      (.return_ (.var "n"))))


/-- Canonicalise a lowered `add_i8` body (cast temps + truncation
    wrap) to the canonical wrapped-add shape; `none` = leave
    unchanged. The inner wraps are dropped: fragment inputs are
    contracted sign-extended `s8` words, where wrap is identity. -/
def canonAddI8Body (body : CStmt) : Option CStmt := do
  let _ ← match body with
    | .seq (.let_ t1 _ (.i8wrap (.var a1)))
        (.seq (.let_ t2 _ (.i8wrap (.var b1)))
          (.seq (.let_ t3 _ (.add (.var x1) (.var x2)))
            (.return_ (.i8wrap (.var x3))))) =>
        if x1 == t1 && x2 == t2 && x3 == t3 && a1 != b1
        then some () else none
    | _ => none
  pure (.return_ (.i8wrap (.add (.var "a") (.var "b"))))


/-- Phase 2.3: canonicalise `(a + 0) + b` to the canonical `add`
    body: inline the temp `let_`, strip the identity addend
    (value-verified `0`). Fail-closed: any other shape is left
    unchanged (and emit-rejects loudly downstream). -/
def canonAddZeroBody (body : CStmt) : Option CStmt := do
  let stripZero : CExpr → Option String := fun e =>
    match e with
    | .add (.var x) (.lit (.i32 n)) => if n.toNat == 0 then some x else none
    | .add (.lit (.i32 n)) (.var x) => if n.toNat == 0 then some x else none
    | _ => none
  match body with
  | .seq (.let_ t _ inner) (.return_ (.add (.var u) (.var v))) =>
      if u == t then do
        let x ← stripZero inner
        pure (.return_ (.add (.var x) (.var v)))
      else if v == t then do
        let x ← stripZero inner
        pure (.return_ (.add (.var x) (.var u)))
      else none
  | .return_ (.add inner (.var y)) => do
      let x ← stripZero inner
      pure (.return_ (.add (.var x) (.var y)))
  | _ => none

/-- Step 3.1: canonicalise a `struct_triple` body: inline the
    spilled inner-add temp `let_` (the direct-param spelling
    spills the first `cir.add`). Fail-closed: any other shape
    is left unchanged (and emit-rejects loudly downstream). -/
def canonTripleSumBody (body : CStmt) : Option CStmt :=
  match body with
  | .seq (.let_ t _ (.add (.fget o1 "x") (.fget o2 "y")))
      (.return_ (.add (.var u) (.fget o3 "z"))) =>
    if u == t && o1 == o2 && o2 == o3 then
      some (.return_ (.add (.add (.fget o1 "x") (.fget o1 "y")) (.fget o1 "z")))
    else none
  | .return_ (.add (.add (.fget o1 "x") (.fget o2 "y")) (.fget o3 "z")) =>
    if o1 == o2 && o2 == o3 then some body else none
  | _ => none

set_option maxRecDepth 8192 in
/-- Lower one body, naming params via slots (raw names as fallback).
    Returns param names, the returned statement, and its type. -/
def lowerBodyNames (f : CirFunc) (params : List Param)
    (ret : Option CType) (inlineBodies : List (String × Func) := []) :
    Option (List String × CStmt × CType) :=
  let argSlots := collectArgSlots f
  -- Fused `box_through` keeps the canonical param name (`x`): the
  -- leak spelling has no allocas, so no slot would supply it.
  -- Same for the N4d-i leaves (slots are `__t`/`__n`/`this`,
  -- canonicals use `t`/`n` and `a`/`n`).
  let names := if isFindFirstFrag f then ["a", "n"]
    else if isSumDoFrag f then ["a", "n"]
    else if isSumContinueFrag f then ["a", "n"]
    else if isSumBreakFrag f then ["a", "n"]
    else if isSumFrag f then ["a", "n"]
    else if isAddZeroFrag f then ["a", "b"]
    else if isMaxFrag f then ["a", "b"]
    else if isAbsFrag f then ["x"]
    else if isClampFrag f then ["x", "lo", "hi"]
    else if isSwitchCalcFrag f then ["x"]
    else if isSwitchFallFrag f then ["x"]
    else if isTripleSumFrag f then ["t"]
    else if isCountEqFrag f then ["a", "n", "needle"]
    else if isScaleFrag f then ["a", "n", "f"]
    else if isBoxThroughFrag f then ["x"]
    else if isArrayRefFrag f then ["t", "n"]
    else if isBagRefFrag f then ["b", "n"]
    else if isArrPt0XFrag f then ["p"]
    else if isCursorDerefFrag f then ["p", "k"]
    else if isCursorSumFrag f then ["p", "n"]
    else if isCursorFillFrag f then ["p", "n", "v"]
    else if isArrayAtFrag f then ["a", "n"]
    else if isArrayRefU32Frag f then ["t", "n"]
    else if isArrayAtU32Frag f || isArrayAtU32_8Frag f then ["a", "n"]
    else if isInsertionSort8Frag f then ["a"]
    else if isInsertionSortFrag f then ["a"]
    else if isSpanExtentFrag f then ["e"]
    else if isSpanSizeFrag f then ["s"]
    else if isSpanIndexFrag f then ["s", "n"]
    else if isSpanSumFrag f then ["s"]
    else if isStdVecSizeFrag f then ["s"]
    else if isStdVecIndexFrag f then ["s", "n"]
    else if isStdVecIndex64Frag f then ["s", "n"]
    else if isStdVecRangeCheckFrag f then ["s", "n"]
    else if isStdVecAtFrag f then ["s", "n"]
    else if isVecAtOneFrag f then ["v"]
    else if isVecAtSumFrag f then ["s"]
    else if isVecReadSumFrag f then ["s"]
    else if isVecRangeSumFrag f then ["s"]
    else if isVecPtAtXFrag f || isVecPtAtYFrag f || isArrPtAtXFrag f || isArrPtAtYFrag f then ["v", "n"]
    else if isIterDerefFrag f || isIterNextDerefFrag f then ["v"]
    else if isVecAtSetFrag f then ["v", "i", "x"]
    else if isViewBeginFrag f then ["s"]
    else if isViewEndFrag f then ["s"]
    else if isViewSizeFrag f then ["s"]
    else if isViewAtFrag f then ["s", "n"]
    else if isViewSumFrag f then ["s"]
    else if isIniLookupFrag f then ["text", "section", "key", "dflt"]
    else if isOptHasFrag f then ["b"]
    else if isOptGetFrag f then ["p"]
    else if isOptHasValueFrag f then ["o"]
    else if isOptImplGetFrag f then ["o"]
    else if isOptDerefOpFrag f then ["o"]
    else if isOptValueOpFrag f then ["o"]
    else if isOptThrowFrag f then []
    else if isOptDerefFrag f then ["o"]
    else if isOptValueFrag f then ["o"]
    else if isVecBinarySearchFrag f then ["s", "target"]
    else if isVecFindFrag f then ["a", "x"]
    else if isVecMismatchFrag f then ["a", "b"]
    else if isVecSearchFrag f then ["a", "b"]
    else if isVecTwoSumFrag f then ["s", "target"]
    else if isVecKadaneFrag f then ["s"]
    else if isMatAtFrag f then ["m", "ncols", "i", "j"]
    else if isVecMarkCountFrag f then ["m", "vis", "u"]
    else if isVecStackPushFrag f then ["st", "top", "x"]
    else if isVecMinIndexFrag f then ["a", "lo"]
    else if isVecSelectionSortFrag f then ["v"]
    else if isVecRemoveFrag f then ["v", "x"]
    else if isVecPartialSumFrag f then ["v"]
    else if isVecTransformAddFrag f then ["in", "out", "c"]
    else if isVecPartitionFrag f then ["v", "pivot"]
    else if isVecCopyIfFrag f then ["a", "out", "x"]
    else if isVecReverseCopyFrag f then ["a", "out"]
    else if isVecReverseFrag f then ["v"]
    else if isVecSegReverseFrag f then ["v", "lo", "hi"]
    else if isVecRotateFrag f then ["v", "k"]
    else if isVecUnionFrag f then ["a", "b", "out"]
    else if isVecDifferenceFrag f then ["a", "b", "out"]
    else if isVecIntersectFrag f then ["a", "b", "out"]
    else if isVecMergeIntoFrag f then ["a", "b", "out"]
    else if isVecMergeRunsFrag f then ["a", "tmp", "lo", "mid", "hi"]
    else if isVecMergeSortFrag f then ["a", "tmp"]
    else if isVecPartitionCopyFrag f then ["a", "yes", "no", "pivot"]
    else if isVecUniqueFrag f then ["v"]
    else if isVecUniqueCopyFrag f then ["a", "out"]
    else if isVecQuicksortFrag f then ["v", "lo", "hi"]
    else if isVecDfsFrag f then ["m", "vis", "st", "n", "src"]
    else if isVecBfsFrag f then ["m", "vis", "q", "order", "n", "src"]
    else if isVecDijkstraFrag f then ["m", "dist", "prev", "done", "path", "n", "src", "dst"]
    else if isVecHeapSortFrag f then ["v", "n"]
    else if isLinkedReverseFrag f then ["head"]
    else if isListLengthFrag f then ["head"]
    else if isListFindFrag f then ["head", "val"]
    else if isListCopyFrag f then ["head"]
    else if isListClearFrag f then ["head"]
    else if isListEraseFrag f then ["head", "val"]
    else if isListFilterFrag f then ["head", "val"]
    else if isListMiddleFrag f then ["head"]
    else if isListUniqueFrag f then ["head"]
    else if isListSortedInsertFrag f then ["head", "val"]
    else if isListRotateLeftFrag f then ["head", "k"]
    else if isPushFrontFrag f then ["head", "val"]
    else if isBstSearchFrag f then ["root", "key"]
    else if isBstInsertFrag f then ["root", "key"]
    else if isBstInorderFrag f then ["root", "out", "cap"]
    else if isStdVecEmptyCtorFrag f then []
    else if isStdVecUnitFrag f then []
    else if isStdVecDtorFrag f then ["t"]
    else if isStdVecDestroyNoopFrag f then ["a", "b"]
    else if isStdVecDestroyPtrFrag f then ["p"]
    else if isStdVecGetTpFrag f then ["t"]
    else if isStdVecDiffMaxFrag f then []
    else if isStdVecMaxFrag f then ["a", "b"]
    else if isStdVecMinFrag f then ["a", "b"]
    else if isStdVecCheckLenFrag f then ["t", "n"]
    else if isStdVecBeginFrag f then ["t"]
    else if isStdVecEndFrag f then ["t"]
    else if isStdVecBackFrag f then ["t"]
    else if isStdVecIterIdFrag f then ["p"]
    else if isStdVecMinusElFrag f then ["it", "n"]
    else if isStdVecMinusFrag f then ["a", "b"]
    else if isStdVecPlusElFrag f then ["it", "n"]
    else if isStdVecIterEqFrag f then ["a", "b"]
    else if isStdVecIterNeFrag f then ["a", "b"]
    else if isStdVecAllocFrag f then ["n"]
    else if isStdVecDeallocFrag f then ["t"]
    else if isStdVecDeallocGuardFrag f then ["t", "n"]
    else if isStdVecConstructFrag f then ["t", "p", "v"]
    else if isStdVecRelocFrag f then ["src", "dst", "first", "last", "result"]
    else if isStdVecGrowCapacityFrag f then ["t"]
    else if isStdVecShiftBackFrag f then ["t", "first", "last", "result"]
    else if isStdVecShiftDownFrag f then ["t", "first", "last", "result"]
    else if isStdVecReallocInsertFrag f then ["t", "pos", "x"]
    else if isStdVecEmplaceBackFrag f then ["t", "x"]
    else if isStdVecPushBackFrag f then ["t", "x"]
    else if isVecPushSumEntryFrag f then []
    else if isStdVecReserveFrag f then ["t", "n"]
    else if isVecReserveSumEntryFrag f then []
    else if isStdVecInsertAuxFrag f then ["t", "pos", "x"]
    else if isStdVecInsertRvalFrag f then ["t", "pos", "x"]
    else if isStdVecInsertFrag f then ["t", "pos", "x"]
    else if isVecInsertSumEntryFrag f then []
    else if isStdVecEraseCoreFrag f then ["t", "pos"]
    else if isStdVecEraseFrag f then ["t", "pos"]
    else if isVecEraseSumEntryFrag f then []
    else if isDfsGrowFrag f then ["m", "vis", "st", "n", "src"]
    else if isListAppendFrag f then ["head", "nd"]
    else if isListMergeFrag f then ["a", "b"]
    else if isListRevFrag f then ["data", "nxt", "head", "n"]
    else if isCharVecRangeCheckFrag f then ["s", "n"]
    else if isCharVecIndexFrag f then ["s", "n"]
    else if isCharVecAtFrag f then ["s", "n"]
    else if isCharVecAtMutFrag f then ["s", "n"]
    else if isCharMarkCountFrag f then ["m", "vis", "u"]
    else if isIniLookupOrFrag f then ["text", "section", "k1", "k2", "dflt"]
    else if isIniLookupGet2Frag f then ["text", "section", "k1", "k2", "dflt"]
    else if isVecAllocEntryFrag f then ["n"]
    else if isVecCopySumEntryFrag f then ["n"]
    else if isVecAllocU64EntryFrag f then ["n"]
    else if isVecReallocEntryFrag f then ["n"]
    else if isUseAddFrag f then ["x", "y"]
    else if isUseNsAddFrag f then ["x", "y"]
    else if isUseTadd32Frag f then ["x", "y"]
    else if isUseTadd64Frag f then ["x", "y"]
    else if isDelegateConstFrag f then ["a"]
    else if isChachaBlockFrag f then ["state"]
    else if isSha256Frag f then ["st"]
    else if isChacha20EncryptFrag f then
      ["key", "counter", "nonce", "msg", "nwords"]
    else (List.range f.sig.params.length).map fun i =>
    match argSlots.find? (fun q => q.2 == i) with
    | some (slot, _) => slot
    | none => match f.sig.params.drop i with
      | p :: _ => p.name
      | [] => s!"arg{i}"
  -- Step 1.7 renames: slot var → canonical param name when the
  -- frag name list differs from the (stripped) slot name.
  let renames := (List.range f.sig.params.length).filterMap fun i =>
    match argSlots.find? (fun q => q.2 == i), names[i]? with
    | some (slot, _), some target =>
      let stripped := stripDunder slot
      if stripped == target then none else some (stripped, target)
    | none, some target =>
      -- Direct param (no alloca store): canonical rename still
      -- applies to the param SSA var (Step 3.1).
      match f.sig.params[i]?.map (·.name) with
      | some pn => if pn == target then none else some (pn, target)
      | none => none
    | _, _ => none
  match lowerBody f (params.map fun p => (p.ty, p.role)) ret renames inlineBodies with
  | none => none
  | some (body, ty) =>
    -- Phase 2.1: canonicalise `sum` spelling variants (rename /
    -- dead literal / spilled temp) to the canonical body the
    -- emitter matcher recognises; fail-closed (unchanged on miss).
    let body := if isFindFirstFrag f then (canonFindFirstBody body).getD body
      else if isSumDoFrag f then (canonSumDoBody body).getD body
      else if isTripleSumFrag f then (canonTripleSumBody body).getD body
      else if isSumContinueFrag f then (canonSumContinueBody body).getD body
      else if isAddI8Frag f then (canonAddI8Body body).getD body
      else if isGcdFrag f then (canonGcdBody body).getD body
      else if isSumBreakFrag f then (canonSumBreakBody body).getD body
      else if isSumFrag f then (canonSumBody body).getD body
      else if isAddZeroFrag f then (canonAddZeroBody body).getD body else body
    some (names, body, ty)

/-- Lower a signature for the fixed-sig families: sum/find_eq
    (array reader → 4096-bound `sharedBorrow` array, length narrowed
    to `u32`), N4d-i `std::array<int, 4>` (element array → 4-bound
    `sharedBorrow` array, `u64` index kept), `incr` (bare or
    `noalias` `i32` pointer → `mutBorrow`, void return), `xor_n`
    (writer + two reader 4096-arrays + `u64` length, array return),
    N9 `std::array<uint32_t, 4>` (element reads + mutating sort +
    closed entry), and the N9b 8-word monomorph (same, with the
    8-bound sort loop; leaves reuse the N4 canonicals exactly as
    the old gate does), the crypto trio (state buffers), the S1
    alias writers (`pinnedCell` + `bool`), the span family
    (`std::span` element/length objects), and the vec read path
    (3-word vector object reads + checked access).
    Admission pins the exact shapes, so the fixed sigs are sound. -/
def lowerSigSum (f : CirFunc) :
    Option (List (CType × BorrowRole) × Option CType) :=
  let arr : CType × BorrowRole := ((.array (.u 32) 4096), .sharedBorrow)
  let len : CType × BorrowRole := ((.u 32), .owned)
  let iarr : CType × BorrowRole := ((.array (.i 32) 4), .sharedBorrow)
  let barr3 : CType × BorrowRole := ((.array (.i 32) 3), .sharedBorrow)
  let barr8 : CType × BorrowRole := ((.array (.i 32) 8), .sharedBorrow)
  let u64len : CType × BorrowRole := ((.u 64), .owned)
  let vecBlk : CType × BorrowRole := ((.vecBlock), .owned)
  let marr32 : CType × BorrowRole := ((.array (.u 32) 4096), .mutBorrow 0)
  let arr32 : CType × BorrowRole := ((.array (.u 32) 4096), .sharedBorrow)
  let arri32 : CType × BorrowRole := ((.array (.i 32) 4096), .sharedBorrow)
  let uarr4 : CType × BorrowRole := ((.array (.u 32) 4), .sharedBorrow)
  let muarr4 : CType × BorrowRole := ((.array (.u 32) 4), .mutBorrow 0)
  let muarr8 : CType × BorrowRole := ((.array (.u 32) 8), .mutBorrow 0)
  let m16 : CType × BorrowRole := ((.array (.u 32) 16), .mutBorrow 0)
  let m24 : CType × BorrowRole := ((.array (.u 32) 24), .mutBorrow 0)
  let keyArr : CType × BorrowRole := ((.array (.u 32) 8), .sharedBorrow)
  let nonceArr : CType × BorrowRole := ((.array (.u 32) 3), .sharedBorrow)
  let spanExt : CType × BorrowRole := ((.struct "std::__detail::__extent_storage" [.u 64]), .sharedBorrow)
  let spanObj : CType × BorrowRole := ((.struct "std::span<const int>" [.u 64, .u 64]), .sharedBorrow)
  let vecObj : CType × BorrowRole := ((.struct "std::vector<int>" [.u 64, .u 64, .u 64]), .sharedBorrow)
  let vecMut1 : CType × BorrowRole := ((.struct "std::vector<int>" [.u 64, .u 64, .u 64]), .mutBorrow 1)
  let nodeObj : CType × BorrowRole := ((.struct "Node" [.i 32, .u 32]), .owned)
  let vecMut : CType × BorrowRole := ((.struct "std::vector<int>" [.u 64, .u 64, .u 64]), .mutBorrow 0)
  let i32own : CType × BorrowRole := ((.i 32), .owned)
  let i64own : CType × BorrowRole := ((.i 64), .owned)
  let vecObjTy : CType := .struct "std::vector<int>" [.u 64, .u 64, .u 64]
  let viewObj : CType × BorrowRole := ((.struct "std::string_view<char>" [.u 64, .u 64]), .sharedBorrow)
  let optObj : CType × BorrowRole := ((.struct "std::optional<int>" [.i 32, .bool]), .sharedBorrow)
  let iPairTy : CType := .struct "IPair" [.i 32, .i 32]
  let pinCell : CType × BorrowRole := ((.i 32), .pinnedCell)
  let ownBool : CType × BorrowRole := ((.bool), .owned)
  let sigArms : List (CirFunc → Option (List (CType × BorrowRole) × Option CType)) := [
    fun f => if isFindFirstFrag f then some ([arr, len], some (.u 32)) else none,
    fun f => if isSumDoFrag f then some ([arr, len], some (.u 32)) else none,
    fun f => if isSumFrag f || isSumCallerFrag f then some ([arr, len], some (.u 32)) else none,
    fun f => if isSumBreakFrag f then some ([arr, len], some (.u 32)) else none,
    fun f => if isSumContinueFrag f then some ([arr, len], some (.u 32)) else none,
    fun f => if isCountEqFrag f then some ([arr, len, len], some (.u 32)) else none,
    fun f => if isMaxFrag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isAbsFrag f then some ([i32own], some (.i 32)) else none,
    fun f => if isSwitchCalcFrag f then some ([i32own], some (.i 32)) else none,
    fun f => if isSwitchFallFrag f then some ([i32own], some (.i 32)) else none,
    fun f => if isClampFrag f then some ([i32own, i32own, i32own], some (.i 32)) else none,
    fun f => if isGcdFrag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isAddI8Frag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isSumTwoFrag f then some ([arr, arr, len], some (.u 32)) else none,
    fun f => if isFindEqFrag f then some ([arr, len, len], some (.u 32)) else none,
    fun f => if isArrayRefFrag f || isArrayAtFrag f then some ([iarr, u64len], some (.i 32)) else none,
    fun f => if isBagRefFrag f then some ([barr3, u64len], some (.i 32)) else none,
    fun f => if isArraySumFrag f then some ([iarr], some (.i 32)) else none,
    fun f => if isXorNFrag f then some ([marr32, arr32, arr32, u64len], some (.array (.u 32) 4096)) else none,
    fun f => if isScaleFrag f then some ([marr32, u64len, len], some (.array (.u 32) 4096)) else none,
    fun f => if isArrayRefU32Frag f then some ([uarr4, u64len], some (.u 32)) else none,
    fun f => if isArrayAtU32Frag f || isArrayAtU32_8Frag f then some ([muarr4, u64len], some (.u 32)) else none,
    fun f => if isInsertionSort8Frag f then some ([muarr8], some (.array (.u 32) 8)) else none,
    fun f => if isArraySortSum8Frag f then some ([], some (.u 32)) else none,
    fun f => if isSpanExtentFrag f then some ([spanExt], some (.u 64)) else none,
    fun f => if isSpanSizeFrag f then some ([spanObj], some (.u 64)) else none,
    fun f => if isSpanIndexFrag f then some ([spanObj, u64len], some (.i 32)) else none,
    fun f => if isSpanSumFrag f then some ([spanObj], some (.i 32)) else none,
    fun f => if isViewBeginFrag f then some ([viewObj], some (.u 64)) else none,
    fun f => if isViewEndFrag f then some ([viewObj], some (.u 64)) else none,
    fun f => if isViewSizeFrag f then some ([viewObj], some (.u 64)) else none,
    fun f => if isViewAtFrag f then some ([viewObj, u64len], some (.i 32)) else none,
    fun f => if isViewSumFrag f then some ([viewObj], some (.i 32)) else none,
    fun f => if isIniLookupFrag f then some ([viewObj, viewObj, viewObj, i32own], some (.i 32)) else none,
    fun f => if isOptHasFrag f then some ([optObj], some (.bool)) else none,
    fun f => if isOptGetFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isOptHasValueFrag f then some ([optObj], some (.bool)) else none,
    fun f => if isOptImplGetFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isOptDerefOpFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isOptValueOpFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isOptThrowFrag f then some ([], some (.void)) else none,
    fun f => if isOptDerefFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isOptValueFrag f then some ([optObj], some (.i 32)) else none,
    fun f => if isVecBinarySearchFrag f then some ([vecObj, i32own], some (.u 64)) else none,
    fun f => if isVecFindFrag f then some ([vecObj, i32own], some (.u 64)) else none,
    fun f => if isVecMismatchFrag f then some ([vecObj, vecObj], some (.u 64)) else none,
    fun f => if isVecSearchFrag f then some ([vecObj, vecObj], some (.u 64)) else none,
    fun f => if isVecTwoSumFrag f then some ([vecObj, i32own], some iPairTy) else none,
    fun f => if isVecKadaneFrag f then some ([vecObj], some (.i 32)) else none,
    fun f => if isMatAtFrag f then some ([vecObj, u64len, u64len, u64len], some (.i 32)) else none,
    fun f => if isVecMarkCountFrag f then some ([vecObj, vecMut, u64len], some (.i 32)) else none,
    fun f => if isVecStackPushFrag f then some ([vecMut, u64len, i32own], some vecObjTy) else none,
    fun f => if isVecMinIndexFrag f then some ([vecObj, u64len], some (.u 64)) else none,
    fun f => if isVecSelectionSortFrag f then some ([vecMut], some vecObjTy) else none,
    fun f => if isVecRemoveFrag f then some ([vecMut, i32own], some (.u 64)) else none,
    fun f => if isVecPartialSumFrag f then some ([vecMut], some vecObjTy) else none,
    fun f => if isVecTransformAddFrag f then some ([vecObj, vecMut, i32own], some vecObjTy) else none,
    fun f => if isVecPartitionFrag f then some ([vecMut, i32own], some vecObjTy) else none,
    fun f => if isVecCopyIfFrag f then some ([vecObj, vecMut, i32own], some (.u 64)) else none,
    fun f => if isVecReverseCopyFrag f then some ([vecObj, vecMut], some (.u 64)) else none,
    fun f => if isVecReverseFrag f then some ([vecMut], some vecObjTy) else none,
    fun f => if isVecSegReverseFrag f then some ([vecMut, u64len, u64len], some vecObjTy) else none,
    fun f => if isVecRotateFrag f then some ([vecMut, u64len], some vecObjTy) else none,
    fun f => if isVecUnionFrag f then some ([vecObj, vecObj, vecMut], some (.u 64)) else none,
    fun f => if isVecDifferenceFrag f then some ([vecObj, vecObj, vecMut], some (.u 64)) else none,
    fun f => if isVecIntersectFrag f then some ([vecObj, vecObj, vecMut], some (.u 64)) else none,
    fun f => if isVecMergeIntoFrag f then some ([vecObj, vecObj, vecMut], some vecObjTy) else none,
    fun f => if isVecMergeRunsFrag f then some ([vecObj, vecMut, u64len, u64len, u64len], some vecObjTy) else none,
    fun f => if isVecMergeSortFrag f then some ([vecMut, vecMut1], some vecObjTy) else none,
    fun f => if isVecPartitionCopyFrag f then some ([vecObj, vecMut, vecMut1, i32own], some (.u 64)) else none,
    fun f => if isVecUniqueFrag f then some ([vecMut], some (.u 64)) else none,
    fun f => if isVecUniqueCopyFrag f then some ([vecObj, vecMut], some (.u 64)) else none,
    fun f => if isVecQuicksortFrag f then some ([vecMut, u64len, u64len], some vecObjTy) else none,
    fun f => if isVecDfsFrag f then some ([vecObj, vecMut, vecMut, u64len, u64len], some (.u 64)) else none,
    fun f => if isVecBfsFrag f then some ([vecObj, vecMut, vecMut, vecMut, u64len, u64len], some (.u 64)) else none,
    fun f => if isVecDijkstraFrag f then some ([vecObj, vecMut, vecMut, vecMut, vecMut, u64len, u64len, u64len], some (.u 64)) else none,
    fun f => if isVecHeapSortFrag f then some ([vecMut, u64len], some vecObjTy) else none,
    fun f => if isLinkedReverseFrag f then some ([nodeObj], some nodeTy) else none,
    fun f => if isListLengthFrag f then some ([nodeObj], some (.u 64)) else none,
    fun f => if isListFindFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isListCopyFrag f then some ([nodeObj], some nodeTy) else none,
    fun f => if isListClearFrag f then some ([nodeObj], some nodeTy) else none,
    fun f => if isListEraseFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isListFilterFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isListMiddleFrag f then some ([nodeObj], some nodeTy) else none,
    fun f => if isListUniqueFrag f then some ([nodeObj], some nodeTy) else none,
    fun f => if isListSortedInsertFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isListRotateLeftFrag f then some ([nodeObj, u64len], some nodeTy) else none,
    fun f => if isPushFrontFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isBstSearchFrag f then some ([nodeObj, i32own], some (.i 32)) else none,
    fun f => if isBstInsertFrag f then some ([nodeObj, i32own], some nodeTy) else none,
    fun f => if isBstInorderFrag f then some ([nodeObj, nodeObj, i32own], some (.i 32)) else none,
    fun f => if isStdVecEmptyCtorFrag f then some ([], some (.vecBlock)) else none,
    fun f => if isStdVecUnitFrag f then some ([], some (.i 32)) else none,
    fun f => if isStdVecDtorFrag f then some ([vecBlk], some (.vecBlock)) else none,
    fun f => if isStdVecDestroyNoopFrag f then some ([u64len, u64len], some (.i 32)) else none,
    fun f => if isStdVecDestroyPtrFrag f then some ([u64len], some (.i 32)) else none,
    fun f => if isStdVecGetTpFrag f then some ([vecBlk], some (.i 32)) else none,
    fun f => if isStdVecDiffMaxFrag f then some ([], some (.u 64)) else none,
    fun f => if isStdVecMaxFrag f then some ([u64len, u64len], some (.u 64)) else none,
    fun f => if isStdVecMinFrag f then some ([u64len, u64len], some (.u 64)) else none,
    fun f => if isStdVecCheckLenFrag f then some ([vecBlk, u64len], some (.u 64)) else none,
    fun f => if isStdVecBeginFrag f then some ([vecBlk], some (.u 64)) else none,
    fun f => if isStdVecEndFrag f then some ([vecBlk], some (.u 64)) else none,
    fun f => if isStdVecBackFrag f then some ([vecBlk], some (.u 64)) else none,
    fun f => if isStdVecIterIdFrag f then some ([u64len], some (.u 64)) else none,
    fun f => if isStdVecMinusElFrag f then some ([u64len, u64len], some (.u 64)) else none,
    fun f => if isStdVecMinusFrag f then some ([u64len, u64len], some (.i 64)) else none,
    fun f => if isStdVecPlusElFrag f then some ([u64len, u64len], some (.u 64)) else none,
    fun f => if isStdVecIterEqFrag f then some ([u64len, u64len], some (.bool)) else none,
    fun f => if isStdVecIterNeFrag f then some ([u64len, u64len], some (.bool)) else none,
    fun f => if isStdVecAllocFrag f then some ([u64len], some (.vecBlock)) else none,
    fun f => if isStdVecDeallocFrag f then some ([vecBlk], some (.vecBlock)) else none,
    fun f => if isStdVecDeallocGuardFrag f then some ([vecBlk, u64len], some (.vecBlock)) else none,
    fun f => if isStdVecConstructFrag f then some ([vecBlk, u64len, i32own], some (.vecBlock)) else none,
    fun f => if isStdVecRelocFrag f then some ([vecBlk, vecBlk, u64len, u64len, u64len], some (.vecBlock)) else none,
    fun f => if isStdVecGrowCapacityFrag f then some ([vecBlk], some (.u 64)) else none,
    fun f => if isStdVecShiftBackFrag f then some ([vecBlk, u64len, u64len, u64len], some (.vecBlock)) else none,
    fun f => if isStdVecShiftDownFrag f then some ([vecBlk, u64len, u64len, u64len], some (.vecBlock)) else none,
    fun f => if isStdVecReallocInsertFrag f then some ([vecBlk, u64len, i32own], some (.vecBlock)) else none,
    fun f => if isStdVecEmplaceBackFrag f then some ([vecBlk, i32own], some (.vecBlock)) else none,
    fun f => if isStdVecPushBackFrag f then some ([vecBlk, i32own], some (.vecBlock)) else none,
    fun f => if isVecPushSumEntryFrag f then some ([], some (.i 32)) else none,
    fun f => if isStdVecReserveFrag f then some ([vecBlk, u64len], some (.vecBlock)) else none,
    fun f => if isVecReserveSumEntryFrag f then some ([], some (.i 32)) else none,
    fun f => if isStdVecInsertAuxFrag f then some ([vecBlk, u64len, i32own], some (.vecBlock)) else none,
    fun f => if isStdVecInsertRvalFrag f then some ([vecBlk, u64len, i32own], some (.vecBlock)) else none,
    fun f => if isStdVecInsertFrag f then some ([vecBlk, u64len, i32own], some (.vecBlock)) else none,
    fun f => if isVecInsertSumEntryFrag f then some ([], some (.i 32)) else none,
    fun f => if isStdVecEraseCoreFrag f then some ([vecBlk, u64len], some (.vecBlock)) else none,
    fun f => if isStdVecEraseFrag f then some ([vecBlk, u64len], some (.vecBlock)) else none,
    fun f => if isVecEraseSumEntryFrag f then some ([], some (.i 32)) else none,
    fun f => if isDfsGrowFrag f then some ([vecBlk, vecBlk, vecBlk, u64len, u64len], some (.u 64)) else none,
    fun f => if isListAppendFrag f then some ([nodeObj, nodeObj], some nodeTy) else none,
    fun f => if isListMergeFrag f then some ([nodeObj, nodeObj], some nodeTy) else none,
    fun f => if isListRevFrag f then some ([vecMut, vecMut, u64len, u64len], some (.u 64)) else none,
    fun f => if isCharVecIndexFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isCharVecRangeCheckFrag f then some ([vecObj, u64len], some (.u 64)) else none,
    fun f => if isCharVecAtFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isCharVecAtMutFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isCharMarkCountFrag f then some ([vecObj, vecMut, u64len], some (.i 32)) else none,
    fun f => if isIniLookupOrFrag f then some ([viewObj, viewObj, viewObj, viewObj, i32own], some (.i 32)) else none,
    fun f => if isIniLookupGet2Frag f then some ([viewObj, viewObj, viewObj, viewObj, i32own], some (.i 32)) else none,
    fun f => if isVecAllocEntryFrag f then some ([len], some (.u 32)) else none,
    fun f => if isVecCopySumEntryFrag f then some ([len], some (.u 32)) else none,
    fun f => if isVecAllocU64EntryFrag f then some ([u64len], some (.u 64)) else none,
    fun f => if isVecReallocEntryFrag f then some ([len], some (.u 32)) else none,
    fun f => if isUseAddFrag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isUseNsAddFrag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isUseTadd32Frag f then some ([i32own, i32own], some (.i 32)) else none,
    fun f => if isUseTadd64Frag f then some ([i64own, i64own], some (.i 64)) else none,
    fun f => if isDelegateConstFrag f then some ([i32own], some (.i 32)) else none,
    fun f => if isStdVecSizeFrag f then some ([vecObj], some (.u 64)) else none,
    fun f => if isStdVecIndexFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isStdVecIndex64Frag f then some ([vecObj, u64len], some (.u 64)) else none,
    fun f => if isV64SizeFrag f then some ([vecObj], some (.u 64)) else none,
    fun f => if isV64AtFrag f then some ([vecObj, u64len], some (.u 64)) else none,
    fun f => if isVecPtAtXFrag f || isVecPtAtYFrag f || isArrPtAtXFrag f || isArrPtAtYFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isIterDerefFrag f || isIterNextDerefFrag f then some ([vecObj], some (.i 32)) else none,
    fun f => if isArrPt0XFrag f then some ([barr8], some (.i 32)) else none,
    fun f => if isCursorDerefFrag f then some ([arri32, i64own], some (.i 32)) else none,
    fun f => if isCursorSumFrag f then some ([arri32, u64len], some (.i 32)) else none,
    fun f => if isCursorFillFrag f then some ([marr32, u64len, len], some (.array (.u 32) 4096)) else none,
    fun f => if isStdVecRangeCheckFrag f then some ([vecObj, u64len], some (.u 64)) else none,
    fun f => if isStdVecAtFrag f then some ([vecObj, u64len], some (.i 32)) else none,
    fun f => if isVecAtOneFrag f || isVecAtSumFrag f || isVecReadSumFrag f || isVecRangeSumFrag f then some ([vecObj], some (.i 32)) else none,
    fun f => if isVecAtSetFrag f then some ([vecMut, u64len, i32own], some vecObjTy) else none,
    fun f => if isInsertionSortFrag f then some ([muarr4], some (.array (.u 32) 4)) else none,
    fun f => if isArraySortSumFrag f then some ([], some (.u 32)) else none,
    fun f => if isChachaBlockFrag f then some ([m16], some (.array (.u 32) 16)) else none,
    fun f => if isSha256Frag f then some ([m24], some (.array (.u 32) 24)) else none,
    fun f => if isChacha20EncryptFrag f then
    some ([keyArr, len, nonceArr, marr32, u64len],
      some (.array (.u 32) 4096)) else none,
    fun f => if isAliasCondFrag f then some ([pinCell, pinCell, ownBool], none) else none,
    fun f => if isAliasCond2Frag f then some ([pinCell, pinCell, ownBool, ownBool], none) else none,
    fun f => if isAliasBothFrag f then some ([pinCell, pinCell], none) else none,
    fun f => if isAliasObserveFrag f then some ([pinCell, pinCell], some (.i 32)) else none,
    -- Fixed `incr` sig: the caller-asserted (`noalias`) and bare
    -- (L-ptr, `unknown`-verdict) spellings lower identically to a
    -- `mutBorrow` `i32` with void return (the old gate pins no attr;
    -- `lowerVoidReturn` recovers the value and its type downstream).
    fun f => if isIncrFrag f then some ([((.i 32), .mutBorrow 0)], none) else none,
  ]
  match sigArms.findSome? (fun arm => arm f) with
  | some r => some r
  | none => lowerSig f

/-- Lower one function: safety, then the fused M2b leaves, then
    allowlist + slot lowering; non-admitted inputs fall through the
    post-allowlist escape checks (mirroring the old gate order) to
    the generic fallback. Acc-shaped inputs that fail fused emission
    fall back loudly (never threaded: the machine cannot express
    field-erasing signatures). -/
def lowerFunc (f : CirFunc) (o : OracleFact)
    (inlineBodies : List (String × Func) := []) : Except Rejection Func :=
  match lowerSafety f o with
  | .error e => .error e
  | .ok _ =>
    match lowerAccLeafFull f with
    | some fn => .ok fn
    | none =>
      if isAccLeaf f then .error (genericFallback f.sig.name)
      else if !isLowerableLeaf f then
        match lowerPostChecks f o with
        | .error e => .error e
        | .ok _ => .error (genericFallback f.sig.name)
      else match lowerSigSum f with
      | none => .error (genericFallback f.sig.name)
      | some (tys, ret) =>
        let params := tys.map fun (ty, r) => ({ name := "", ty := ty, role := r } : Param)
        match lowerBodyNames f params ret inlineBodies with
        | none => .error (genericFallback f.sig.name)
        | some (names, body, retTy) =>
          let params' := (params.zip names).map fun (p, n) => ({ p with name := n } : Param)
          .ok ⟨f.sig.name, params', retTy, body⟩

/-- Known runtime callees (never "unknown"): the heap allocator
    family the admission allowlist already treats as heap. -/
def knownRuntimeCallees : List String :=
  ["malloc", "free", "realloc", "_Znwm", "_ZdlPvm"]

/-- Rewrite a generic-fallback rejection when the function calls an
    undefined, non-runtime callee (mirror of the old finalize step's
    unknown-callee arm; the recursion/cycle/unadmitted-callee arms
    belong to the call-graph fixpoint, 2.25). Self-calls keep the
    generic message (recursion unsupported, separately deferred). -/
def rewriteUnknownCall (defined : List String) (f : CirFunc)
    (r : Except Rejection Func) : Except Rejection Func :=
  match r with
  | .ok _ => r
  | .error e =>
    -- The old finalize replaces any phase-1 rejection (including the
    -- call-shapes message) with the unknown-callee message for
    -- generic-caller-shaped functions; otherwise the phase-1
    -- rejection stands.
    let unknown := f.callTargets.find? fun c =>
      c != f.sig.name && !(defined.contains c) &&
      !(knownRuntimeCallees.contains c)
    match unknown with
    | none => r
    | some u =>
      if e.message != (genericFallback f.sig.name).message &&
          !isGenericCallerAST f then r
      else .error
          { func := f.sig.name, code := .outOfSubset,
            message := s!"generic caller '{f.sig.name}' calls unknown function '{u}' (callee must be defined in the module)" }

/-- Does `target` reach itself following `callTargets` edges among
    defined functions (mirrors `reaches`). -/
def reachesAST (funcs : List CirFunc) (target : String)
    (front seen : List String) : Nat → Bool
  | 0 => false
  | n + 1 =>
    match front with
    | [] => false
    | c :: cs =>
      if c == target then true
      else if c ∈ seen then reachesAST funcs target cs seen n
      else match funcs.find? (fun r => r.sig.name == c) with
        | none => reachesAST funcs target cs (c :: seen) n
        | some raw =>
          reachesAST funcs target (raw.callTargets ++ cs) (c :: seen) n

/-- Settle phase-2 generic callers (mirrors `runGenericPhase`).
    Step 1.6 generalized the predicate from the two INI wrappers
    (`ini_lookup_or` / `ini_get2`, both of whose frags include
    `isGenericCallerAST`) to generic-caller-shaped functions
    generally, so the INI wrappers are instances, not special
    cases. The fused frags admit unconditionally in `lowerFunc`,
    so this pass demotes unready generic-shaped wrappers back to
    the old finalize rejections (self-call, unknown callee,
    cycle, unadmitted callee). Families whose canonical bodies
    self-call (`vec_quicksort`) are not generic-shaped
    (loops/casts), so the fixpoint never touches them.
    Convergence is by admitted-set growth (bounded by the
    function count). -/
def settleCallers (funcs : List CirFunc)
    (res : List (String × Except Rejection Func)) : Nat →
    List (String × Except Rejection Func)
  | 0 => res
  | n + 1 =>
    let admitted := res.filterMap fun p => match p.2 with
      | .ok f => some (p.1, f) | .error _ => none
    let next := res.map fun p => match p.2 with
      | .error _ => p
      | .ok _ =>
        match funcs.find? (fun r => r.sig.name == p.1) with
        | none => p
        | some raw =>
          if !isGenericCallerAST raw then p
          else
            let cs := raw.callTargets
            match cs.find? (· == p.1) with
            | some _ => (p.1, reject p.1 .outOfSubset
              s!"generic caller '{p.1}' calls itself (recursion unsupported)")
            | none =>
              let defined := funcs.map (·.sig.name)
              -- Unknown-callee demotion stays INI-only (Step 1.6):
              -- scalar caller slices (`add_caller.cir`) carry the
              -- callee as a declaration only, which the old gate
              -- admitted; undefined callees are ready for them.
              -- Defined-but-unadmitted demotes for every
              -- generic-shaped caller (the caller's forward would
              -- otherwise call a callee with no admitted forward),
              -- except wiring-error callees (no oracle fact in
              -- this run): corpus slices like `ns_add.cir` carry
              -- the callee's def with fact supplied only for the
              -- caller, and the old gate admits the caller there.
              let ready : String → Bool := fun c =>
                (admitted.any (fun q => q.1 == c)) ||
                match res.find? (fun p => p.1 == c) with
                | some (_, .error r) =>
                  containsSubstr r.message "(wiring error"
                | _ => false
              let unknownBad :=
                (isIniLookupOrFrag raw || isIniLookupGet2Frag raw) &&
                cs.any (fun c => !(defined.contains c))
              match cs.find? (fun c => !(defined.contains c)) with
              | some u =>
                if unknownBad then (p.1, reject p.1 .outOfSubset
                  s!"generic caller '{p.1}' calls unknown function '{u}' (callee must be defined in the module)")
                else if reachesAST funcs p.1 cs [] (funcs.length + 1) then
                  (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' sits in a call cycle (DAG required)")
                else match cs.find? (fun c => defined.contains c &&
                    !(ready c)) with
                  | some u => (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' calls '{u}' which was not admitted (validate the callee first)")
                  | none => p
              | none =>
                if reachesAST funcs p.1 cs [] (funcs.length + 1) then
                  (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' sits in a call cycle (DAG required)")
                else match cs.find? (fun c => !(ready c)) with
                  | some u => (p.1, reject p.1 .outOfSubset
                    s!"generic caller '{p.1}' calls '{u}' which was not admitted (validate the callee first)")
                  | none => p
    let wasAdmitted := admitted.map (·.1)
    let nowAdmitted := next.filterMap fun p => match p.2 with
      | .ok _ => some p.1 | .error _ => none
    if nowAdmitted.length == wasAdmitted.length then next
    else settleCallers funcs next n

/-- Single indexed-return body (inlineable callee, Step 1.7). -/
def isInlineableBody (fn : Func) : Bool :=
  match fn.body with
  | .return_ (.idx _ _) => true
  | .return_ (.idxu _ _) => true
  | .return_ (.idxi _ _) => true
  | _ => false

/-- Any threaded call (`callRet`/`callProg`) in a statement tree:
    such bodies re-lower once callees are known (destination
    threading consults callee roles). -/
def containsCallRet : CStmt → Bool
  | .callRet _ _ _ => true
  | .callProg _ _ _ => true
  | .seq a b => containsCallRet a || containsCallRet b
  | .if_ _ a b => containsCallRet a || containsCallRet b
  | .while_ _ b => containsCallRet b
  | .cleanup b => containsCallRet b
  | _ => false

-- Step 1.7 pass-2 fixpoint: re-lower callers of inlineable
-- callees with the inline table, rebuilding the table until it
-- stops growing (an inlineable callee may itself need inlining,
-- e.g. `array_at` over `_S_ref`). Falls back to the previous
-- entry when a re-lowering rejects an admitted result.
/-- Declaration-only callee bodies seeded into the caller inline
    table (Step 1.7): `chacha20_encrypt`'s corpus declares
    `chacha20_block` without a body; the canonical block Func
    (mirrored entry body) threads its calls. Module-defined
    bodies override seeds in the dedup fold. -/
def declOnlyCalleeBodies : List (String × Func) :=
  [("chacha20_block",
    ⟨"chacha20_block",
     [{ name := "state", ty := .array (.u 32) 16, role := .mutBorrow 0 }],
     .array (.u 32) 16,
     chachaBlockEntryBody⟩)]

def inlineFixpoint (funcs : List CirFunc) (defined : List String)
    (facts : List OracleFact) :
    List (String × Except Rejection Func) → Nat →
    List (String × Except Rejection Func)
  | res, 0 => res
  | res, n + 1 =>
    -- All admitted callees (not only inlineable ones): the call
    -- arm also consults callee return types for `callProg`
    -- threading of void mutBorrow calls.
    let inlineTable := res.filterMap fun p => match p.2 with
      | .ok fn => some (p.1, fn)
      | .error _ => none
    -- Step 1.7: table-only lazy retry: a lowerable callee whose
    -- pass-1 entry rejected under the synthetic `unknown`
    -- verdict (alias safety) still joins the inline table under
    -- a `noalias` verdict, without changing its own entry.
    let lazyTable : List (String × Func) → List (String × Func) :=
      fun tbl => (funcs.zip res).filterMap fun (f, entry) =>
        match entry.2 with
        | .error _ =>
          if isLowerableLeaf f then
            match lowerFunc f ⟨f.sig.name, .noalias⟩ tbl with
            | .ok fn => some (f.sig.name, fn)
            | .error _ => none
          else none
        | .ok _ => none
    -- Two rounds: delegation chains (traits -> new_allocator)
    -- resolve only once the inner callee joins the table.
    let inlineTable := inlineTable ++ lazyTable inlineTable
    let inlineTable := inlineTable ++ lazyTable inlineTable
    let inlineTable := (declOnlyCalleeBodies ++ inlineTable).foldl
      (fun acc p => (acc.filter (fun q => q.1 != p.1)) ++ [p]) []
    if inlineTable.isEmpty then res
    else
      let res' := (funcs.zip res).map fun (f, entry) =>
        let redo : Bool :=
          inlineTable.any (fun q => f.callTargets.contains q.1) &&
          match entry.2 with
          | .ok fn => containsCallRet fn.body
          | .error r => !containsSubstr r.message "(wiring error"
        if redo then
          let fact := (lookupOracle facts f.sig.name).getD
            ⟨f.sig.name, .unknown⟩
          match rewriteUnknownCall defined f
              (lowerFunc f fact inlineTable) with
          | .ok fn2 => (f.sig.name, .ok fn2)
          | .error e2 =>
            (f.sig.name, match entry.2 with
              | .ok _ => entry.2
              | .error _ => .error e2)
        else entry
      -- Stop when a full pass changes nothing (admitted count and
      -- callRet-bearing count both stable): a callee body can
      -- change shape (guard splice) without the table growing.
      let sig : List (String × Except Rejection Func) → Nat × Nat :=
        fun rs => (rs.countP (fun p => p.2.isOk),
          rs.countP (fun p => match p.2 with
            | .ok fn => containsCallRet fn.body
            | .error _ => false))
      if sig res' == sig res then res'
      else inlineFixpoint funcs defined facts res' n

/-- Step 5.4 delegation gate: scheme admission (any callee
    name) is sound only against an add-shaped callee body.
    A lone delegation (`callRet` then `return` of its result)
    at `i32`/`i64` width must target a callee whose source
    shape is the add leaf of the same width; anything else
    (max/mul/… leaves, undefined callees already rejected)
    rejects loudly here, at the one module-level choke point.
    Factored out of `lowerModuleOf` so the Step 5.5 slice
    lowering (`lowerSliceOf`) applies the identical gate over
    its cone-plus-stubs submodule. -/
def delegationGate (funcs : List CirFunc)
    (res : List (String × Except Rejection Func)) :
    List (String × Except Rejection Func) :=
  let defined := funcs.map (·.sig.name)
  let add32Names := (funcs.filter isAddFrag).map (·.sig.name)
  let add64Names := (funcs.filter isAdd64Frag).map (·.sig.name)
  let delegationNames := (funcs.filter (fun f =>
    isUseAddFrag f || isUseNsAddFrag f ||
    isUseTadd32Frag f || isUseTadd64Frag f ||
    isDelegateConstFrag f)).map (·.sig.name)
  res.map fun (n, r) =>
    match r with
    | .error _ => (n, r)
    | .ok f =>
      match f.body with
      | .seq (.callRet _ callee _) (.return_ (.var _)) =>
        let (okNames, gated) := match f.ret with
          | .i 32 => (add32Names, true)
          | .i 64 => (add64Names, true)
          | _ => ([], false)
        if gated && delegationNames.contains n &&
            !(okNames.contains callee) then
          -- Undefined callee: the unknown-callee rejection
          -- stands (mirrors `rewriteUnknownCall`); the gate's
          -- own message is for defined-but-not-add-shaped
          -- callees only.
          let message :=
            if defined.contains callee then
              s!"delegation: function '{n}' delegates to '{callee}', which is not an admitted add leaf of the same width in this module (Step 5.4 scheme admission requires an add-shaped callee body)"
            else
              s!"generic caller '{n}' calls unknown function '{callee}' (callee must be defined in the module)"
          (n, .error { func := n, code := .outOfSubset, message })
        else
          (n, .ok f)
      | _ => (n, .ok f)

/-- Lower every defined function in an already-parsed (possibly
    merged multi-file, Step 5.1) module. Identical wiring to
    `lowerModule` past the parse. -/
def lowerModuleOf (m : CirModule) (facts : List OracleFact) :
    List (String × Except Rejection Func) :=
    let defined := m.funcs.map (·.sig.name)
    let res := m.funcs.map fun f =>
      match lookupOracle facts f.sig.name with
      | none =>
        if f.sig.params.any (fun p => isPtrType p.ctype && p.singleRef) ||
            (oracleParams f.sig).length == 1 ||
            f.sig.params.isEmpty then
          (f.sig.name, rewriteUnknownCall defined f
            (lowerFunc f ⟨f.sig.name, .unknown⟩))
        else
          let message :=
            s!"out-of-subset: function '{f.sig.name}' is defined but has no oracle fact (wiring error; refusing to translate)"
          (f.sig.name, .error { func := f.sig.name, code := .outOfSubset, message })
      | some fact => (f.sig.name, rewriteUnknownCall defined f (lowerFunc f fact))
    -- Step 1.7 pass 2 (fixpoint): re-lower callers of inlineable
    -- callees with the inline table until it stops growing.
    let res := inlineFixpoint m.funcs defined facts res
      (m.funcs.length + 1)
    let res := settleCallers m.funcs res (m.funcs.length + 1)
    delegationGate m.funcs res

/-- Lower every defined function in one `.cir` file text. Same
    wiring as `validateModule`: declarations skipped in lowering
    (retained on the module for `Circe.Link`), per-def oracle
    lookup, synthetic `unknown` for single-reference /
    single-pointer defs, wiring-error otherwise. -/
def lowerModule (text : String) (facts : List OracleFact) :
    List (String × Except Rejection Func) :=
  match parseCirModule text with
  | .error e =>
    let message := s!"out-of-subset: parse failed: {e}"
    [("module", .error { func := "module", code := .outOfSubset, message })]
  | .ok m => lowerModuleOf m facts

/-! ## Step 5.5: sliced lowering over the new pipeline (the Lower
    bridge for milestone-S slicing)

`Validator.Slice.validateSlice` slices over the legacy RawFunc
path, whose generic-caller sorts are scalar ints and whole
string_views only (`GSort` has no vector sort), so a stubbed
kernel cone with vector parameters cannot be expressed there.
`lowerSliceOf` is the same trust rule over the new pipeline:
the cone of `entry` that does not cross `stubs` is lowered
exactly as in `lowerModuleOf`, while each stub enters the
callee table as a signature-only `Func` (parameters and return
from `lowerSig`, body `.skip` — never evaluated; the stub only
satisfies caller admission/threading). Stub contracts are
hypotheses of the sliced caller theorem, never axioms (spike
D3); the emitter lists every stub in the sliced file header
(`Circe.Emit.Slice`). Stub sorts are exactly `lowerSig`'s:
scalars, resolved structs (vectors erase per Step 3.8), and
single-reference/noalias pointer roles; anything else is a
loud slice error naming the stub. -/

/-- The vector-object erasure every `std::vector<int>` sigArm
    uses (Step 3.8: nested pointer fields fail the flat-scalar
    struct resolution in `lowerSig`, so vector references need
    their own stub sort below). -/
def stubVecObjTy : CType := .struct "std::vector<int>" [.u 64, .u 64, .u 64]

/-- The corpus `std::vector<int, std::allocator<int>>` record
    spelling (the same exact-spelling pin the vec frags use). -/
def stubVecInner : String :=
  "!rec_std3A3Avector3Cint2C_std3A3Aallocator3Cint3E3E"

/-- Borrow role for a stubbed vector reference, mirroring the
    frag sigArm convention (`vecObj` shared / `vecMut`
    `mutBorrow 0`): const members (`_ZNK…` `this`) and a
    leading const-reference parameter (`RK…` in the mangling,
    e.g. the kernel entry's `const&` matrix) are shared
    borrows; every other vector reference is mutable. -/
def stubVecRole (fname : String) (idx : Nat) : BorrowRole :=
  if fname.startsWith "_ZNK" then .sharedBorrow
  else if idx == 0 && fname.contains "RK" then .sharedBorrow
  else .mutBorrow 0

/-- One stub parameter: `lowerParam` sorts first (scalars,
    resolved flat structs, single-reference/noalias roles);
    the widened Step 5.5 sort adds single-reference pointers
    to the corpus vector record, erased to `stubVecObjTy`. -/
def stubParamOfCir (f : CirFunc) (idx : Nat) (p : RawParam) :
    Option (CType × BorrowRole) :=
  match lowerParam f.types p with
  | some tr => some tr
  | none =>
    if isPtrType p.ctype then
      match ptrInner p.ctype with
      | some inner =>
        if inner == stubVecInner then
          some (stubVecObjTy, stubVecRole f.sig.name idx)
        else none
      | none => none
    else none

/-- Signature-only stub `Func` for an untranslated callee:
    parameters mirror the `CirFunc` signature through
    `stubParamOfCir` (admitted stub sorts: `lowerParam` sorts
    plus vector references), the return through `lowerRet`
    (`void` → `.void`); the body is `.skip` (never evaluated —
    the stub only satisfies the callee checks in the
    fixpoint/callers passes). -/
def stubFuncOfCir (f : CirFunc) : Except String Func :=
  match f.sig.params.mapIdxM (stubParamOfCir f) with
  | none =>
    .error s!"slice: stub '{f.sig.name}' has unsupported signature (admitted stub sorts: scalars, resolved structs, vector references, single-reference/noalias pointers)"
  | some ps =>
    match lowerRet f.types f.sig.ret with
    | none =>
      .error s!"slice: stub '{f.sig.name}' has unsupported signature (admitted stub sorts: scalars, resolved structs, vector references, single-reference/noalias pointers)"
    | some r =>
      let params := ps.mapIdx (fun i (ty, role) =>
        ({ name := s!"p{i}", ty := ty, role := role } : Param))
      pure ⟨f.sig.name, params, r.getD .void, .skip⟩

/-- Call-graph cone from `entry` that does not cross a stub
    (BFS over `CirFunc.callTargets`, mirrors `sliceCone`).
    Known runtime callees are not expanded (they are not
    defined functions and never cone members). -/
def sliceConeCir (funcs : List CirFunc) (entry : String)
    (stubs : List String) : List String :=
  let rec go : List String → List String → Nat → List String
    | [], visited, _ => visited.reverse
    | _ :: _, visited, 0 => visited.reverse
    | front, visited, fuel + 1 =>
      match front with
      | [] => visited.reverse
      | nm :: rest =>
        if nm ∈ visited then go rest visited fuel
        else if nm ∈ stubs then go rest visited fuel
        else if knownRuntimeCallees.contains nm then
          go rest visited fuel
        else match funcs.find? (fun r => r.sig.name == nm) with
          | none => go rest (nm :: visited) fuel
          | some raw =>
            let cs := raw.callTargets
            let fresh := cs.filter (fun c =>
              !(c ∈ visited) && !(c ∈ rest) && !(c ∈ stubs))
            go (rest ++ fresh) (nm :: visited) fuel
  go [entry] [] (funcs.length * (funcs.length + 1) + 1)

/-- Sliced lowering: admit the cone of `entry` with `stubs` as
    signature-only callees, over an already-parsed (possibly
    merged multi-file) module. Returns the admitted cone
    `Func`s (in cone order) plus the stub list. Identical
    oracle wiring, inline fixpoint, caller settlement, and
    delegation gate to `lowerModuleOf`, over the
    cone-plus-stubs submodule; stub entries are seeded, never
    lowered. Every failure is a loud slice error (never a
    silent default). -/
def lowerSliceOf (m : CirModule) (facts : List OracleFact)
    (entry : String) (stubs : List String) :
    Except String (List (String × Func) × List String) := do
  unless m.funcs.any (fun r => r.sig.name == entry) do
    throw s!"slice: entry '{entry}' is not defined in the module"
  if entry ∈ stubs then
    throw s!"slice: entry '{entry}' cannot be a stub"
  let mut seen : List String := []
  for s in stubs do
    if s ∈ seen then
      throw s!"slice: duplicate stub '{s}'"
    seen := s :: seen
    unless m.funcs.any (fun r => r.sig.name == s) do
      throw s!"slice: stub '{s}' is not defined in the module (a stubbed callee must be defined so its signature can be checked)"
  let cone := sliceConeCir m.funcs entry stubs
  if !(cone.contains entry) then
    throw s!"slice: entry '{entry}' missing from its own cone (internal error)"
  for nm in cone do
    unless m.funcs.any (fun r => r.sig.name == nm) do
      throw s!"slice: '{nm}' calls unknown function (callee must be defined in the module or listed as a stub)"
  let subFuncs := m.funcs.filter (fun r =>
    r.sig.name ∈ cone || r.sig.name ∈ stubs)
  let defined := subFuncs.map (·.sig.name)
  let mut stubFuncs : List (String × Func) := []
  for s in stubs do
    match subFuncs.find? (fun r => r.sig.name == s) with
    | none =>
      throw s!"slice: stub '{s}' is not defined in the module (internal error)"
    | some raw =>
      let f ← stubFuncOfCir raw
      stubFuncs := stubFuncs ++ [(s, f)]
  let res0 := subFuncs.map fun f =>
    if stubs.contains f.sig.name then
      match stubFuncs.find? (fun p => p.1 == f.sig.name) with
      | some (_, sf) => (f.sig.name, .ok sf)
      | none => (f.sig.name, .error { func := f.sig.name, code := .outOfSubset, message := s!"slice: stub '{f.sig.name}' missing signature Func (internal error)" })
    else
      match lookupOracle facts f.sig.name with
      | none =>
        if f.sig.params.any (fun p => isPtrType p.ctype && p.singleRef) ||
            (oracleParams f.sig).length == 1 ||
            f.sig.params.isEmpty then
          (f.sig.name, rewriteUnknownCall defined f
            (lowerFunc f ⟨f.sig.name, .unknown⟩))
        else
          let message :=
            s!"out-of-subset: function '{f.sig.name}' is defined but has no oracle fact (wiring error; refusing to translate)"
          (f.sig.name, .error { func := f.sig.name, code := .outOfSubset, message })
      | some fact => (f.sig.name, rewriteUnknownCall defined f (lowerFunc f fact))
  let res := inlineFixpoint subFuncs defined facts res0
    (subFuncs.length + 1)
  let res := settleCallers subFuncs res (subFuncs.length + 1)
  let res := delegationGate subFuncs res
  let mut out : List (String × Func) := []
  let mut errs : List String := []
  for nm in cone do
    match res.find? (fun p => p.1 == nm) with
    | none => errs := errs ++ [s!"slice: '{nm}' missing from validation results (internal error)"]
    | some (_, .ok f) => out := out ++ [(nm, f)]
    | some (_, .error rej) =>
      errs := errs ++ [s!"{nm}: [{(repr rej.code).pretty}] {rej.message}"]
  if !errs.isEmpty then
    throw ("slice: cone admission failed:\n" ++ "\n".intercalate errs)
  pure (out, stubs)

end Lower

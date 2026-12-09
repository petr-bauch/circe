/-
Circe.Lower.Body.VecScan — fused entry bodies (VecScan family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Safe midpoint `lo + ((hi - lo) >> 1)`. -/
def vecBinSearchMid : CExpr :=
  (.uadd (.var "lo") (.bshr (.usub (.var "hi") (.var "lo")) (.lit (.u64 1))))

/-- Element read at the midpoint (bare `stdVecAt`; the range
guard `ult mid (stdVecLen s)` holds by `lo ≤ mid < hi ≤ len`). -/
def vecBinSearchRead : CExpr := (.stdVecAt "s" vecBinSearchMid)

/-- Loop body: `mid` read under the fused range check (dead `.fail`,
`stdVecAtFunc` precedent), then hit / go-left / go-right. -/
def vecBinSearchBody : CStmt :=
  (.seq (.assign "mid" vecBinSearchMid)
    (.if_ (.ult vecBinSearchMid (.stdVecLen "s"))
      (.seq (.assign "x" vecBinSearchRead)
        (.if_ (.ueq (.var "x") (.var "target"))
          (.return_ (.var "mid"))
          (.if_ (.slt (.var "x") (.var "target"))
            (.assign "lo" (.uadd (.var "mid") (.lit (.u64 1))))
            (.assign "hi" (.var "mid")))))
      .fail))

/-- The search loop `while (lo < hi) body`. -/
def vecBinSearchWhile : CStmt :=
  (.while_ (.ult (.var "lo") (.var "hi")) vecBinSearchBody)

def vecBinSearchEntryBody : CStmt :=
   (.seq (.let_ "lo" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "hi" (.u 64) (.stdVecLen "s"))
       (.seq (.let_ "mid" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq (.let_ "x" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
           (.seq vecBinSearchWhile
             (.return_ (.stdVecLen "s")))))))

/-- Loop guard: `i < a.size()` (single `ult`, no short-circuit). -/
def findGuard : CExpr :=
  .ult (.var "i") (.stdVecLen "a")

/-- Loop body: an equal head returns the position at once;
    otherwise the single cursor bumps. -/
def vecFindBody : CStmt :=
  (.seq (.if_ (.ueq (.stdVecAt "a" (.var "i")) (.var "x"))
            (.return_ (.var "i"))
            .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The find scan loop. -/
def vecFindLoop : CStmt :=
  .while_ findGuard vecFindBody

def vecFindEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecFindLoop
       (.return_ (.var "i"))))

/-- Loop guard: `i < a.size() && i < b.size()`, lowered by CIRGen
    as a short-circuit `cir.ternary` over the two `ult`s. -/
def mismatchGuard : CExpr :=
  .tif (.ult (.var "i") (.stdVecLen "a"))
    (.ult (.var "i") (.stdVecLen "b"))
    (.lit (.b false))

/-- Loop body: unequal heads return the position at once;
    otherwise the single cursor bumps. -/
def vecMismatchBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "i"))
                  (.stdVecAt "b" (.var "i")))
            (.return_ (.var "i"))
            .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The mismatch scan loop. -/
def vecMismatchLoop : CStmt :=
  .while_ mismatchGuard vecMismatchBody

def vecMismatchEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecMismatchLoop
       (.return_ (.var "i"))))

/-- Inner sum: checked `i32` add of the two `at()` reads. -/
def vecTwoSumAdd : CExpr :=
  (.add (.stdVecAt "s" (.var "i")) (.stdVecAt "s" (.var "j")))

/-- Hit pair: explicitly narrowed indices. -/
def vecTwoSumHit : CExpr :=
  (.pair (.i32ofU64 (.var "i")) (.i32ofU64 (.var "j")))

/-- Miss pair: narrowed `(n, n)`. -/
def vecTwoSumMiss : CExpr :=
  (.pair (.i32ofU64 (.var "n")) (.i32ofU64 (.var "n")))

/-- Inner body: hit-return or `j++`. -/
def vecTwoSumInnerBody : CStmt :=
  (.if_ (.ueq vecTwoSumAdd (.var "target"))
    (.return_ vecTwoSumHit)
    (.assign "j" (.uadd (.var "j") (.lit (.u64 1)))))

/-- Inner loop `while (j < n) body`. -/
def vecTwoSumInner : CStmt :=
  (.while_ (.ult (.var "j") (.var "n")) vecTwoSumInnerBody)

/-- Outer body: reset `j`, run inner, `i++`. -/
def vecTwoSumOuterBody : CStmt :=
  (.seq (.assign "j" (.uadd (.var "i") (.lit (.u64 1))))
    (.seq vecTwoSumInner
      (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))))

/-- Outer loop `while (i < n) body`. -/
def vecTwoSumOuter : CStmt :=
  (.while_ (.ult (.var "i") (.var "n")) vecTwoSumOuterBody)

def vecTwoSumEntryBody : CStmt :=
   (.seq (.let_ "n" (.u 64) (.stdVecLen "s"))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecTwoSumOuter
           (.return_ vecTwoSumMiss)))))

/-- Loop body: `x = s[i]; sum = cur+x;` max-update into `sum`;
    `cur = sum;` max-update into `best`; `i++`. All targets are
    pre-bound (the prelude binds `x`/`sum`), so the env shape is
    fixed across iterations. -/
def vecKadaneBody : CStmt :=
  .seq (.assign "x" (.stdVecAt "s" (.var "i")))
  (.seq (.assign "sum" (.add (.var "cur") (.var "x")))
  (.seq (.if_ (.slt (.var "sum") (.var "x"))
            (.assign "sum" (.var "x")) .skip)
  (.seq (.assign "cur" (.var "sum"))
  (.seq (.if_ (.slt (.var "best") (.var "cur"))
            (.assign "best" (.var "cur")) .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- Loop: `while (i < s.size()) { ... }`. -/
def vecKadaneWhile : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "s")) vecKadaneBody

/-- Seed guard: `0 < s.size()` (the fused `at(0)` range check). -/
def vecKadaneSeedGuard : CExpr :=
  .ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "s")

/-- Seed: `cur = best = s[0]`, guarded (empty input takes `fail`,
    the `at()`-throw precedent). -/
def vecKadaneSeed : CStmt :=
  .if_ vecKadaneSeedGuard
    (.seq (.let_ "cur" (.i 32)
              (.stdVecAt "s" (.lit (.u64 (BitVec.ofNat 64 0)))))
          (.let_ "best" (.i 32)
              (.stdVecAt "s" (.lit (.u64 (BitVec.ofNat 64 0))))))
    .fail

def vecKadaneEntryBody : CStmt :=
   .seq vecKadaneSeed
   (.seq (.let_ "x" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "sum" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
   (.seq vecKadaneWhile
         (.return_ (.var "best"))))))

/-- The wrapping unsigned 2D index (`i * ncols + j`, CIR order). -/
def matAtIdx : CExpr :=
  .uadd (.umul (.var "i") (.var "ncols")) (.var "j")

def matAtEntryBody : CStmt :=
   .if_ (.ult matAtIdx (.stdVecLen "m"))
     (.return_ (.stdVecAt "m" matAtIdx))
     .fail

/-- Seed: `vis[u] = 1`, guarded (OOB seed takes `fail`, the
    `at()`-throw precedent). -/
def vecMarkCountSeed : CStmt :=
  .if_ (.ult (.var "u") (.stdVecLen "vis"))
    (.vecSet "vis" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
    .fail

/-- Loop body: gate `m[i] != 0` selects the checked accumulation of
    the `vis` read; the index always advances. -/
def vecMarkCountBody : CStmt :=
  .seq (.if_ (.une (.stdVecAt "m" (.var "i"))
              (.lit (.i32 (BitVec.ofNat 32 0))))
          (.assign "t" (.add (.var "t")
            (.stdVecAt "vis" (.var "i"))))
          .skip)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- Loop: `while (i < vis.size()) { gate; accumulate; advance }`. -/
def vecMarkCountWhile : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "vis")) vecMarkCountBody

def vecMarkCountEntryBody : CStmt :=
   .seq vecMarkCountSeed
   (.seq (.let_ "t" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
   (.seq vecMarkCountWhile
         (.return_ (.var "t")))))

def stackPushEntryBody : CStmt :=
   (.if_ (.ult (.var "top") (.stdVecLen "st"))
     (.seq (.vecSet "st" (.var "top") (.var "x"))
       (.return_ (.var "st")))
     .fail)

/-- Outer guard: `i + b.size() <= a.size()`, as
    `¬(a.size() < i + b.size())`. -/
def searchGuardOuter : CExpr :=
  .tif (.ult (.stdVecLen "a")
          (.uadd (.var "i") (.stdVecLen "b")))
    (.lit (.b false)) (.lit (.b true))

/-- Inner guard: `j < b.size()`. -/
def searchGuardInner : CExpr :=
  .ult (.var "j") (.stdVecLen "b")

/-- One inner step: mismatch breaks out of the window chase,
    otherwise both cursors bump. -/
def vecSearchInnerBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "k"))
                (.stdVecAt "b" (.var "j")))
            .break_
            .skip)
    (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The inner window chase. -/
def vecSearchInner : CStmt :=
  .while_ searchGuardInner vecSearchInnerBody

/-- Full match at the start: `j == b.size()` returns `i`. -/
def vecSearchHit : CStmt :=
  (.if_ (.ueq (.var "j") (.stdVecLen "b"))
    (.return_ (.var "i"))
    .skip)

/-- One outer step: plant the window, chase it, take a full match,
    otherwise advance the start. -/
def vecSearchOuterBody : CStmt :=
  (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq (.let_ "k" (.u 64) (.var "i"))
      (.seq vecSearchInner
        (.seq vecSearchHit
          (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- The outer start chase. -/
def vecSearchOuter : CStmt :=
  .while_ searchGuardOuter vecSearchOuterBody

def vecSearchEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecSearchOuter
       (.return_ (.stdVecLen "a"))))

/-- Leaf step: conditional `m` update, `j` advances. -/
def minIndexStep : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "a" (.var "j"))
                    (.stdVecAt "a" (.var "m")))
          (.assign "m" (.var "j"))
          .skip)
    (.assign "j"
      (.uadd (.var "j") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Leaf loop `while (j < len) step`. -/
def minIndexLoop : CStmt :=
  (.while_ (.ult (.var "j") (.stdVecLen "a")) minIndexStep)

/-- Leaf body: `m`/`j` prelude, forward min-scan, the minimum
    index returns. -/
def minIndexBody : CStmt :=
  (.seq (.let_ "m" (.u 64) (.var "lo"))
    (.seq (.let_ "j" (.u 64)
            (.uadd (.var "lo") (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq minIndexLoop
        (.return_ (.var "m")))))

def minIndexEntryBody : CStmt :=
   minIndexBody

/-- Outer step: per-iteration leaf call, unconditional swap of
    `v[i]` with `v[m]`, `i` advances. -/
def selectionSortStep : CStmt :=
  (.seq (.callRet "m" "_Z9min_indexRKSt6vectorIiSaIiEEm" ["v", "i"])
    (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
      (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "m")))
        (.seq (.vecSet "v" (.var "m") (.var "t"))
          (.assign "i"
            (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))))

/-- Outer loop `while (i < n) step`. -/
def selectionSortLoop : CStmt :=
  (.while_ (.ult (.var "i") (.var "n")) selectionSortStep)

def vecSelectionSortEntryBody : CStmt :=
   (.seq (.let_ "n" (.u 64) (.stdVecLen "v"))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq selectionSortLoop
         (.return_ (.var "v")))))

/-- Loop body: keep `v[r]` iff it differs from `x` — store it
    at the write cursor and advance `w`; the read cursor always
    advances. -/
def vecRemoveBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "v" (.var "r")) (.var "x"))
          (.seq (.vecSet "v" (.var "w") (.stdVecAt "v" (.var "r")))
            (.assign "w" (.uadd (.var "w") (.lit (.u64 1)))))
          .skip)
    (.assign "r" (.uadd (.var "r") (.lit (.u64 1)))))

/-- Loop `while (r < n) body`. -/
def vecRemoveLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "v")) vecRemoveBody)

/-- Loop body: rewrite `v[i]` as the checked sum of the current
    value and the previous output, then advance the cursor. -/
def vecPartialSumBody : CStmt :=
  (.seq (.vecSet "v" (.var "i")
          (.add (.stdVecAt "v" (.var "i"))
            (.stdVecAt "v" (.usub (.var "i") (.lit (.u64 1))))))
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`, entered with `i = 1`. -/
def vecPartialSumLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "v")) vecPartialSumBody)

/-- Loop body: guarded store of `in[i] + c`, advance. -/
def vecTransformBody : CStmt :=
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "out"))
            (.vecSet "out" (.var "i")
              (.add (.stdVecAt "in" (.var "i")) (.var "c")))
            .fail)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`. -/
def vecTransformLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "in")) vecTransformBody)

/-- Loop body: conditional swap of `v[i]` below the pivot to the
    store front, both counters advance. -/
def vecPartitionBody : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
            (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
              (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
                (.seq (.vecSet "v" (.var "s") (.var "t"))
                  (.assign "s"
                    (.uadd (.var "s") (.lit (.u64 1)))))))
            .skip)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))

/-- Loop `while (i < n) body`. -/
def vecPartitionLoop : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "v")) vecPartitionBody)

/-- Loop body: keep `a[r]` iff it differs from `x` — the checked
    `out.at(w)` store (loud on short `out`) and both cursors
    advance; the read cursor always advances. -/
def vecCopyIfBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) (.var "x"))
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w") (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w") (.lit (.u64 1)))))
            .fail)
          .skip)
    (.assign "r" (.uadd (.var "r") (.lit (.u64 1)))))

/-- Loop `while (r < n) body`. -/
def vecCopyIfLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "a")) vecCopyIfBody)

/-- Loop body: decrement `j` (the countdown, unconditional like
    the CIR `sub`), then — guarded by `w < out.size()` — store
    `a[j]` at `out[w]` and advance `w`; otherwise loud
    `AssertFail`. -/
def vecReverseCopyBody : CStmt :=
  (.seq (.assign "j"
           (.usub (.var "j") (.lit (.u64 (1 : BitVec 64)))))
    (.if_ (.ult (.var "w") (.stdVecLen "out"))
      (.seq (.vecSet "out" (.var "w")
               (.stdVecAt "a" (.var "j")))
        (.assign "w" (.uadd (.var "w")
          (.lit (.u64 (1 : BitVec 64))))))
      .fail))

/-- Loop `while (0 < j) body`. -/
def vecReverseCopyLoop : CStmt :=
  (.while_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.var "j"))
    vecReverseCopyBody)

/-- Loop body: `--j`, checked reads of both ends, crossed `vecSet`
    writes, `++i`. The `t` spill is a pure `let_` (loads/stores of
    the CIR alloca fuse to the direct word flow). -/
def vecReverseBody : CStmt :=
  (.seq (.assign "j" (.usub (.var "j") (.lit (.u64 1))))
    (.seq (.callRet "a" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "i"])
      (.seq (.callRet "b" "_ZNSt6vectorIiSaIiEE2atEm" ["v", "j"])
        (.seq (.vecSet "v" (.var "i") (.var "b"))
          (.seq (.vecSet "v" (.var "j") (.var "a"))
            (.assign "i" (.uadd (.var "i") (.lit (.u64 1)))))))))

/-- The swap loop `while (i < j) body`. -/
def vecReverseWhile : CStmt :=
  (.while_ (.ult (.var "i") (.var "j")) vecReverseBody)

def vecRemoveEntryBody : CStmt :=
   (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecRemoveLoop
         (.return_ (.var "w")))))

def vecPartialSumEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 1)))
     (.seq vecPartialSumLoop
       (.return_ (.var "v"))))

def vecTransformAddEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq vecTransformLoop
       (.return_ (.var "out"))))

def vecPartitionEntryBody : CStmt :=
   (.seq (.let_ "s" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecPartitionLoop
         (.return_ (.var "v")))))

def vecCopyIfEntryBody : CStmt :=
   (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq vecCopyIfLoop
         (.return_ (.var "w")))))

def vecReverseCopyEntryBody : CStmt :=
   (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
     (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "j" (.u 64) (.stdVecLen "a"))
         (.seq vecReverseCopyLoop
           (.return_ (.var "w"))))))

def vecReverseEntryBody : CStmt :=
   (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
     (.seq (.let_ "i" (.u 64) (.lit (.u64 0)))
       (.seq (.let_ "j" (.u 64) (.var "m"))
         (.seq (.let_ "t" (.i 32) (.lit (.i32 0)))
           (.seq vecReverseWhile
             (.return_ (.var "v")))))))

def vecSegReverseEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.var "lo"))
     (.seq (.let_ "j" (.u 64) (.var "hi"))
       (.seq vecReverseWhile
         (.return_ (.var "v")))))

def vecRotateEntryBody : CStmt :=
   (.seq (.callRet "m" "_ZNKSt6vectorIiSaIiEE4sizeEv" ["v"])
     (.seq (.let_ "z" (.u 64) (.lit (.u64 0)))
       (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "z", "k"])
         (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "k", "m"])
           (.seq (.callProg "v" "_Z15vec_seg_reverseRSt6vectorIiSaIiEEmm" ["v", "z", "m"])
             (.return_ (.var "v")))))))

/-- Main-loop guard: `i < a.size() && j < b.size()`, lowered by
    CIRGen as a short-circuit `cir.ternary` over the two
    `ult`s (the same `tif` shape as the intersection guard). -/
def unionGuard : CExpr :=
  .tif (.ult (.var "i") (.stdVecLen "a"))
    (.ult (.var "j") (.stdVecLen "b"))
    (.lit (.b false))

/-- Main-loop body: three-way signed head compare — record the
    strictly smaller head and advance its side plus the record
    cursor, or record once and advance both sides plus the
    record cursor on equal heads. -/
def vecUnionBody : CStmt :=
  (.if_ (.slt (.stdVecAt "a" (.var "i"))
              (.stdVecAt "b" (.var "j")))
    (.seq (.vecSet "out" (.var "w")
              (.stdVecAt "a" (.var "i")))
      (.seq (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1)))))))
    (.if_ (.slt (.stdVecAt "b" (.var "j"))
                (.stdVecAt "a" (.var "i")))
      (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "b" (.var "j")))
        (.seq (.assign "j" (.uadd (.var "j")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))
          (.assign "w" (.uadd (.var "w")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))))
      (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "a" (.var "i")))
        (.seq (.assign "i" (.uadd (.var "i")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))
          (.seq (.assign "j" (.uadd (.var "j")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.assign "w" (.uadd (.var "w")
                      (.lit (.u64 (BitVec.ofNat 64 1))))))))))

/-- The main union scan loop. -/
def vecUnionMain : CStmt :=
  .while_ unionGuard vecUnionBody

/-- Drain-`a` body: copy the survivor head, advance `i` and the
    record cursor (no branch — the survivor side is fixed). -/
def vecUnionDrainABody : CStmt :=
  (.seq (.vecSet "out" (.var "w")
            (.stdVecAt "a" (.var "i")))
    (.seq (.assign "i" (.uadd (.var "i")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Drain-`a` loop `while (i < a.size()) body`. -/
def vecUnionDrainA : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "a")) vecUnionDrainABody

/-- Drain-`b` body: copy the survivor head, advance `j` and the
    record cursor. -/
def vecUnionDrainBBody : CStmt :=
  (.seq (.vecSet "out" (.var "w")
            (.stdVecAt "b" (.var "j")))
    (.seq (.assign "j" (.uadd (.var "j")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Drain-`b` loop `while (j < b.size()) body`. -/
def vecUnionDrainB : CStmt :=
  .while_ (.ult (.var "j") (.stdVecLen "b")) vecUnionDrainBBody

/-- Main-loop guard: `i < a.size() && j < b.size()`, lowered by
    CIRGen as a short-circuit `cir.ternary` over the two
    `ult`s (the same `tif` shape as the union guard). -/
def differenceGuard : CExpr :=
  .tif (.ult (.var "i") (.stdVecLen "a"))
    (.ult (.var "j") (.stdVecLen "b"))
    (.lit (.b false))

/-- Main-loop body: three-way signed head compare — a strictly
    smaller left head is recorded and the `i` and `w` cursors
    bump; a strictly smaller right head advances only `j`;
    equal heads advance both and record nothing. -/
def vecDifferenceBody : CStmt :=
  (.if_ (.slt (.stdVecAt "a" (.var "i"))
              (.stdVecAt "b" (.var "j")))
    (.seq (.vecSet "out" (.var "w")
              (.stdVecAt "a" (.var "i")))
      (.seq (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1)))))))
    (.if_ (.slt (.stdVecAt "b" (.var "j"))
                (.stdVecAt "a" (.var "i")))
      (.assign "j" (.uadd (.var "j")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.assign "i" (.uadd (.var "i")
                (.lit (.u64 (BitVec.ofNat 64 1)))))
        (.assign "j" (.uadd (.var "j")
                (.lit (.u64 (BitVec.ofNat 64 1))))))))

/-- The main difference scan loop. -/
def vecDifferenceMain : CStmt :=
  .while_ differenceGuard vecDifferenceBody

/-- Drain body: copy the left survivor head, advance `i` and the
    record cursor (no branch — the survivor side is fixed). -/
def vecDifferenceDrainBody : CStmt :=
  (.seq (.vecSet "out" (.var "w")
            (.stdVecAt "a" (.var "i")))
    (.seq (.assign "i" (.uadd (.var "i")
              (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Drain loop `while (i < a.size()) body` (no drain-`b`:
    leftover right elements are never recorded). -/
def vecDifferenceDrain : CStmt :=
  .while_ (.ult (.var "i") (.stdVecLen "a")) vecDifferenceDrainBody

/-- Loop guard: `i < a.size() && j < b.size()`, lowered by CIRGen
    as a short-circuit `cir.ternary` over the two `ult`s. -/
def intersectGuard : CExpr :=
  .tif (.ult (.var "i") (.stdVecLen "a"))
    (.ult (.var "j") (.stdVecLen "b"))
    (.lit (.b false))

/-- Loop body: three-way signed head compare — advance the smaller
    side, or write the common head once and advance both cursors
    plus the record cursor. -/
def vecIntersectBody : CStmt :=
  (.if_ (.slt (.stdVecAt "a" (.var "i"))
              (.stdVecAt "b" (.var "j")))
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.if_ (.slt (.stdVecAt "b" (.var "j"))
                (.stdVecAt "a" (.var "i")))
      (.assign "j" (.uadd (.var "j")
        (.lit (.u64 (BitVec.ofNat 64 1)))))
      (.seq (.vecSet "out" (.var "w")
                (.stdVecAt "a" (.var "i")))
        (.seq (.assign "i" (.uadd (.var "i")
                  (.lit (.u64 (BitVec.ofNat 64 1)))))
          (.seq (.assign "j" (.uadd (.var "j")
                    (.lit (.u64 (BitVec.ofNat 64 1)))))
            (.assign "w" (.uadd (.var "w")
                      (.lit (.u64 (BitVec.ofNat 64 1))))))))))

/-- The intersection scan loop. -/
def vecIntersectLoop : CStmt :=
  .while_ intersectGuard vecIntersectBody

/-- Main-loop body: compare heads, store the smaller, advance. -/
def vecMergeMainBody : CStmt :=
  (.if_ (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "b" (.var "j")))
    (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
              (.vecSet "out" (.var "k") (.stdVecAt "a" (.var "i")))
              .fail)
      (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
        (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))
    (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
              (.vecSet "out" (.var "k") (.stdVecAt "b" (.var "j")))
              .fail)
      (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 1))))
        (.assign "k" (.uadd (.var "k") (.lit (.u64 1)))))))

/-- Main loop `while (i < na && j < nb) body` (short-circuit `&&` as
    the pure ternary). -/
def vecMergeMain : CStmt :=
  (.while_ (.tif (.ult (.var "i") (.stdVecLen "a"))
              (.ult (.var "j") (.stdVecLen "b"))
              (.lit (.b false)))
    vecMergeMainBody)

/-- Drain-`a` body: copy the head, advance. -/
def vecMergeDrainABody : CStmt :=
  (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
            (.vecSet "out" (.var "k") (.stdVecAt "a" (.var "i")))
            .fail)
    (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))

/-- Drain-`a` loop `while (i < na) body`. -/
def vecMergeDrainA : CStmt :=
  (.while_ (.ult (.var "i") (.stdVecLen "a")) vecMergeDrainABody)

/-- Drain-`b` body: copy the head, advance. -/
def vecMergeDrainBBody : CStmt :=
  (.seq (.if_ (.ult (.var "k") (.stdVecLen "out"))
            (.vecSet "out" (.var "k") (.stdVecAt "b" (.var "j")))
            .fail)
    (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 1))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))

/-- Drain-`b` loop `while (j < nb) body`. -/
def vecMergeDrainB : CStmt :=
  (.while_ (.ult (.var "j") (.stdVecLen "b")) vecMergeDrainBBody)

/-- Main-loop body: compare the two heads, store the smaller, advance. -/
def mergeRunsMainBody : CStmt :=
  (.if_ (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j")))
    (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
              (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "i")))
              .fail)
      (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
        (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))
    (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
              (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "j")))
              .fail)
      (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 1))))
        (.assign "k" (.uadd (.var "k") (.lit (.u64 1)))))))

/-- Main loop `while (i < mid && j < hi) body` (short-circuit `&&` as
    the pure ternary). -/
def mergeRunsMain : CStmt :=
  (.while_ (.tif (.ult (.var "i") (.var "mid"))
              (.ult (.var "j") (.var "hi"))
              (.lit (.b false)))
    mergeRunsMainBody)

/-- Drain-`i` body: copy the head, advance. -/
def mergeRunsDrainIBody : CStmt :=
  (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
            (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "i")))
            .fail)
    (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))

/-- Drain-`i` loop `while (i < mid) body`. -/
def mergeRunsDrainI : CStmt :=
  (.while_ (.ult (.var "i") (.var "mid")) mergeRunsDrainIBody)

/-- Drain-`j` body: copy the head, advance. -/
def mergeRunsDrainJBody : CStmt :=
  (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
            (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "j")))
            .fail)
    (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 1))))
      (.assign "k" (.uadd (.var "k") (.lit (.u64 1))))))

/-- Drain-`j` loop `while (j < hi) body`. -/
def mergeRunsDrainJ : CStmt :=
  (.while_ (.ult (.var "j") (.var "hi")) mergeRunsDrainJBody)

/-- Clamp `mid` to `n` (no-op else-branch). -/
def sortClampMid : CStmt :=
  (.if_ (.ult (.var "n") (.var "mid"))
    (.assign "mid" (.var "n")) .skip)

/-- Clamp `hi` to `n` (no-op else-branch). -/
def sortClampHi : CStmt :=
  (.if_ (.ult (.var "n") (.var "hi"))
    (.assign "hi" (.var "n")) .skip)

/-- One segment call (rebinds `"tmp"` to the merged run). -/
def sortSegCall : CStmt :=
  (.callShare "tmp" "_Z10merge_runsRKSt6vectorIiSaIiEERS1_mmm" ["a", "tmp", "lo", "mid", "hi"])

/-- Copy-back body: fused `tmp` read + `a` write, advance `t`. -/
def sortCopyBody : CStmt :=
  (.seq (.if_ (.ult (.var "t") (.stdVecLen "tmp"))
            (.vecSet "a" (.var "t") (.stdVecAt "tmp" (.var "t")))
            .fail)
    (.assign "t" (.uadd (.var "t") (.lit (.u64 1)))))

/-- Copy-back loop `while (t < hi) body`. -/
def sortCopyBack : CStmt :=
  (.while_ (.ult (.var "t") (.var "hi")) sortCopyBody)

/-- Segment-loop body: bounds, clamps, call, copy-back, advance. -/
def sortSegBody : CStmt :=
  (.seq (.assign "mid" (.uadd (.var "lo") (.var "width")))
    (.seq sortClampMid
      (.seq (.assign "hi"
              (.uadd (.uadd (.var "lo") (.var "width")) (.var "width")))
        (.seq sortClampHi
          (.seq sortSegCall
            (.seq (.assign "t" (.var "lo"))
              (.seq sortCopyBack
                (.assign "lo"
                  (.uadd (.uadd (.var "lo") (.var "width"))
                    (.var "width"))))))))))

/-- Segment loop `while (lo < n) body`. -/
def sortSegLoop : CStmt :=
  (.while_ (.ult (.var "lo") (.var "n")) sortSegBody)

/-- Outer-loop body: reset `lo`, run the segments, double `width`. -/
def sortOuterBody : CStmt :=
  (.seq (.assign "lo" (.lit (.u64 (BitVec.ofNat 64 0))))
    (.seq sortSegLoop
      (.assign "width"
        (.uadd (.var "width") (.var "width")))))

/-- Outer loop `while (width < n) body`. -/
def sortOuterLoop : CStmt :=
  (.while_ (.ult (.var "width") (.var "n")) sortOuterBody)

/-- Loop body: keeper test `a[r] < pivot` (signed); keepers
    store at `yes[wYes]` under the `wYes` guard, droppers at
    `no[wNo]` under the `wNo` guard; the read cursor always
    advances. -/
def vecPartitionCopyBody : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "a" (.var "r")) (.var "pivot"))
          (.if_ (.ult (.var "wYes") (.stdVecLen "yes"))
            (.seq (.vecSet "yes" (.var "wYes")
                     (.stdVecAt "a" (.var "r")))
              (.assign "wYes" (.uadd (.var "wYes")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail)
          (.if_ (.ult (.var "wNo") (.stdVecLen "no"))
            (.seq (.vecSet "no" (.var "wNo")
                     (.stdVecAt "a" (.var "r")))
              (.assign "wNo" (.uadd (.var "wNo")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail))
    (.assign "r" (.uadd (.var "r")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Loop `while (r < n) body`. -/
def vecPartitionCopyLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "a")) vecPartitionCopyBody)

/-- Previous-survivor read shared by the keep test (the
    `w - 1` predecessor index). -/
def vecUniquePrev : CExpr :=
  (.stdVecAt "v" (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))))

/-- Loop body: keep `v[r]` iff it differs from the previous
    survivor `v[w - 1]` — store it at the write cursor and advance
    `w`; the read cursor always advances. -/
def vecUniqueBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "v" (.var "r")) vecUniquePrev)
          (.seq (.vecSet "v" (.var "w") (.stdVecAt "v" (.var "r")))
            (.assign "w" (.uadd (.var "w")
              (.lit (.u64 (BitVec.ofNat 64 1))))))
          .skip)
    (.assign "r" (.uadd (.var "r")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Loop `while (r < n) body`. -/
def vecUniqueLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "v")) vecUniqueBody)

/-- Seed store: `out.at(0) = a.at(0)` through the checked `at()`
    path (the `ult` guard with `.fail`, so an empty `out` is a
    loud `AssertFail`); the `a` read is direct (the entry
    early exit guarantees `a` is nonempty). -/
def vecUniqueCopySeed : CStmt :=
  (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "out"))
    (.vecSet "out" (.lit (.u64 (BitVec.ofNat 64 0)))
      (.stdVecAt "a" (.lit (.u64 (BitVec.ofNat 64 0)))))
    .fail)

/-- Previous-survivor read shared by the keep test (the
    `w - 1` predecessor index into the record). -/
def vecUniqueCopyPrev : CExpr :=
  (.stdVecAt "out" (.usub (.var "w") (.lit (.u64 (1 : BitVec 64)))))

/-- Loop body: keep `a[r]` iff it differs from the last
    recorded survivor `out[w - 1]` — the checked `out.at(w)`
    store (loud on short `out`) and both cursors advance; the
    read cursor always advances. -/
def vecUniqueCopyBody : CStmt :=
  (.seq (.if_ (.une (.stdVecAt "a" (.var "r")) vecUniqueCopyPrev)
          (.if_ (.ult (.var "w") (.stdVecLen "out"))
            (.seq (.vecSet "out" (.var "w")
                      (.stdVecAt "a" (.var "r")))
              (.assign "w" (.uadd (.var "w")
                (.lit (.u64 (BitVec.ofNat 64 1))))))
            .fail)
          .skip)
    (.assign "r" (.uadd (.var "r")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Loop `while (r < n) body`. -/
def vecUniqueCopyLoop : CStmt :=
  (.while_ (.ult (.var "r") (.stdVecLen "a")) vecUniqueCopyBody)

def vecUnionEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecUnionMain
           (.seq vecUnionDrainA
             (.seq vecUnionDrainB
               (.return_ (.var "w"))))))))

def vecDifferenceEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecDifferenceMain
           (.seq vecDifferenceDrain
             (.return_ (.var "w")))))))

def vecIntersectEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecIntersectLoop
           (.return_ (.var "w"))))))

def vecMergeIntoEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "j" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "k" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecMergeMain
           (.seq vecMergeDrainA
             (.seq vecMergeDrainB
               (.return_ (.var "out"))))))))

def mergeRunsEntryBody : CStmt :=
   (.seq (.let_ "i" (.u 64) (.var "lo"))
     (.seq (.let_ "j" (.u 64) (.var "mid"))
       (.seq (.let_ "k" (.u 64) (.var "lo"))
         (.seq mergeRunsMain
           (.seq mergeRunsDrainI
             (.seq mergeRunsDrainJ
               (.return_ (.var "tmp"))))))))

def vecMergeSortEntryBody : CStmt :=
   (.seq (.let_ "n" (.u 64) (.stdVecLen "a"))
     (.seq (.let_ "width" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
       (.seq (.let_ "lo" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq (.let_ "mid" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
           (.seq (.let_ "hi" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
             (.seq (.let_ "t" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
               (.seq sortOuterLoop
                 (.return_ (.var "a")))))))))

def vecPartitionCopyEntryBody : CStmt :=
   (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
     (.seq (.let_ "wYes" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
       (.seq (.let_ "wNo" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
         (.seq vecPartitionCopyLoop
           (.return_ (.var "wYes"))))))

def vecUniqueEntryBody : CStmt :=
   (.seq (.if_ (.ueq (.stdVecLen "v")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
     (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
       (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
         (.seq vecUniqueLoop
           (.return_ (.var "w"))))))

def vecUniqueCopyEntryBody : CStmt :=
   (.seq (.if_ (.ueq (.stdVecLen "a")
                  (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
            .skip)
     (.seq vecUniqueCopySeed
       (.seq (.let_ "w" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
         (.seq (.let_ "r" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
           (.seq vecUniqueCopyLoop
             (.return_ (.var "w")))))))

/-- Partition loop body: conditional swap of `v[i]` below the pivot
    to the store front, then advance `i`. -/
def qsPartBody : CStmt :=
  (.seq (.if_ (.slt (.stdVecAt "v" (.var "i")) (.var "pivot"))
            (.seq (.let_ "t" (.i 32) (.stdVecAt "v" (.var "i")))
              (.seq (.vecSet "v" (.var "i") (.stdVecAt "v" (.var "s")))
                (.seq (.vecSet "v" (.var "s") (.var "t"))
                  (.assign "s"
                    (.uadd (.var "s") (.lit (.u64 (BitVec.ofNat 64 1))))))))
            .skip)
    (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- Partition loop `while (i < hi - 1) body`. -/
def qsPartLoop : CStmt :=
  (.while_ (.ult (.var "i")
    (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))) qsPartBody)

/-- Pivot place: `v[hi-1] ↔ v[s]` via the fused read/write pair. -/
def qsPlacePivot : CStmt :=
  (.seq (.vecSet "v"
          (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))
          (.stdVecAt "v" (.var "s")))
    (.vecSet "v" (.var "s") (.var "pivot")))

/-- Left self-call on `[lo, s)` (rebinds `"v"` to the sorted words). -/
def qsCallLeft : CStmt :=
  (.callProg "v" "_Z13vec_quicksortRSt6vectorIiSaIiEEmm" ["v", "lo", "s"])

/-- Right self-call on `[s+1, hi)` (rebinds `"v"` again). -/
def qsCallRight : CStmt :=
  (.callProg "v" "_Z13vec_quicksortRSt6vectorIiSaIiEEmm" ["v", "s1", "hi"])

/-- The G2 row index (`v * n + u`, CIR order). -/
def dfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded stack
    push of the source (each miss is the `at()`-throw). -/
def dfsSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
          (.vecSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "st"))
          (.vecSet "st" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.i32ofU64 (.var "src")))
          .fail)
  (.seq (.let_ "top" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))))))

/-- One inner push: guarded stack store plus the wrapping cursor
    and count advances. -/
def dfsPush : CStmt :=
  .seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.vecSet "st" (.var "top") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "top" (.uadd (.var "top")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    push, and the `u` advance (which always runs). -/
def dfsInnerBody : CStmt :=
  .seq (.if_ (.ult dfsRowIdx (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" dfsRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  dfsPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def dfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) dfsInnerBody

/-- One drain iteration: pop, guarded widening read, `u` reset,
    then the row scan. -/
def dfsOuterBody : CStmt :=
  .seq (.assign "top" (.usub (.var "top")
          (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.if_ (.ult (.var "top") (.stdVecLen "st"))
          (.assign "v" (.u64ofI32 (.stdVecAt "st" (.var "top"))))
          .fail)
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsInner))

/-- The stack drain: `top != 0`. -/
def dfsOuter : CStmt :=
  .while_ (.une (.var "top") (.lit (.u64 (BitVec.ofNat 64 0))))
    dfsOuterBody

/-- The G2 row index (`v * n + u`, CIR order). -/
def bfsRowIdx : CExpr :=
  .uadd (.umul (.var "v") (.var "n")) (.var "u")

/-- The fused entry seed: guarded visited mark plus guarded queue
    enqueue of the source (each miss is the `at()`-throw). -/
def bfsSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "vis"))
          (.vecSet "vis" (.var "src") (.lit (.i32 1)))
          .fail)
  (.seq (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 0))) (.stdVecLen "q"))
          (.vecSet "q" (.lit (.u64 (BitVec.ofNat 64 0)))
            (.i32ofU64 (.var "src")))
          .fail)
  (.seq (.let_ "head" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.let_ "tail" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "count" (.u 64) (.lit (.u64 (BitVec.ofNat 64 1))))
  (.seq (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "u" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))))))))

/-- One inner enqueue: guarded queue store plus the wrapping tail
    and count advances. -/
def bfsPush : CStmt :=
  .seq (.if_ (.ult (.var "tail") (.stdVecLen "q"))
          (.vecSet "q" (.var "tail") (.i32ofU64 (.var "u")))
          .fail)
  (.seq (.assign "tail" (.uadd (.var "tail")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
    (.assign "count" (.uadd (.var "count")
      (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One row-scan iteration: the matrix guard, the two gates, the
    enqueue, and the `u` advance (which always runs). -/
def bfsInnerBody : CStmt :=
  .seq (.if_ (.ult bfsRowIdx (.stdVecLen "m"))
          (.if_ (.une (.stdVecAt "m" bfsRowIdx)
                  (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_ (.ult (.var "u") (.stdVecLen "vis"))
              (.if_ (.ueq (.stdVecAt "vis" (.var "u"))
                      (.lit (.i32 (BitVec.ofNat 32 0))))
                (.seq (.vecSet "vis" (.var "u")
                         (.lit (.i32 (BitVec.ofNat 32 1))))
                  bfsPush)
                .skip)
              .fail)
            .skip)
          .fail)
       (.assign "u" (.uadd (.var "u")
         (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The row scan: `u` runs `0..n`. -/
def bfsInner : CStmt :=
  .while_ (.ult (.var "u") (.var "n")) bfsInnerBody

/-- One drain iteration: guarded widening dequeue read, guarded
    visit record at the same head, head advance, `u` reset, then
    the row scan. -/
def bfsOuterBody : CStmt :=
  .seq (.if_ (.ult (.var "head") (.stdVecLen "q"))
          (.assign "v" (.u64ofI32 (.stdVecAt "q" (.var "head"))))
          .fail)
  (.seq (.if_ (.ult (.var "head") (.stdVecLen "order"))
          (.vecSet "order" (.var "head") (.i32ofU64 (.var "v")))
          .fail)
  (.seq (.assign "head" (.uadd (.var "head")
            (.lit (.u64 (BitVec.ofNat 64 1)))))
  (.seq (.assign "u" (.lit (.u64 (BitVec.ofNat 64 0))))
    bfsInner)))

/-- The queue drain: `head != tail`. -/
def bfsOuter : CStmt :=
  .while_ (.une (.var "head") (.var "tail"))
    bfsOuterBody

/-- The `INF` sentinel (`1_000_000_000`, far above every real distance). -/
def dijkstraInf : BitVec 32 := BitVec.ofNat 32 1000000000

/-- Unreachable check: return `0` when `dist[dst]` is `INF`, else skip. -/
def dijkstraCheckDst : CStmt :=
  (.if_ (.ult (.var "dst") (.stdVecLen "dist"))
    (.if_ (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 dijkstraInf)))
      (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
      .skip)
    .fail)

/-- The `prev` empty sentinel (`-1`, two's complement). -/
def dijkstraNegOne : BitVec 32 := BitVec.ofNat 32 4294967295

/-- One init iteration: guarded `dist`/`prev`/`done` writes plus the
    `i` advance (which always runs). -/
def dijkstraInitBody : CStmt :=
  .seq (.if_ (.ult (.var "i") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "i") (.lit (.i32 dijkstraInf)))
          .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
            (.vecSet "prev" (.var "i") (.lit (.i32 dijkstraNegOne)))
            .fail)
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
            (.vecSet "done" (.var "i") (.lit (.i32 (BitVec.ofNat 32 0))))
            .fail)
    (.assign "i" (.uadd (.var "i")
      (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The init scan: `i` runs `0..n`. -/
def dijkstraInit : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraInitBody

/-- The G2 flat index (`u * n + v`, CIR order). -/
def dijkstraRowIdx : CExpr :=
  .uadd (.umul (.var "u") (.var "n")) (.var "v")

/-- One relax iteration: the matrix read, the three gates, the
    guarded add, the conditional update, and the `v` advance
    (which always runs). -/
def dijkstraRelaxBody : CStmt :=
(.seq
  (.if_
    (.ult dijkstraRowIdx (.stdVecLen "m"))
    (.seq
      (.assign "w" (.stdVecAt "m" dijkstraRowIdx))
      (.if_
        (.une (.var "w") (.lit (.i32 (BitVec.ofNat 32 0))))
        (.if_
          (.ult (.var "v") (.stdVecLen "done"))
          (.if_
            (.ueq (.stdVecAt "done" (.var "v")) (.lit (.i32 (BitVec.ofNat 32 0))))
            (.if_
              (.ult (.var "u") (.stdVecLen "dist"))
              (.if_
                (.une (.stdVecAt "dist" (.var "u")) (.lit (.i32 dijkstraInf)))
                (.seq
                  (.assign "nd"
                    (.add (.stdVecAt "dist" (.var "u")) (.var "w")))
                  (.if_
                    (.ult (.var "v") (.stdVecLen "dist"))
                    (.if_
                      (.slt (.var "nd") (.stdVecAt "dist" (.var "v")))
                      (.if_ (.ult (.var "v") (.stdVecLen "dist"))
                        (.if_ (.ult (.var "v") (.stdVecLen "prev"))
                          (.seq (.vecSet "dist" (.var "v") (.var "nd"))
                            (.vecSet "prev" (.var "v") (.i32ofU64 (.var "u"))))
                          .fail)
                        .fail)
                      .skip) .fail)) .skip) .fail) .skip) .fail) .skip)) .fail)
  (.assign "v"
    (.uadd (.var "v") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The relax scan: `v` runs `0..n`. -/
def dijkstraRelax : CStmt :=
  .while_ (.ult (.var "v") (.var "n")) dijkstraRelaxBody

/-- One select iteration: the two gates, the `best`/`u` update on a
    strict improvement, and the `i` advance (which always runs). -/
def dijkstraSelectBody : CStmt :=
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
    (.if_ (.ueq (.stdVecAt "done" (.var "i"))
        (.lit (.i32 (BitVec.ofNat 32 0))))
      (.if_ (.ult (.var "i") (.stdVecLen "dist"))
        (.if_ (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
          (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
            (.assign "u" (.var "i")))
          .skip)
        .fail)
      .skip)
    .fail)
  (.assign "i" (.uadd (.var "i")
    (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- The select scan: `i` runs `0..n`. -/
def dijkstraSelect : CStmt :=
  .while_ (.ult (.var "i") (.var "n")) dijkstraSelectBody

/-- Settle step: guarded `done[u] = 1` plus the `settled` advance
    (which always runs). -/
def dijkstraSettle : CStmt :=
  (.seq
    (.if_ (.ult (.var "u") (.stdVecLen "done"))
      (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
      .fail)
    (.assign "settled"
      (.uadd (.var "settled") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One outer round: reset, select, break-or-continue, settle, relax. -/
def dijkstraOuterBody : CStmt :=
  (.seq (.assign "u" (.var "n"))
  (.seq (.assign "best" (.lit (.i32 dijkstraInf)))
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraSelect
  (.seq (.if_ (.une (.var "u") (.var "n"))
           (.if_ (.une (.var "best") (.lit (.i32 dijkstraInf)))
             .skip .break_)
           .break_)
  (.seq dijkstraSettle
  (.seq (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0))))
    dijkstraRelax)))))))

/-- The outer loop: settle at most `n` vertices. -/
def dijkstraOuter : CStmt :=
  .while_ (.ult (.var "settled") (.var "n")) dijkstraOuterBody

/-- One reverse iteration: `j = len - 1 - i`, the guarded `t`-swap,
    and the `i` advance (which always runs). -/
def dijkstraReverseBody : CStmt :=
  (.seq (.assign "j"
           (.usub (.usub (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))
             (.var "i")))
  (.seq (.if_ (.ult (.var "i") (.stdVecLen "path"))
           (.if_ (.ult (.var "j") (.stdVecLen "path"))
             (.seq (.assign "t" (.stdVecAt "path" (.var "i")))
             (.seq (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
                   (.vecSet "path" (.var "j") (.var "t"))))
             .fail)
           .fail)
  (.assign "i"
    (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The in-place reversal: `path[0..len]` into forward order. -/
def dijkstraReverse : CStmt :=
  .while_ (.ult
    (.uadd (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
      (.lit (.u64 (BitVec.ofNat 64 1))))
    (.var "len")) dijkstraReverseBody

/-- The seed: guarded `dist[src] = 0` plus guarded `prev[src] = -1`. -/
def dijkstraSeed : CStmt :=
  .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
          (.vecSet "dist" (.var "src")
            (.lit (.i32 (BitVec.ofNat 32 0))))
          .fail)
    (.if_ (.ult (.var "src") (.stdVecLen "prev"))
          (.vecSet "prev" (.var "src")
            (.lit (.i32 dijkstraNegOne)))
          .fail)

/-- `src` append: guarded `path[len] = src` plus `len++`. -/
def dijkstraSrcAppend : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
      .fail)
    (.assign "len"
      (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1))))))

/-- One walk iteration: the guarded `path` store, the guarded `prev`
    step, and the `len` advance (which always runs). -/
def dijkstraWalkBody : CStmt :=
  (.seq
    (.if_ (.ult (.var "len") (.stdVecLen "path"))
      (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
      .fail)
    (.seq
      (.if_ (.ult (.var "cur") (.stdVecLen "prev"))
        (.assign "cur" (.u64ofI32 (.stdVecAt "prev" (.var "cur"))))
        .fail)
      (.assign "len"
        (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- The `prev`-chain walk: `cur` runs from `dst` back to `src`. -/
def dijkstraWalk : CStmt :=
  .while_ (.une (.var "cur") (.var "src")) dijkstraWalkBody

/-- Whole-program entry. -/
def dijkstraEntry : CStmt :=
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraInit
  (.seq dijkstraSeed
  (.seq (.assign "settled" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraOuter
  (.seq dijkstraCheckDst
  (.seq (.assign "len" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq (.assign "cur" (.var "dst"))
  (.seq dijkstraWalk
  (.seq dijkstraSrcAppend
  (.seq (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq dijkstraReverse
    (.return_ (.var "len"))))))))))))))

/-- Seed: `i = last = B = n`; the remaining cursors start at
    zero (never read before their first bind, and `envUpdate`
    needs every assigned slot present). Matches `mkHeapEnv`. -/
def heapSeed : CStmt :=
  .seq (.let_ "i" (.u 64) (.var "n"))
  (.seq (.let_ "last" (.u 64) (.var "n"))
  (.seq (.let_ "B" (.u 64) (.var "n"))
  (.seq (.let_ "root" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "child" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "other" (.u 64) (.lit (.u64 0)))
  (.seq (.let_ "aR" (.i 32) (.lit (.i32 0)))
    (.let_ "aC" (.i 32) (.lit (.i32 0)))))))))

/-- Child indices: `child = 2*root+1`, `other = child+1`
    (wrapping `u64`). -/
def siftIdx : CStmt :=
  .seq (.assign "child"
    (.uadd (.umul (.var "root") (.lit (.u64 2))) (.lit (.u64 1))))
  (.assign "other" (.uadd (.var "child") (.lit (.u64 1))))

/-- Child pick: `if other < B and v[other] > v[child]`, take
    `other` (nested `if_`, the `&&` shape — the `at()` reads
    run only under the bound guard). -/
def siftPick : CStmt :=
  .if_ (.ult (.var "other") (.var "B"))
    (.if_ (.slt (.stdVecAt "v" (.var "child"))
              (.stdVecAt "v" (.var "other")))
      (.assign "child" (.var "other"))
      .skip)
    .skip

/-- Compare binds + swap-or-break: read both words (miss is
    loud), swap through `vecSet` and advance on `aR < aC`,
    `break` otherwise. -/
def siftSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.var "root")))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "child")))
  (.if_ (.slt (.var "aR") (.var "aC"))
    (.seq (.vecSet "v" (.var "root") (.var "aC"))
      (.seq (.vecSet "v" (.var "child") (.var "aR"))
        (.assign "root" (.var "child"))))
    .break_))

/-- One sift iteration: indices, bound-break exit, pick,
    compare binds, swap-or-break (fall-through re-sifts). -/
def heapSiftBody : CStmt :=
  .seq siftIdx
  (.if_ (.ult (.var "child") (.var "B"))
    (.seq siftPick siftSwap)
    .break_)

/-- The sift: `while (true)` with break exits. -/
def heapSift : CStmt :=
  .while_ (.lit (.b true)) heapSiftBody

/-- Heapify drain body: `i--`, sift from `i`. -/
def heapDrainBody : CStmt :=
  .seq (.assign "i" (.usub (.var "i") (.lit (.u64 1))))
  (.seq (.assign "root" (.var "i"))
    heapSift)

/-- Heapify drain: `while (i != 0)`. -/
def heapDrain : CStmt :=
  .while_ (.une (.var "i") (.lit (.u64 0))) heapDrainBody

/-- Extract swap: exchange root/last words, shrink the sift
    bound to the new `last`. -/
def extrSwap : CStmt :=
  .seq (.assign "aR" (.stdVecAt "v" (.lit (.u64 0))))
  (.seq (.assign "aC" (.stdVecAt "v" (.var "last")))
  (.seq (.vecSet "v" (.lit (.u64 0)) (.var "aC"))
  (.seq (.vecSet "v" (.var "last") (.var "aR"))
    (.assign "B" (.var "last")))))

/-- Extract drain body: `last--`, swap, sift from the root. -/
def extrDrainBody : CStmt :=
  .seq (.assign "last" (.usub (.var "last") (.lit (.u64 1))))
  (.seq extrSwap
  (.seq (.assign "root" (.lit (.u64 0)))
    heapSift))

/-- Extract drain: `while (last != 0)`. -/
def extrDrain : CStmt :=
  .while_ (.une (.var "last") (.lit (.u64 0))) extrDrainBody

def vecQuicksortEntryBody : CStmt :=
   (.if_ (.ult (.var "lo") (.var "hi"))
     (.if_ (.ult (.lit (.u64 (BitVec.ofNat 64 1)))
               (.usub (.var "hi") (.var "lo")))
       (.seq (.let_ "pivot" (.i 32)
               (.stdVecAt "v"
                 (.usub (.var "hi") (.lit (.u64 (BitVec.ofNat 64 1))))))
         (.seq (.let_ "s" (.u 64) (.var "lo"))
           (.seq (.let_ "i" (.u 64) (.var "lo"))
             (.seq qsPartLoop
               (.seq qsPlacePivot
                 (.seq (.let_ "s1" (.u 64)
                         (.uadd (.var "s")
                           (.lit (.u64 (BitVec.ofNat 64 1)))))
                   (.seq qsCallLeft
                     (.seq qsCallRight
                       (.return_ (.var "v"))))))))))
       (.return_ (.var "v")))
     (.return_ (.var "v")))

def dfsReachableEntryBody : CStmt :=
   (.seq dfsSeed (.seq dfsOuter (.return_ (.var "count"))))

def bfsOrderEntryBody : CStmt :=
   (.seq bfsSeed (.seq bfsOuter (.return_ (.var "count"))))

def dijkstraEntryBody : CStmt :=
   dijkstraEntry

def heapSortEntryBody : CStmt :=
   (.seq heapSeed
     (.seq heapDrain
       (.seq extrDrain
         (.return_ (.var "v")))))

end Lower

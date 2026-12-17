/-
Circe.Emit.VecDijkstra.Entry — R-slice whole-program entry: init,
seed, outer loop, unreachable check, walk, src append, reverse, and
the length return.

The corpus (`tests/cpp/dijkstra.cpp`) is a single monolithic entry
(R0 verdict): the `i`-loop init plus `src` seed, `settled = 0`, the
`settled < n` outer loop, the `dist[dst] == INF` early `return 0`,
`len = 0` / `cur = dst` setup, the `prev`-chain walk, the `src`
append, the in-place reversal, and `return len`. Each scan resets
its own loop variable (`i` before init and reverse, `v` inside the
outer body, `len`/`cur` before the walk); the break and early
return propagate through the surrounding sequences.
-/
import Circe.Emit.VecDijkstra.Tail
import Circe.Emit.VecDijkstra.Outer


/-- Entry forward: the whole pipeline, returning the length and the
    final `dist` / `prev` / `done` / `path` lists. -/
def dijkstraEntryFwd (F : Nat) (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst : BitVec 64) :
    Result (BitVec 64 × List (BitVec 32) × List (BitVec 32) ×
      List (BitVec 32) × List (BitVec 32)) :=
  match dijkstraInitFwd F distL prevL doneL n 0 with
  | .error e => .error e
  | .ok (dist1, prev1, done1, _) =>
    match dist1[src.toNat]? with
    | none => .error .AssertFail
    | some _ =>
      match prev1[src.toNat]? with
      | none => .error .AssertFail
      | some _ =>
        match dijkstraOuterFwd F mL
            (dist1.set src.toNat (BitVec.ofNat 32 0))
            (prev1.set src.toNat dijkstraNegOne) done1 n 0 with
        | .error e => .error e
        | .ok (dist3, prev3, done3, _) =>
          match dist3[dst.toNat]? with
          | none => .error .AssertFail
          | some d =>
            if d == dijkstraInf then .ok (0, dist3, prev3, done3, pathL)
            else
              match dijkstraWalkFwd F pathL prev3 0 dst src with
              | .error e => .error e
              | .ok (path1, len1, cur1) =>
                match dijkstraSrcAppendFwd path1 len1 src with
                | .error e => .error e
                | .ok (path2, len2) =>
                  match dijkstraReverseFwd F path2 len2 0 with
                  | .error e => .error e
                  | .ok (path3, _) => .ok (len2, dist3, prev3, done3, path3)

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

/-- Canonical CoreIR for `dijkstra`: the fused init + seed, the
    outer settle/relax drain with the all-unreachable break, the
    unreachable early return, the `prev`-chain walk, the `src`
    append, the in-place reversal, and the length return. -/
def dijkstraFunc : Func :=
  ⟨dijkstraName,
   [{ name := "m", ty := stdVecObjTy, role := .sharedBorrow },
    { name := "dist", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "prev", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "done", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "path", ty := stdVecObjTy, role := .mutBorrow 0 },
    { name := "n", ty := .u 64, role := .owned },
    { name := "src", ty := .u 64, role := .owned },
    { name := "dst", ty := .u 64, role := .owned }],
   .u 64,
   dijkstraEntry⟩

/-- Step 1.7 generic-lowering twin body for `dijkstra`: guard-
    spliced loops, pend-materialized reseeds, hazard-hoisted swap
    temp. Pinned by `beqStmt` in the emitter matcher twin. -/
def dijkstraBodyGen : CStmt :=
  .seq
  (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.seq
    (.while_
      (.ult (.var "i") (.var "n"))
      (.if_
        (.ult (.var "i") (.stdVecLen "dist"))
        (.seq
          (.vecSet "dist" (.var "i") (.lit (.i32 (BitVec.ofNat 32 1000000000))))
          (.seq
            (.if_ (.ult (.var "i") (.stdVecLen "prev")) .skip .fail)
            (.seq
              (.vecSet "prev" (.var "i") (.lit (.i32 (BitVec.ofNat 32 4294967295))))
              (.seq
                (.if_ (.ult (.var "i") (.stdVecLen "done")) .skip .fail)
                (.seq
                  (.vecSet "done" (.var "i") (.lit (.i32 (BitVec.ofNat 32 0))))
                  (.assign "i" (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))))
        .fail))
    (.seq
      (.if_ (.ult (.var "src") (.stdVecLen "dist")) .skip .fail)
      (.seq
        (.vecSet "dist" (.var "src") (.lit (.i32 (BitVec.ofNat 32 0))))
        (.seq
          (.if_ (.ult (.var "src") (.stdVecLen "prev")) .skip .fail)
          (.seq
            (.vecSet "prev" (.var "src") (.lit (.i32 (BitVec.ofNat 32 4294967295))))
            (.seq
              (.let_ "settled" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
              (.seq
                (.let_ "best" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                (.seq
                  (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                  (.seq
                    (.while_
                      (.ult (.var "settled") (.var "n"))
                      (.seq
                        (.let_ "u" (.u 64) (.var "n"))
                        (.seq
                          (.assign "best" (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                          (.seq
                            (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
                            (.seq
                              (.while_
                                (.ult (.var "i") (.var "n"))
                                (.if_
                                  (.ult (.var "i") (.stdVecLen "done"))
                                  (.seq
                                    (.if_
                                      (.ueq
                                        (.stdVecAt "done" (.var "i"))
                                        (.lit (.i32 (BitVec.ofNat 32 0))))
                                      (.if_
                                        (.ult (.var "i") (.stdVecLen "dist"))
                                        .skip
                                        .fail)
                                      .skip)
                                    (.seq
                                      (.if_
                                        (.tif
                                          (.ueq
                                            (.stdVecAt "done" (.var "i"))
                                            (.lit (.i32 (BitVec.ofNat 32 0))))
                                          (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
                                          (.lit (.b false)))
                                        (.if_
                                          (.ult (.var "i") (.stdVecLen "dist"))
                                          .skip
                                          .fail)
                                        .skip)
                                      (.seq
                                        (.assign
                                          "u"
                                          (.tif
                                            (.tif
                                              (.ueq
                                                (.stdVecAt "done" (.var "i"))
                                                (.lit (.i32 (BitVec.ofNat 32 0))))
                                              (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
                                              (.lit (.b false)))
                                            (.var "i")
                                            (.var "u")))
                                        (.seq
                                          (.assign
                                            "best"
                                            (.tif
                                              (.tif
                                                (.ueq
                                                  (.stdVecAt "done" (.var "i"))
                                                  (.lit (.i32 (BitVec.ofNat 32 0))))
                                                (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
                                                (.lit (.b false)))
                                              (.stdVecAt "dist" (.var "i"))
                                              (.var "best")))
                                          (.assign
                                            "i"
                                            (.uadd
                                              (.var "i")
                                              (.lit (.u64 (BitVec.ofNat 64 1)))))))))
                                  .fail))
                              (.seq
                                (.if_
                                  (.tif
                                    (.ueq (.var "u") (.var "n"))
                                    (.lit (.b true))
                                    (.ueq (.var "best") (.lit (.i32 (BitVec.ofNat 32 1000000000)))))
                                  .break_
                                  .skip)
                                (.seq
                                  (.if_
                                    (.ult (.var "u") (.stdVecLen "done"))
                                    .skip
                                    .fail)
                                  (.seq
                                    (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
                                    (.seq
                                      (.while_
                                        (.ult (.var "v") (.var "n"))
                                        (.if_
                                          (.ult
                                            (.uadd (.umul (.var "u") (.var "n")) (.var "v"))
                                            (.stdVecLen "m"))
                                          (.seq
                                            (.if_
                                              (.une
                                                (.stdVecAt
                                                  "m"
                                                  (.uadd
                                                    (.umul (.var "u") (.var "n"))
                                                    (.var "v")))
                                                (.lit (.i32 (BitVec.ofNat 32 0))))
                                              (.if_
                                                (.ult (.var "v") (.stdVecLen "done"))
                                                .skip
                                                .fail)
                                              .skip)
                                            (.seq
                                              (.if_
                                                (.tif
                                                  (.une
                                                    (.stdVecAt
                                                      "m"
                                                      (.uadd
                                                        (.umul (.var "u") (.var "n"))
                                                        (.var "v")))
                                                    (.lit (.i32 (BitVec.ofNat 32 0))))
                                                  (.ueq
                                                    (.stdVecAt "done" (.var "v"))
                                                    (.lit (.i32 (BitVec.ofNat 32 0))))
                                                  (.lit (.b false)))
                                                (.if_
                                                  (.ult (.var "u") (.stdVecLen "dist"))
                                                  .skip
                                                  .fail)
                                                .skip)
                                              (.seq
                                                (.if_
                                                  (.tif
                                                    (.tif
                                                      (.une
                                                        (.stdVecAt
                                                          "m"
                                                          (.uadd
                                                            (.umul (.var "u") (.var "n"))
                                                            (.var "v")))
                                                        (.lit (.i32 (BitVec.ofNat 32 0))))
                                                      (.ueq
                                                        (.stdVecAt "done" (.var "v"))
                                                        (.lit (.i32 (BitVec.ofNat 32 0))))
                                                      (.lit (.b false)))
                                                    (.une
                                                      (.stdVecAt "dist" (.var "u"))
                                                      (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                                    (.lit (.b false)))
                                                  (.seq
                                                    (.if_
                                                      (.ult (.var "u") (.stdVecLen "dist"))
                                                      .skip
                                                      .fail)
                                                    (.seq
                                                      (.if_
                                                        (.ult (.var "v") (.stdVecLen "dist"))
                                                        .skip
                                                        .fail)
                                                      (.seq
                                                        (.let_
                                                          "t"
                                                          (.i 32)
                                                          (.stdVecAt "dist" (.var "v")))
                                                        (.if_
                                                          (.slt
                                                            (.add
                                                              (.stdVecAt "dist" (.var "u"))
                                                              (.stdVecAt
                                                                "m"
                                                                (.uadd
                                                                  (.umul (.var "u") (.var "n"))
                                                                  (.var "v"))))
                                                            (.var "t"))
                                                          (.seq
                                                            (.if_
                                                              (.ult (.var "v") (.stdVecLen "dist"))
                                                              .skip
                                                              .fail)
                                                            (.seq
                                                              (.vecSet
                                                                "dist"
                                                                (.var "v")
                                                                (.add
                                                                  (.stdVecAt "dist" (.var "u"))
                                                                  (.stdVecAt
                                                                    "m"
                                                                    (.uadd
                                                                      (.umul (.var "u") (.var "n"))
                                                                      (.var "v")))))
                                                              (.seq
                                                                (.if_
                                                                  (.ult (.var "v") (.stdVecLen "prev"))
                                                                  .skip
                                                                  .fail)
                                                                (.vecSet
                                                                  "prev"
                                                                  (.var "v")
                                                                  (.i32ofU64 (.var "u"))))))
                                                          .skip))))
                                                  .skip)
                                                (.assign
                                                  "v"
                                                  (.uadd
                                                    (.var "v")
                                                    (.lit (.u64 (BitVec.ofNat 64 1))))))))
                                          .fail))
                                      (.seq
                                        (.assign
                                          "settled"
                                          (.uadd
                                            (.var "settled")
                                            (.lit (.u64 (BitVec.ofNat 64 1)))))
                                        (.seq
                                          (.assign "best" (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                          (.assign "v" (.lit (.u64 (BitVec.ofNat 64 0)))))))))))))))
                    (.seq
                      (.if_ (.ult (.var "dst") (.stdVecLen "dist")) .skip .fail)
                      (.seq
                        (.if_
                          (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                          (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
                          .skip)
                        (.seq
                          (.let_ "len" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                          (.seq
                            (.let_ "cur" (.u 64) (.var "dst"))
                            (.seq
                              (.while_
                                (.une (.var "cur") (.var "src"))
                                (.if_
                                  (.ult (.var "len") (.stdVecLen "path"))
                                  (.seq
                                    (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
                                    (.seq
                                      (.if_
                                        (.ult (.var "cur") (.stdVecLen "prev"))
                                        .skip
                                        .fail)
                                      (.seq
                                        (.assign
                                          "len"
                                          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
                                        (.assign
                                          "cur"
                                          (.u64ofI32 (.stdVecAt "prev" (.var "cur")))))))
                                  .fail))
                              (.seq
                                (.if_
                                  (.ult (.var "len") (.stdVecLen "path"))
                                  .skip
                                  .fail)
                                (.seq
                                  (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
                                  (.seq
                                    (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                                    (.seq
                                      (.while_
                                        (.ult
                                          (.uadd
                                            (.umul (.lit (.u64 (BitVec.ofNat 64 2))) (.var "i"))
                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                          (.uadd (.var "len") (.lit (.u64 (BitVec.ofNat 64 1)))))
                                        (.seq
                                          (.let_ "t" (.i 32) (.stdVecAt "path" (.var "i")))
                                          (.seq
                                            (.if_
                                              (.ult (.var "i") (.stdVecLen "path"))
                                              .skip
                                              .fail)
                                            (.seq
                                              (.if_
                                                (.ult
                                                  (.usub
                                                    (.usub
                                                      (.uadd
                                                        (.var "len")
                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.var "i"))
                                                  (.stdVecLen "path"))
                                                .skip
                                                .fail)
                                              (.seq
                                                (.if_
                                                  (.ult (.var "i") (.stdVecLen "path"))
                                                  .skip
                                                  .fail)
                                                (.seq
                                                  (.vecSet
                                                    "path"
                                                    (.var "i")
                                                    (.stdVecAt
                                                      "path"
                                                      (.usub
                                                        (.usub
                                                          (.uadd
                                                            (.var "len")
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.lit (.u64 (BitVec.ofNat 64 1))))
                                                        (.var "i"))))
                                                  (.seq
                                                    (.if_
                                                      (.ult
                                                        (.usub
                                                          (.usub
                                                            (.uadd
                                                              (.var "len")
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.var "i"))
                                                        (.stdVecLen "path"))
                                                      .skip
                                                      .fail)
                                                    (.seq
                                                      (.vecSet
                                                        "path"
                                                        (.usub
                                                          (.usub
                                                            (.uadd
                                                              (.var "len")
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))
                                                            (.lit (.u64 (BitVec.ofNat 64 1))))
                                                          (.var "i"))
                                                        (.var "t"))
                                                      (.assign
                                                        "i"
                                                        (.uadd
                                                          (.var "i")
                                                          (.lit (.u64 (BitVec.ofNat 64 1)))))))))))))
                                      (.return_
                                        (.uadd
                                          (.var "len")
                                          (.lit (.u64 (BitVec.ofNat 64 1)))))))))))))))))))))))


/-- Step 1.7 generic twin for the nested-`cir.if` spelling
    (`dijkstra` m7): guards hoisted from the peeled prefix. -/
def dijkstraBodyGenM7 : CStmt :=
  .seq
            (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
            (.seq
              (.while_
                (.ult (.var "i") (.var "n"))
                (.if_
                  (.ult (.var "i") (.stdVecLen "dist"))
                  (.seq
                    (.vecSet "dist" (.var "i") (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                    (.seq
                      (.if_ (.ult (.var "i") (.stdVecLen "prev")) .skip .fail)
                      (.seq
                        (.vecSet "prev" (.var "i") (.lit (.i32 (BitVec.ofNat 32 4294967295))))
                        (.seq
                          (.if_ (.ult (.var "i") (.stdVecLen "done")) .skip .fail)
                          (.seq
                            (.vecSet "done" (.var "i") (.lit (.i32 (BitVec.ofNat 32 0))))
                            (.assign
                              "i"
                              (.uadd (.var "i") (.lit (.u64 (BitVec.ofNat 64 1))))))))))
                  .fail))
              (.seq
                (.if_ (.ult (.var "src") (.stdVecLen "dist")) .skip .fail)
                (.seq
                  (.vecSet "dist" (.var "src") (.lit (.i32 (BitVec.ofNat 32 0))))
                  (.seq
                    (.if_ (.ult (.var "src") (.stdVecLen "prev")) .skip .fail)
                    (.seq
                      (.vecSet "prev" (.var "src") (.lit (.i32 (BitVec.ofNat 32 4294967295))))
                      (.seq
                        (.let_ "settled" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                        (.seq
                          (.let_ "best" (.i 32) (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                          (.seq
                            (.let_ "v" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                            (.seq
                              (.while_
                                (.ult (.var "settled") (.var "n"))
                                (.seq
                                  (.let_ "u" (.u 64) (.var "n"))
                                  (.seq
                                    (.assign "best" (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                    (.seq
                                      (.assign "i" (.lit (.u64 (BitVec.ofNat 64 0))))
                                      (.seq
                                        (.while_
                                          (.ult (.var "i") (.var "n"))
                                          (.if_
                                            (.ult (.var "i") (.stdVecLen "done"))
                                            (.seq
                                              (.if_
                                                (.ueq
                                                  (.stdVecAt "done" (.var "i"))
                                                  (.lit (.i32 (BitVec.ofNat 32 0))))
                                                (.if_
                                                  (.ult (.var "i") (.stdVecLen "dist"))
                                                  .skip
                                                  .fail)
                                                .skip)
                                              (.seq
                                                (.if_
                                                  (.tif
                                                    (.ueq
                                                      (.stdVecAt "done" (.var "i"))
                                                      (.lit (.i32 (BitVec.ofNat 32 0))))
                                                    (.slt
                                                      (.stdVecAt "dist" (.var "i"))
                                                      (.var "best"))
                                                    (.lit (.b false)))
                                                  (.if_
                                                    (.ult (.var "i") (.stdVecLen "dist"))
                                                    .skip
                                                    .fail)
                                                  .skip)
                                                (.seq
                                                  (.assign
                                                    "u"
                                                    (.tif
                                                      (.tif
                                                        (.ueq
                                                          (.stdVecAt "done" (.var "i"))
                                                          (.lit (.i32 (BitVec.ofNat 32 0))))
                                                        (.slt
                                                          (.stdVecAt "dist" (.var "i"))
                                                          (.var "best"))
                                                        (.lit (.b false)))
                                                      (.var "i")
                                                      (.var "u")))
                                                  (.seq
                                                    (.assign
                                                      "best"
                                                      (.tif
                                                        (.tif
                                                          (.ueq
                                                            (.stdVecAt "done" (.var "i"))
                                                            (.lit (.i32 (BitVec.ofNat 32 0))))
                                                          (.slt
                                                            (.stdVecAt "dist" (.var "i"))
                                                            (.var "best"))
                                                          (.lit (.b false)))
                                                        (.stdVecAt "dist" (.var "i"))
                                                        (.var "best")))
                                                    (.assign
                                                      "i"
                                                      (.uadd
                                                        (.var "i")
                                                        (.lit (.u64 (BitVec.ofNat 64 1)))))))))
                                            .fail))
                                        (.seq
                                          (.if_
                                            (.tif
                                              (.ueq (.var "u") (.var "n"))
                                              (.lit (.b true))
                                              (.ueq (.var "best") (.lit (.i32 (BitVec.ofNat 32 1000000000)))))
                                            .break_
                                            .skip)
                                          (.seq
                                            (.if_
                                              (.ult (.var "u") (.stdVecLen "done"))
                                              .skip
                                              .fail)
                                            (.seq
                                              (.vecSet "done" (.var "u") (.lit (.i32 (BitVec.ofNat 32 1))))
                                              (.seq
                                                (.while_
                                                  (.ult (.var "v") (.var "n"))
                                                  (.if_
                                                    (.ult
                                                      (.uadd
                                                        (.umul (.var "u") (.var "n"))
                                                        (.var "v"))
                                                      (.stdVecLen "m"))
                                                    (.seq
                                                      (.if_
                                                        (.ult (.var "v") (.stdVecLen "done"))
                                                        .skip
                                                        .fail)
                                                      (.seq
                                                        (.if_
                                                          (.ult (.var "u") (.stdVecLen "dist"))
                                                          .skip
                                                          .fail)
                                                        (.seq
                                                          (.if_
                                                            (.tif
                                                              (.une
                                                                (.stdVecAt
                                                                  "m"
                                                                  (.uadd
                                                                    (.umul (.var "u") (.var "n"))
                                                                    (.var "v")))
                                                                (.lit (.i32 (BitVec.ofNat 32 0))))
                                                              (.tif
                                                                (.ueq
                                                                  (.stdVecAt "done" (.var "v"))
                                                                  (.lit (.i32 (BitVec.ofNat 32 0))))
                                                                (.une
                                                                  (.stdVecAt "dist" (.var "u"))
                                                                  (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                                                (.lit (.b false)))
                                                              (.lit (.b false)))
                                                            (.seq
                                                              (.if_
                                                                (.ult (.var "v") (.stdVecLen "done"))
                                                                .skip
                                                                .fail)
                                                              (.seq
                                                                (.if_
                                                                  (.ult (.var "u") (.stdVecLen "dist"))
                                                                  .skip
                                                                  .fail)
                                                                (.if_
                                                                  (.tif
                                                                    (.ueq
                                                                      (.stdVecAt "done" (.var "v"))
                                                                      (.lit (.i32 (BitVec.ofNat 32 0))))
                                                                    (.une
                                                                      (.stdVecAt "dist" (.var "u"))
                                                                      (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                                                    (.lit (.b false)))
                                                                  (.seq
                                                                    (.if_
                                                                      (.ult
                                                                        (.var "u")
                                                                        (.stdVecLen "dist"))
                                                                      .skip
                                                                      .fail)
                                                                    (.if_
                                                                      (.une
                                                                        (.stdVecAt "dist" (.var "u"))
                                                                        (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                                                      (.seq
                                                                        (.if_
                                                                          (.ult
                                                                            (.var "u")
                                                                            (.stdVecLen "dist"))
                                                                          .skip
                                                                          .fail)
                                                                        (.seq
                                                                          (.if_
                                                                            (.ult
                                                                              (.var "v")
                                                                              (.stdVecLen "dist"))
                                                                            .skip
                                                                            .fail)
                                                                          (.seq
                                                                            (.let_
                                                                              "t"
                                                                              (.i 32)
                                                                              (.stdVecAt "dist" (.var "v")))
                                                                            (.if_
                                                                              (.slt
                                                                                (.add
                                                                                  (.stdVecAt
                                                                                    "dist"
                                                                                    (.var "u"))
                                                                                  (.stdVecAt
                                                                                    "m"
                                                                                    (.uadd
                                                                                      (.umul
                                                                                        (.var "u")
                                                                                        (.var "n"))
                                                                                      (.var "v"))))
                                                                                (.var "t"))
                                                                              (.seq
                                                                                (.if_
                                                                                  (.ult
                                                                                    (.var "v")
                                                                                    (.stdVecLen "dist"))
                                                                                  .skip
                                                                                  .fail)
                                                                                (.seq
                                                                                  (.vecSet
                                                                                    "dist"
                                                                                    (.var "v")
                                                                                    (.add
                                                                                      (.stdVecAt
                                                                                        "dist"
                                                                                        (.var "u"))
                                                                                      (.stdVecAt
                                                                                        "m"
                                                                                        (.uadd
                                                                                          (.umul
                                                                                            (.var "u")
                                                                                            (.var "n"))
                                                                                          (.var "v")))))
                                                                                  (.seq
                                                                                    (.if_
                                                                                      (.ult
                                                                                        (.var "v")
                                                                                        (.stdVecLen "prev"))
                                                                                      .skip
                                                                                      .fail)
                                                                                    (.vecSet
                                                                                      "prev"
                                                                                      (.var "v")
                                                                                      (.i32ofU64
                                                                                        (.var "u"))))))
                                                                              .skip))))
                                                                      .skip))
                                                                  .skip)))
                                                            .skip)
                                                          (.assign
                                                            "v"
                                                            (.uadd
                                                              (.var "v")
                                                              (.lit (.u64 (BitVec.ofNat 64 1))))))))
                                                    .fail))
                                                (.seq
                                                  (.assign
                                                    "settled"
                                                    (.uadd
                                                      (.var "settled")
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.seq
                                                    (.assign "best" (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                                    (.assign
                                                      "v"
                                                      (.lit (.u64 (BitVec.ofNat 64 0)))))))))))))))
                              (.seq
                                (.if_
                                  (.ult (.var "dst") (.stdVecLen "dist"))
                                  .skip
                                  .fail)
                                (.seq
                                  (.if_
                                    (.ueq
                                      (.stdVecAt "dist" (.var "dst"))
                                      (.lit (.i32 (BitVec.ofNat 32 1000000000))))
                                    (.return_ (.lit (.u64 (BitVec.ofNat 64 0))))
                                    .skip)
                                  (.seq
                                    (.let_ "len" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                                    (.seq
                                      (.let_ "cur" (.u 64) (.var "dst"))
                                      (.seq
                                        (.while_
                                          (.une (.var "cur") (.var "src"))
                                          (.if_
                                            (.ult (.var "len") (.stdVecLen "path"))
                                            (.seq
                                              (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
                                              (.seq
                                                (.if_
                                                  (.ult (.var "cur") (.stdVecLen "prev"))
                                                  .skip
                                                  .fail)
                                                (.seq
                                                  (.assign
                                                    "len"
                                                    (.uadd
                                                      (.var "len")
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.assign
                                                    "cur"
                                                    (.u64ofI32 (.stdVecAt "prev" (.var "cur")))))))
                                            .fail))
                                        (.seq
                                          (.if_
                                            (.ult (.var "len") (.stdVecLen "path"))
                                            .skip
                                            .fail)
                                          (.seq
                                            (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
                                            (.seq
                                              (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
                                              (.seq
                                                (.while_
                                                  (.ult
                                                    (.uadd
                                                      (.umul
                                                        (.lit (.u64 (BitVec.ofNat 64 2)))
                                                        (.var "i"))
                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                    (.uadd
                                                      (.var "len")
                                                      (.lit (.u64 (BitVec.ofNat 64 1)))))
                                                  (.seq
                                                    (.let_
                                                      "t"
                                                      (.i 32)
                                                      (.stdVecAt "path" (.var "i")))
                                                    (.seq
                                                      (.if_
                                                        (.ult (.var "i") (.stdVecLen "path"))
                                                        .skip
                                                        .fail)
                                                      (.seq
                                                        (.if_
                                                          (.ult
                                                            (.usub
                                                              (.usub
                                                                (.uadd
                                                                  (.var "len")
                                                                  (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                (.lit (.u64 (BitVec.ofNat 64 1))))
                                                              (.var "i"))
                                                            (.stdVecLen "path"))
                                                          .skip
                                                          .fail)
                                                        (.seq
                                                          (.if_
                                                            (.ult (.var "i") (.stdVecLen "path"))
                                                            .skip
                                                            .fail)
                                                          (.seq
                                                            (.vecSet
                                                              "path"
                                                              (.var "i")
                                                              (.stdVecAt
                                                                "path"
                                                                (.usub
                                                                  (.usub
                                                                    (.uadd
                                                                      (.var "len")
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                  (.var "i"))))
                                                            (.seq
                                                              (.if_
                                                                (.ult
                                                                  (.usub
                                                                    (.usub
                                                                      (.uadd
                                                                        (.var "len")
                                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.var "i"))
                                                                  (.stdVecLen "path"))
                                                                .skip
                                                                .fail)
                                                              (.seq
                                                                (.vecSet
                                                                  "path"
                                                                  (.usub
                                                                    (.usub
                                                                      (.uadd
                                                                        (.var "len")
                                                                        (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                      (.lit (.u64 (BitVec.ofNat 64 1))))
                                                                    (.var "i"))
                                                                  (.var "t"))
                                                                (.assign
                                                                  "i"
                                                                  (.uadd
                                                                    (.var "i")
                                                                    (.lit
                                                                      (.u64 (BitVec.ofNat 64 1)))))))))))))
                                                (.return_
                                                  (.uadd
                                                    (.var "len")
                                                    (.lit (.u64 (BitVec.ofNat 64 1)))))))))))))))))))))))


theorem dijkstraEntry_ok (F : Nat)
    (mL distL prevL doneL pathL : List (BitVec 32))
    (n src dst i u settled v len cur j : BitVec 64)
    (best w nd t : BitVec 32)
    (hmen : mL.length < 2 ^ 64) (hdistlen : distL.length < 2 ^ 64)
    (hprevlen : prevL.length < 2 ^ 64) (hdonelen : doneL.length < 2 ^ 64)
    (hpathlen : pathL.length < 2 ^ 64)
    (retval : BitVec 64)
    (distF prevF doneF pathF : List (BitVec 32))
    (hfwd : dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
      .ok (retval, distF, prevF, doneF, pathF)) :
    ∃ i' u' settled' v' len' cur' best' w' nd' t' j',
      evalStmtFuel F dijkstraEntry
        (mkDijkstraEnv mL distL prevL doneL pathL n src dst
          i u settled v len cur j best w nd t) =
        .ok (mkDijkstraEnv mL distF prevF doneF pathF n src dst
          i' u' settled' v' len' cur' j' best' w' nd' t', .returned (.u64 retval)) := by
  have hentry : dijkstraEntry =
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
      (.return_ (.var "len")))))))))))))) := rfl
  rw [hentry]
  have hzero : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) =
      .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp [evalExpr, litVal]
  have huI0 : envUpdate
      (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        i u settled v len cur j best w nd t) "i" (.u64 (BitVec.ofNat 64 0)) =
      some (mkDijkstraEnv mL distL prevL doneL pathL n src dst
        (BitVec.ofNat 64 0) u settled v len cur j best w nd t) := by
    simp [mkDijkstraEnv, envUpdate]
  have hI0a := evalStmtFuel_assign F "i" (.lit (.u64 (BitVec.ofNat 64 0)))
    (mkDijkstraEnv mL distL prevL doneL pathL n src dst
      i u settled v len cur j best w nd t) _ _ hzero huI0
  match hinit : dijkstraInitFwd F distL prevL doneL n 0 with
  | .error e =>
    have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
        .error e := by
      simp only [dijkstraEntryFwd, hinit]
    rw [hcon] at hfwd
    cases hfwd
  | .ok (dist1, prev1, done1, i1) =>
    have hINIT := dijkstraInit_ok F distL prevL doneL mL pathL
      n src dst 0 u settled v len cur j best w nd t
      hdistlen hprevlen hdonelen dist1 prev1 done1 i1 hinit
    have hLensI := dijkstraInitFwd_lengths F distL prevL doneL n 0
      dist1 prev1 done1 i1 hinit
    have hdistlen1 : dist1.length < 2 ^ 64 := by
      rw [hLensI.1]; exact hdistlen
    have hprevlen1 : prev1.length < 2 ^ 64 := by
      rw [hLensI.2.1]; exact hprevlen
    have hdonelen1 : done1.length < 2 ^ 64 := by
      rw [hLensI.2.2]; exact hdonelen
    match hgetD : dist1[src.toNat]? with
    | none =>
      have hSD := dijkstraSeed_miss_dist F mL dist1 prev1 done1 pathL
        n src dst i1 u settled v len cur j best w nd t hdistlen1 hgetD
      have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
          .error .AssertFail := by
        simp only [dijkstraEntryFwd, hinit, hgetD, ite_true, ite_false]
      rw [hcon] at hfwd
      cases hfwd
    | some dw =>
      match hgetP : prev1[src.toNat]? with
      | none =>
        have hSP := dijkstraSeed_miss_prev F mL dist1 prev1 done1 pathL
          n src dst i1 u settled v len cur j best w nd t
          hdistlen1 hprevlen1 dw hgetD hgetP
        have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
            .error .AssertFail := by
          simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, ite_true,
            ite_false]
        rw [hcon] at hfwd
        cases hfwd
      | some pw =>
        have hSEED := dijkstraSeed_ok F mL dist1 prev1 done1 pathL
          n src dst i1 u settled v len cur j best w nd t
          hdistlen1 hprevlen1 dw pw hgetD hgetP
        have hdistlen2 : ((dist1.set src.toNat (BitVec.ofNat 32 0))).length <
            2 ^ 64 := by
          rw [List.length_set]; exact hdistlen1
        have hprevlen2 : ((prev1.set src.toNat dijkstraNegOne)).length <
            2 ^ 64 := by
          rw [List.length_set]; exact hprevlen1
        have hzeroS : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
            (mkDijkstraEnv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
              (prev1.set src.toNat dijkstraNegOne) done1 pathL n src dst
              i1 u settled v len cur j best w nd t) =
            .ok (.u64 (BitVec.ofNat 64 0)) := by
          simp [evalExpr, litVal]
        have huS : envUpdate
            (mkDijkstraEnv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
              (prev1.set src.toNat dijkstraNegOne) done1 pathL n src dst
              i1 u settled v len cur j best w nd t) "settled"
            (.u64 (BitVec.ofNat 64 0)) =
            some (mkDijkstraEnv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
              (prev1.set src.toNat dijkstraNegOne) done1 pathL n src dst
              i1 u (BitVec.ofNat 64 0) v len cur j best w nd t) := by
          simp [mkDijkstraEnv, envUpdate]
        have hS0 := evalStmtFuel_assign F "settled"
          (.lit (.u64 (BitVec.ofNat 64 0)))
          (mkDijkstraEnv mL (dist1.set src.toNat (BitVec.ofNat 32 0))
            (prev1.set src.toNat dijkstraNegOne) done1 pathL n src dst
            i1 u settled v len cur j best w nd t) _ _ hzeroS huS
        match houter : dijkstraOuterFwd F mL
            (dist1.set src.toNat (BitVec.ofNat 32 0))
            (prev1.set src.toNat dijkstraNegOne) done1 n 0 with
        | .error e =>
          have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL n src dst =
              .error e := by
            simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter, ite_true,
              ite_false]
          rw [hcon] at hfwd
          cases hfwd
        | .ok (dist3, prev3, done3, settled3) =>
          obtain ⟨oi1, ou1, ob1, ov1, ow1, ond1, hOUTER⟩ :=
            dijkstraOuter_ok F mL
              (dist1.set src.toNat (BitVec.ofNat 32 0))
              (prev1.set src.toNat dijkstraNegOne) done1 pathL
              n src dst i1 u (BitVec.ofNat 64 0) v len cur j best w nd t
              hmen hdonelen1 hdistlen2 hprevlen2
              dist3 prev3 done3 settled3 houter
          have hLensO := dijkstraOuterFwd_lengths F mL
            (dist1.set src.toNat (BitVec.ofNat 32 0))
            (prev1.set src.toNat dijkstraNegOne) done1 n 0
            dist3 prev3 done3 settled3 houter
          have hdistlen3 : dist3.length < 2 ^ 64 := by
            rw [hLensO.1, List.length_set]; exact hdistlen1
          have hprevlen3 : prev3.length < 2 ^ 64 := by
            rw [hLensO.2.1, List.length_set]; exact hprevlen1
          have hdonelen3 : done3.length < 2 ^ 64 := by
            rw [hLensO.2.2]; exact hdonelen1
          match hchk : dist3[dst.toNat]? with
          | none =>
            have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL
                n src dst = .error .AssertFail := by
              simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                hchk, ite_true, ite_false]
            rw [hcon] at hfwd
            cases hfwd
          | some d =>
            by_cases hdeqT : (d == dijkstraInf) = true
            · have hCHK := dijkstraCheckDst_eval F mL dist3 prev3 done3
                pathL n src dst oi1 ou1 settled3 ov1 len cur j ob1 ow1 ond1 t
                hdistlen3
              simp only [hchk, hdeqT, ite_true, ite_false] at hCHK
              have hfw : dijkstraEntryFwd F mL distL prevL doneL pathL
                  n src dst = .ok (0, dist3, prev3, done3, pathL) := by
                simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                  hchk, hdeqT, ite_true, ite_false]
              rw [hfw] at hfwd
              have h3 : (0, dist3, prev3, done3, pathL) =
                  (retval, distF, prevF, doneF, pathF) := by
                injection hfwd
              simp only [Prod.mk.injEq] at h3
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
              exact ⟨oi1, ou1, settled3, ov1, len, cur, ob1, ow1, ond1, t, j,
                evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hI0a
                  (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hINIT
                    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hSEED
                      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hS0
                        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hOUTER
                          (evalStmtFuel_seq_return F _ _ _ _ _ hCHK)))))⟩
            · have hdeqF : (d == dijkstraInf) = false :=
                Bool.eq_false_of_ne_true hdeqT
              have hCHK := dijkstraCheckDst_eval F mL dist3 prev3 done3
                pathL n src dst oi1 ou1 settled3 ov1 len cur j ob1 ow1 ond1 t
                hdistlen3
              simp only [hchk, hdeqF, Bool.false_eq_true, ite_true,
                ite_false] at hCHK
              have hzeroL : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
                  (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 len cur j ob1 ow1 ond1 t) =
                  .ok (.u64 (BitVec.ofNat 64 0)) := by
                simp [evalExpr, litVal]
              have huL : envUpdate
                  (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 len cur j ob1 ow1 ond1 t) "len"
                  (.u64 (BitVec.ofNat 64 0)) =
                  some (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) cur j ob1 ow1 ond1
                    t) := by
                simp [mkDijkstraEnv, envUpdate]
              have hL0 := evalStmtFuel_assign F "len"
                (.lit (.u64 (BitVec.ofNat 64 0)))
                (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                  oi1 ou1 settled3 ov1 len cur j ob1 ow1 ond1 t) _ _ hzeroL huL
              have hdstvar : evalExpr (.var "dst")
                  (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) cur j ob1 ow1 ond1
                    t) = .ok (.u64 dst) :=
                evalExpr_var_hit _ _ _
                  (mkDijkstraEnv_dst mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) cur j ob1 ow1 ond1
                    t)
              have huC : envUpdate
                  (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) cur j ob1 ow1 ond1
                    t) "cur" (.u64 dst) =
                  some (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                    oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) dst j ob1 ow1 ond1
                    t) := by
                simp [mkDijkstraEnv, envUpdate]
              have hCUR := evalStmtFuel_assign F "cur" (.var "dst")
                (mkDijkstraEnv mL dist3 prev3 done3 pathL n src dst
                  oi1 ou1 settled3 ov1 (BitVec.ofNat 64 0) cur j ob1 ow1 ond1
                  t) _ _ hdstvar huC
              match hwalk : dijkstraWalkFwd F pathL prev3 0 dst src with
              | .error e =>
                have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL
                    n src dst = .error e := by
                  simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                    hchk, hdeqF, Bool.false_eq_true, hwalk, ite_true,
                    ite_false]
                rw [hcon] at hfwd
                cases hfwd
              | .ok (path1, len1, cur1) =>
                have hWALK := dijkstraWalk_ok F mL dist3 prev3 done3 pathL
                  n src dst oi1 ou1 settled3 ov1 0 dst j ob1 ow1 ond1 t
                  hpathlen hprevlen3 path1 len1 cur1 hwalk
                have hLensW := dijkstraWalkFwd_length F pathL prev3 0 dst src
                  path1 len1 cur1 hwalk
                have hpathlen1 : path1.length < 2 ^ 64 := by
                  rw [hLensW]; exact hpathlen
                match hgetS : path1[len1.toNat]? with
                | none =>
                  have hsrcE : dijkstraSrcAppendFwd path1 len1 src =
                      .error .AssertFail := by
                    simp only [dijkstraSrcAppendFwd, hgetS]
                  have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL
                      n src dst = .error .AssertFail := by
                    simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                      hchk, hdeqF, Bool.false_eq_true, hwalk, hsrcE, ite_true,
                      ite_false]
                  rw [hcon] at hfwd
                  cases hfwd
                | some _ =>
                  have hSRC := dijkstraSrcAppend_eval F mL dist3 prev3 done3
                    path1 n src dst oi1 ou1 settled3 ov1 len1 cur1 j ob1 ow1
                    ond1 t hpathlen1
                  simp only [hgetS, ite_true, ite_false] at hSRC
                  have hsrcF : dijkstraSrcAppendFwd path1 len1 src =
                      .ok ((path1.set len1.toNat (BitVec.ofNat 32 src.toNat)),
                        len1 + 1) := by
                    simp only [dijkstraSrcAppendFwd, hgetS]
                  have hzeroI : evalExpr (.lit (.u64 (BitVec.ofNat 64 0)))
                      (mkDijkstraEnv mL dist3 prev3 done3
                        (path1.set len1.toNat (BitVec.ofNat 32 src.toNat))
                        n src dst oi1 ou1 settled3 ov1 (len1 + 1) cur1 j ob1
                        ow1 ond1 t) =
                      .ok (.u64 (BitVec.ofNat 64 0)) := by
                    simp [evalExpr, litVal]
                  have huI : envUpdate
                      (mkDijkstraEnv mL dist3 prev3 done3
                        (path1.set len1.toNat (BitVec.ofNat 32 src.toNat))
                        n src dst oi1 ou1 settled3 ov1 (len1 + 1) cur1 j ob1
                        ow1 ond1 t) "i" (.u64 (BitVec.ofNat 64 0)) =
                      some (mkDijkstraEnv mL dist3 prev3 done3
                        (path1.set len1.toNat (BitVec.ofNat 32 src.toNat))
                        n src dst (BitVec.ofNat 64 0) ou1 settled3 ov1
                        (len1 + 1) cur1 j ob1 ow1 ond1 t) := by
                    simp [mkDijkstraEnv, envUpdate]
                  have hI0b := evalStmtFuel_assign F "i"
                    (.lit (.u64 (BitVec.ofNat 64 0)))
                    (mkDijkstraEnv mL dist3 prev3 done3
                      (path1.set len1.toNat (BitVec.ofNat 32 src.toNat)) n src
                      dst oi1 ou1 settled3 ov1 (len1 + 1) cur1 j ob1 ow1 ond1
                      t) _ _ hzeroI huI
                  have hpathlen2 :
                      (((path1.set len1.toNat (BitVec.ofNat 32 src.toNat)))).length <
                      2 ^ 64 := by
                    rw [List.length_set]; exact hpathlen1
                  match hrev : dijkstraReverseFwd F
                      (path1.set len1.toNat (BitVec.ofNat 32 src.toNat))
                      (len1 + 1) 0 with
                  | .error e =>
                    have hcon : dijkstraEntryFwd F mL distL prevL doneL pathL
                        n src dst = .error e := by
                      simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                        hchk, hdeqF, Bool.false_eq_true, hwalk, hsrcF, hrev,
                        ite_true, ite_false]
                    rw [hcon] at hfwd
                    cases hfwd
                  | .ok (path3, i3) =>
                    obtain ⟨t2, j2, hREV⟩ := dijkstraReverse_ok F mL dist3
                      prev3 done3
                      (path1.set len1.toNat (BitVec.ofNat 32 src.toNat)) n src
                      dst (BitVec.ofNat 64 0) ou1 settled3 ov1 (len1 + 1) cur1
                      j ob1 ow1 ond1 t hpathlen2 path3 i3 hrev
                    have hlenvar : evalExpr (.var "len")
                        (mkDijkstraEnv mL dist3 prev3 done3 path3 n src dst
                          i3 ou1 settled3 ov1 (len1 + 1) cur1 j2 ob1 ow1 ond1
                          t2) = .ok (.u64 (len1 + 1)) :=
                      evalExpr_var_hit _ _ _
                        (mkDijkstraEnv_len mL dist3 prev3 done3 path3 n src dst
                          i3 ou1 settled3 ov1 (len1 + 1) cur1 j2 ob1 ow1 ond1
                          t2)
                    have hRET := evalStmtFuel_return F (.var "len")
                      (mkDijkstraEnv mL dist3 prev3 done3 path3 n src dst
                        i3 ou1 settled3 ov1 (len1 + 1) cur1 j2 ob1 ow1 ond1
                        t2) _ hlenvar
                    have hfwd1 : dijkstraEntryFwd F mL distL prevL doneL pathL
                        n src dst = .ok (len1 + 1, dist3, prev3, done3,
                        path3) := by
                      simp only [dijkstraEntryFwd, hinit, hgetD, hgetP, houter,
                        hchk, hdeqF, Bool.false_eq_true, hwalk, hsrcF, hrev,
                        ite_true, ite_false]
                    rw [hfwd1] at hfwd
                    have h3 : (len1 + 1, dist3, prev3, done3, path3) =
                        (retval, distF, prevF, doneF, pathF) := by
                      injection hfwd
                    simp only [Prod.mk.injEq] at h3
                    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h3
                    exact ⟨i3, ou1, settled3, ov1, len1 + 1, cur1, ob1, ow1,
                      ond1, t2, j2,
                      evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hI0a
                        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hINIT
                          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hSEED
                            (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _ hS0
                              (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                hOUTER
                                (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                  hCHK
                                  (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                    hL0
                                    (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                      hCUR
                                      (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                        hWALK
                                        (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                          hSRC
                                          (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                            hI0b
                                            (evalStmtFuel_seq_fallthrough_trans F _ _ _ _ _
                                              hREV hRET)))))))))))⟩

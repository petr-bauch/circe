/-
Circe.Emit.Match — `matchFrag`: recognition of the admitted `Func`
shapes.

Arms with 7-8 parameters (split from `matchFrag`, line budget;
dispatched by `matchFrag` in `Circe.Emit.Match`).
-/
import Circe.Emit.Fragment
import Circe.Emit.Match.Eq
import Circe.Emit.VecDijkstra.Entry

set_option maxHeartbeats 800000 in
/-- `matchFrag` arms keyed by parameter-list length (7-8).
    Disjoint by arity: an input has exactly one length, so only this
    group can match it. -/
def matchFragLen78 : Func → Option FragKind
  | ⟨_, [{ name := "m", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .sharedBorrow },
         { name := "dist", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
         { name := "prev", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
         { name := "done", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
         { name := "path", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
         { name := "n", ty := .u 64, role := .owned },
         { name := "src", ty := .u 64, role := .owned },
         { name := "dst", ty := .u 64, role := .owned }],
      .u 64,
        (.seq (.assign "i" (.lit (.u64 (l0))))
        (.seq (  .while_ (.ult (.var "i") (.var "n")) (  .seq (.if_ (.ult (.var "i") (.stdVecLen "dist"))
                (.vecSet "dist" (.var "i") (.lit (.i32 l23)))
                .fail)
        (.seq (.if_ (.ult (.var "i") (.stdVecLen "prev"))
                  (.vecSet "prev" (.var "i") (.lit (.i32 l24)))
                  .fail)
        (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
                  (.vecSet "done" (.var "i") (.lit (.i32 (l1))))
                  .fail)
          (.assign "i" (.uadd (.var "i")
            (.lit (.u64 (l2)))))))))
        (.seq (  .seq (.if_ (.ult (.var "src") (.stdVecLen "dist"))
                (.vecSet "dist" (.var "src")
                  (.lit (.i32 (l3))))
                .fail)
          (.if_ (.ult (.var "src") (.stdVecLen "prev"))
                (.vecSet "prev" (.var "src")
                  (.lit (.i32 l25)))
                .fail))
        (.seq (.assign "settled" (.lit (.u64 (l4))))
        (.seq (  .while_ (.ult (.var "settled") (.var "n")) (  (.seq (.assign "u" (.var "n"))
        (.seq (.assign "best" (.lit (.i32 l26)))
        (.seq (.assign "i" (.lit (.u64 (l5))))
        (.seq (  .while_ (.ult (.var "i") (.var "n")) (  (.seq (.if_ (.ult (.var "i") (.stdVecLen "done"))
          (.if_ (.ueq (.stdVecAt "done" (.var "i"))
              (.lit (.i32 (l6))))
            (.if_ (.ult (.var "i") (.stdVecLen "dist"))
              (.if_ (.slt (.stdVecAt "dist" (.var "i")) (.var "best"))
                (.seq (.assign "best" (.stdVecAt "dist" (.var "i")))
                  (.assign "u" (.var "i")))
                .skip)
              .fail)
            .skip)
          .fail)
        (.assign "i" (.uadd (.var "i")
          (.lit (.u64 (l7))))))))
        (.seq (.if_ (.une (.var "u") (.var "n"))
                 (.if_ (.une (.var "best") (.lit (.i32 l27)))
                   .skip .break_)
                 .break_)
        (.seq (  (.seq
          (.if_ (.ult (.var "u") (.stdVecLen "done"))
            (.vecSet "done" (.var "u") (.lit (.i32 (l8))))
            .fail)
          (.assign "settled"
            (.uadd (.var "settled") (.lit (.u64 (l9)))))))
        (.seq (.assign "v" (.lit (.u64 (l10))))
          (  .while_ (.ult (.var "v") (.var "n")) ((.seq
        (.if_
          (.ult (  .uadd (.umul (.var "u") (.var "n")) (.var "v")) (.stdVecLen "m"))
          (.seq
            (.assign "w" (.stdVecAt "m" (  .uadd (.umul (.var "u") (.var "n")) (.var "v"))))
            (.if_
              (.une (.var "w") (.lit (.i32 (l11))))
              (.if_
                (.ult (.var "v") (.stdVecLen "done"))
                (.if_
                  (.ueq (.stdVecAt "done" (.var "v")) (.lit (.i32 (l12))))
                  (.if_
                    (.ult (.var "u") (.stdVecLen "dist"))
                    (.if_
                      (.une (.stdVecAt "dist" (.var "u")) (.lit (.i32 l28)))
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
          (.uadd (.var "v") (.lit (.u64 (l13)))))))))))))))))
        (.seq (  (.if_ (.ult (.var "dst") (.stdVecLen "dist"))
          (.if_ (.ueq (.stdVecAt "dist" (.var "dst")) (.lit (.i32 l29)))
            (.return_ (.lit (.u64 (l14))))
            .skip)
          .fail))
        (.seq (.assign "len" (.lit (.u64 (l15))))
        (.seq (.assign "cur" (.var "dst"))
        (.seq (  .while_ (.une (.var "cur") (.var "src")) (  (.seq
          (.if_ (.ult (.var "len") (.stdVecLen "path"))
            (.vecSet "path" (.var "len") (.i32ofU64 (.var "cur")))
            .fail)
          (.seq
            (.if_ (.ult (.var "cur") (.stdVecLen "prev"))
              (.assign "cur" (.u64ofI32 (.stdVecAt "prev" (.var "cur"))))
              .fail)
            (.assign "len"
              (.uadd (.var "len") (.lit (.u64 (l16)))))))))
        (.seq (  (.seq
          (.if_ (.ult (.var "len") (.stdVecLen "path"))
            (.vecSet "path" (.var "len") (.i32ofU64 (.var "src")))
            .fail)
          (.assign "len"
            (.uadd (.var "len") (.lit (.u64 (l17)))))))
        (.seq (.assign "i" (.lit (.u64 (l18))))
        (.seq (  .while_ (.ult
          (.uadd (.umul (.lit (.u64 (l19))) (.var "i"))
            (.lit (.u64 (l20))))
          (.var "len")) (  (.seq (.assign "j"
                 (.usub (.usub (.var "len") (.lit (.u64 (l21))))
                   (.var "i")))
        (.seq (.if_ (.ult (.var "i") (.stdVecLen "path"))
                 (.if_ (.ult (.var "j") (.stdVecLen "path"))
                   (.seq (.assign "t" (.stdVecAt "path" (.var "i")))
                   (.seq (.vecSet "path" (.var "i") (.stdVecAt "path" (.var "j")))
                         (.vecSet "path" (.var "j") (.var "t"))))
                   .fail)
                 .fail)
        (.assign "i"
          (.uadd (.var "i") (.lit (.u64 (l22)))))))))
          (.return_ (.var "len"))))))))))))))⟩ =>
    if     l0 == BitVec.ofNat 64 0 &&
    l1 == BitVec.ofNat 32 0 &&
    l2 == BitVec.ofNat 64 1 &&
    l3 == BitVec.ofNat 32 0 &&
    l4 == BitVec.ofNat 64 0 &&
    l5 == BitVec.ofNat 64 0 &&
    l6 == BitVec.ofNat 32 0 &&
    l7 == BitVec.ofNat 64 1 &&
    l8 == BitVec.ofNat 32 1 &&
    l9 == BitVec.ofNat 64 1 &&
    l10 == BitVec.ofNat 64 0 &&
    l11 == BitVec.ofNat 32 0 &&
    l12 == BitVec.ofNat 32 0 &&
    l13 == BitVec.ofNat 64 1 &&
    l14 == BitVec.ofNat 64 0 &&
    l15 == BitVec.ofNat 64 0 &&
    l16 == BitVec.ofNat 64 1 &&
    l17 == BitVec.ofNat 64 1 &&
    l18 == BitVec.ofNat 64 0 &&
    l19 == BitVec.ofNat 64 2 &&
    l20 == BitVec.ofNat 64 1 &&
    l21 == BitVec.ofNat 64 1 &&
    l22 == BitVec.ofNat 64 1 &&
    l23 == BitVec.ofNat 32 1000000000 &&
    l24 == BitVec.ofNat 32 4294967295 &&
    l25 == BitVec.ofNat 32 4294967295 &&
    l26 == BitVec.ofNat 32 1000000000 &&
    l27 == BitVec.ofNat 32 1000000000 &&
    l28 == BitVec.ofNat 32 1000000000 &&
    l29 == BitVec.ofNat 32 1000000000
    then some .vecDijkstra
    else none
    -- Step 1.7 generic twin (`dijkstraBodyGen` in
    -- `Circe.Emit.VecDijkstra.Entry`).
  | ⟨_, [{ name := "m", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .sharedBorrow },
        { name := "dist", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "prev", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "done", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "path", ty := .struct "std::vector<int>" [.u 64, .u 64, .u 64], role := .mutBorrow 0 },
        { name := "n", ty := .u 64, role := .owned },
        { name := "src", ty := .u 64, role := .owned },
        { name := "dst", ty := .u 64, role := .owned }],
      .u 64, body⟩ =>
    if beqStmt body dijkstraBodyGen || beqStmt body dijkstraBodyGenM7
    then some .vecDijkstra else none
  | _ => none

/-
Circe.Lower.Body.List — fused entry bodies (List family).

Split out as its own family in 2.34 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower

/-- Nominal node-pointer type (documentary: `bindArgs` checks arity
    only): payload `i32`, encoded link `u32`. -/
def nodeTy : CType :=
  .struct "Node" [.i 32, .u 32]

/-- The fused entry seed: null predecessor, head cursor, null spare
    (the G5a init-all-loop-vars convention). -/
def linkRevSeed : CStmt :=
  .seq (.let_ "prev" nodeTy (.lit .nullptr))
  (.seq (.let_ "cur" nodeTy (.var "head"))
  (.let_ "nxt" nodeTy (.lit .nullptr)))

/-- One chase iteration: link read, link swing to the predecessor,
    predecessor advance, chase advance. -/
def linkRevBody : CStmt :=
  .seq (.assign "nxt" (.pgetNext (.var "cur")))
  (.seq (.psetNext (.var "cur") (.var "prev"))
  (.seq (.assign "prev" (.var "cur"))
    (.assign "cur" (.var "nxt"))))

/-- The chase: `cur != nullptr`. -/
def linkRevOuter : CStmt :=
  .while_ (.une (.var "cur") (.lit .nullptr)) linkRevBody

/-- The fused entry seed: zero counter, head cursor (the G5a
    init-all-loop-vars convention). -/
def listLengthSeed : CStmt :=
  .seq (.let_ "n" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
  (.let_ "cur" nodeTy (.var "head"))

/-- One count iteration: chase advance, counter bump. -/
def listLengthBody : CStmt :=
  .seq (.assign "cur" (.pgetNext (.var "cur")))
  (.assign "n" (.uadd (.var "n") (.lit (.u64 (BitVec.ofNat 64 1)))))

/-- The chase: `cur != nullptr`. -/
def listLengthOuter : CStmt :=
  .while_ (.une (.var "cur") (.lit .nullptr)) listLengthBody

/-- The chase-loop body (guard, hit-or-step): named so the
    agreement proof can rewrite it without literals. -/
def listFindLoopBody : CStmt :=
  (.seq (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
            (.return_ (.var "cur"))
            .skip)
    (.assign "cur" (.pgetNext (.var "cur"))))

/-- The chase loop (isolated for the loop/evaluator
    agreement: guard, hit-or-step body). -/
def listFindLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listFindLoopBody)

/-- Canonical CoreIR for `list_find`: seed the cursor, chase
    while `cur != nullptr`, return the hit cursor early,
    return null on exhaustion. -/
def listFindBody : CStmt :=
  (.seq (.let_ "cur" nodeTy (.var "head"))
    (.seq listFindLoop (.return_ (.lit .nullptr))))

/-- The copy loop body: allocate, copy the payload, clear the
    fresh link, append (head-case vs interior-case on the new
    tail), advance. -/
def listCopyLoopBody : CStmt :=
  (.seq (.let_ "nd" nodeTy .nnew)
    (.seq (.psetVal (.var "nd") (.pgetVal (.var "cur")))
      (.seq (.psetNext (.var "nd") (.lit .nullptr))
        (.seq (.if_ (.ueq (.var "tail") (.lit .nullptr))
                (.assign "new_head" (.var "nd"))
                (.psetNext (.var "tail") (.var "nd")))
          (.seq (.assign "tail" (.var "nd"))
            (.assign "cur" (.pgetNext (.var "cur"))))))))

/-- The copy loop (isolated for the loop/evaluator agreement). -/
def listCopyLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listCopyLoopBody)

/-- Canonical CoreIR for `list_copy`: seed the new head, the
    tail, and the cursor, chase, and return the new head. -/
def listCopyBody : CStmt :=
  (.seq (.let_ "new_head" nodeTy (.lit .nullptr))
    (.seq (.let_ "tail" nodeTy (.lit .nullptr))
      (.seq (.let_ "cur" nodeTy (.var "head"))
        (.seq listCopyLoop (.return_ (.var "new_head"))))))

/-- The clear loop body: save the link, free the cursor,
    advance. -/
def listClearLoopBody : CStmt :=
  (.seq (.assign "next" (.pgetNext (.var "cur")))
    (.seq (.nfree (.var "cur")) (.assign "cur" (.var "next"))))

/-- The clear loop (isolated for the loop/evaluator agreement). -/
def listClearLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listClearLoopBody)

/-- Canonical CoreIR for `list_clear`: seed the cursor and
    the link spare, chase and free, return the (now empty)
    head. -/
def listClearBody : CStmt :=
  (.seq (.let_ "cur" nodeTy (.var "head"))
    (.seq (.let_ "next" nodeTy (.lit .nullptr))
      (.seq listClearLoop (.return_ (.lit .nullptr)))))

/-- The chase-loop body (guard, hit-or-step): named so the
    agreement proof can rewrite it without literals. -/
def listEraseLoopBody : CStmt :=
  (.seq (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
            (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
                    (.assign "head" (.pgetNext (.var "cur")))
                    (.psetNext (.var "prev")
                      (.pgetNext (.var "cur"))))
              (.seq (.nfree (.var "cur"))
                (.return_ (.var "head"))))
            .skip)
    (.seq (.assign "prev" (.var "cur"))
      (.assign "cur" (.pgetNext (.var "cur")))))

/-- The chase loop (isolated for the loop/evaluator
    agreement: guard, hit-or-step body). -/
def listEraseLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listEraseLoopBody)

/-- Canonical CoreIR for `list_erase`: seed the cursors, chase
    while `cur != nullptr`, unlink + free + return on the first
    payload hit, step both cursors otherwise, return the head on
    exhaustion. -/
def listEraseBody : CStmt :=
  (.seq (.let_ "prev" nodeTy (.lit .nullptr))
    (.seq (.let_ "cur" nodeTy (.var "head"))
      (.seq listEraseLoop
        (.return_ (.var "head")))))

/-- The chase-loop body (guard, hit-or-step): named so the
    agreement proof can rewrite it without literals. On a match
    the link is saved, the predecessor (or the head) is swung
    past the victim, the victim is freed, and only the cursor
    advances; on a keep both cursors advance. -/
def listFilterLoopBody : CStmt :=
  (.if_ (.ueq (.pgetVal (.var "cur")) (.var "val"))
    (.seq (.assign "next" (.pgetNext (.var "cur")))
      (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
              (.assign "head" (.var "next"))
              (.psetNext (.var "prev") (.var "next")))
        (.seq (.nfree (.var "cur"))
          (.assign "cur" (.var "next")))))
    (.seq (.assign "prev" (.var "cur"))
      (.assign "cur" (.pgetNext (.var "cur")))))

/-- The chase loop (isolated for the loop/evaluator
    agreement: guard, hit-or-step body). -/
def listFilterLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listFilterLoopBody)

/-- Canonical CoreIR for `list_filter`: seed the cursors, chase
    while `cur != nullptr`, unlink + free + advance-only-cursor
    on every payload hit, step both cursors otherwise, return
    the (possibly new) head on exhaustion. -/
def listFilterBody : CStmt :=
  (.seq (.let_ "prev" nodeTy (.lit .nullptr))
    (.seq (.let_ "cur" nodeTy (.var "head"))
      (.seq (.let_ "next" nodeTy (.lit .nullptr))
        (.seq listFilterLoop
          (.return_ (.var "head"))))))

/-- The fused entry seed: both cursors at the head. -/
def listMiddleSeed : CStmt :=
  .seq (.let_ "slow" nodeTy (.var "head"))
  (.let_ "fast" nodeTy (.var "head"))

/-- The break check: `fast->next == null` exits the loop with
    slow at the middle (odd-length spine). -/
def listMiddleCheck : CStmt :=
  .if_ (.ueq (.pgetNext (.var "fast")) (.lit .nullptr))
    .break_ .skip

/-- One two-speed step: slow advances one link, fast two (the
    second hop nests a `pgetNext` — the first nested link
    chase). -/
def listMiddleStep : CStmt :=
  .seq (.assign "slow" (.pgetNext (.var "slow")))
  (.assign "fast" (.pgetNext (.pgetNext (.var "fast"))))

/-- The loop body: break check, then the two-speed step. -/
def listMiddleBody : CStmt :=
  .seq listMiddleCheck listMiddleStep

/-- The chase: `fast != nullptr`. -/
def listMiddleOuter : CStmt :=
  .while_ (.une (.var "fast") (.lit .nullptr)) listMiddleBody

/-- The chase-loop body (drop-or-step): named so the
    agreement proof can rewrite it without literals. The drop
    test is the short-circuit `&&` as the pure ternary —
    non-null predecessor and the payload equality test; the
    untaken arm never loads, so a null predecessor keeps
    silently. On a drop the link is saved, the predecessor is
    swung past the victim, the victim is freed, and only the
    cursor advances; on a keep both cursors advance. -/
def listUniqueLoopBody : CStmt :=
  (.if_ (.tif (.une (.var "prev") (.lit .nullptr))
            (.ueq (.pgetVal (.var "cur")) (.pgetVal (.var "prev")))
            (.lit (.b false)))
    (.seq (.assign "next" (.pgetNext (.var "cur")))
      (.seq (.psetNext (.var "prev") (.var "next"))
        (.seq (.nfree (.var "cur"))
          (.assign "cur" (.var "next")))))
    (.seq (.assign "prev" (.var "cur"))
      (.assign "cur" (.pgetNext (.var "cur")))))

/-- The chase loop (isolated for the loop/evaluator
    agreement: guard, drop-or-step body). -/
def listUniqueLoop : CStmt :=
  (.while_ (.une (.var "cur") (.lit .nullptr)) listUniqueLoopBody)

/-- Canonical CoreIR for `list_unique`: seed the cursors, chase
    while `cur != nullptr`, unlink + free + advance-only-cursor
    on every predecessor-equal payload, step both cursors
    otherwise, return the (unchanged) head on exhaustion. -/
def listUniqueBody : CStmt :=
  (.seq (.let_ "prev" nodeTy (.lit .nullptr))
    (.seq (.let_ "cur" nodeTy (.var "head"))
      (.seq (.let_ "next" nodeTy (.lit .nullptr))
        (.seq listUniqueLoop
          (.return_ (.var "head"))))))

/-- The chase-loop body (advance both cursors): named so the
    agreement proof can rewrite it without literals. -/
def listSortedInsertLoopBody : CStmt :=
  (.seq (.assign "prev" (.var "cur"))
    (.assign "cur" (.pgetNext (.var "cur"))))

/-- The chase loop (isolated for the loop/evaluator
    agreement): guard is the short-circuit `&&` as the pure
    ternary — non-null cursor and the signed keep-advancing
    test (`val < cur` false means `cur <= val`, landing
    before the first strictly greater payload). -/
def listSortedInsertLoop : CStmt :=
  (.while_ (.tif (.une (.var "cur") (.lit .nullptr))
              (.tif (.slt (.var "val") (.pgetVal (.var "cur")))
                (.lit (.b false))
                (.lit (.b true)))
              (.lit (.b false)))
    listSortedInsertLoopBody)

/-- Canonical CoreIR for `list_sorted_insert`: allocate the
    fresh node, store the payload, seed the cursors, chase to
    the landing point, swing the fresh link, swing the head
    (null predecessor) or the predecessor link, return the
    head. -/
def listSortedInsertBody : CStmt :=
  (.seq (.let_ "nd" nodeTy .nnew)
    (.seq (.psetVal (.var "nd") (.var "val"))
      (.seq (.let_ "prev" nodeTy (.lit .nullptr))
        (.seq (.let_ "cur" nodeTy (.var "head"))
          (.seq listSortedInsertLoop
            (.seq (.psetNext (.var "nd") (.var "cur"))
              (.seq (.if_ (.ueq (.var "prev") (.lit .nullptr))
                      (.assign "head" (.var "nd"))
                      (.psetNext (.var "prev") (.var "nd")))
                (.return_ (.var "head")))))))))

/-- Split-loop body: predecessor/store, link advance, counter bump. -/
def listRotateSplitBody : CStmt :=
  (.seq (.assign "prev" (.var "split"))
    (.seq (.assign "split" (.pgetNext (.var "split")))
      (.assign "i" (.uadd (.var "i")
        (.lit (.u64 (BitVec.ofNat 64 1)))))))

/-- Split-chase loop: `i < k` with predecessor/store/cursor bumps. -/
def listRotateSplitLoop : CStmt :=
  (.while_ (.ult (.var "i") (.var "k")) listRotateSplitBody)

/-- Split chase: advance `split` `k` steps remembering the
    predecessor in `prev`; the link read is unguarded, so
    `k > length` faults loud. -/
def listRotateSplit : CStmt :=
  (.seq (.let_ "split" nodeTy (.var "head"))
    (.seq (.let_ "prev" nodeTy (.lit .nullptr))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
        listRotateSplitLoop)))

/-- Cut store: sever the prefix from the suffix. -/
def listRotateCut : CStmt :=
  (.psetNext (.var "prev") (.lit .nullptr))

/-- One reverse-iteration body over the cursor triple
    `(prevX, curX, nxtX)`: link read, swing, advances. -/
def listRotatePassBody (prevX curX nxtX : String) : CStmt :=
  (.seq (.assign nxtX (.pgetNext (.var curX)))
    (.seq (.psetNext (.var curX) (.var prevX))
      (.seq (.assign prevX (.var curX))
        (.assign curX (.var nxtX)))))

/-- One reverse loop over the cursor triple. -/
def listRotatePassLoop (prevX curX nxtX : String) : CStmt :=
  (.while_ (.une (.var curX) (.lit .nullptr))
    (listRotatePassBody prevX curX nxtX))

/-- One reverse pass over the cursor triple `(prevX, curX, nxtX)`,
    seeded from the given start expression. -/
def listRotatePass (prevX curX nxtX : String) (start : CExpr) : CStmt :=
  (.seq (.let_ prevX nodeTy (.lit .nullptr))
    (.seq (.let_ curX nodeTy start)
      (.seq (.let_ nxtX nodeTy (.lit .nullptr))
        (listRotatePassLoop prevX curX nxtX))))

/-- Pass A: reverse the prefix segment. -/
def listRotatePassA : CStmt :=
  listRotatePass "prevA" "curA" "nxtA" (.var "head")

/-- Pass B: reverse the suffix segment. -/
def listRotatePassB : CStmt :=
  listRotatePass "prevB" "curB" "nxtB" (.var "split")

/-- Tail link: the old head (tail of the reversed prefix) points
    at the reversed suffix head. -/
def listRotateLink : CStmt :=
  (.psetNext (.var "head") (.var "prevB"))

/-- Pass All: reverse the joined chain. -/
def listRotatePassAll : CStmt :=
  listRotatePass "prevAll" "curAll" "nxtAll" (.var "prevA")

/-- Canonical CoreIR for `push_front`: allocate the node, write the
    payload, link the head, return the cell. -/
def pushFrontBody : CStmt :=
  (.seq (.let_ "nd" nodeTy .nnew)
    (.seq (.psetVal (.var "nd") (.var "val"))
      (.seq (.psetNext (.var "nd") (.var "head"))
        (.return_ (.var "nd")))))

def linkedReverseEntryBody : CStmt :=
   (.seq linkRevSeed (.seq linkRevOuter (.return_ (.var "prev"))))

def listLengthEntryBody : CStmt :=
   (.seq listLengthSeed
     (.seq listLengthOuter (.return_ (.var "n"))))

def listFindEntryBody : CStmt :=
   listFindBody

def listCopyEntryBody : CStmt :=
   listCopyBody

def listClearEntryBody : CStmt :=
   listClearBody

def listEraseEntryBody : CStmt :=
   listEraseBody

def listFilterEntryBody : CStmt :=
   listFilterBody

def listMiddleEntryBody : CStmt :=
   (.seq listMiddleSeed
     (.seq listMiddleOuter (.return_ (.var "slow"))))

def listUniqueEntryBody : CStmt :=
   listUniqueBody

def listSortedInsertEntryBody : CStmt :=
   listSortedInsertBody

def listRotateLeftEntryBody : CStmt :=
   (.seq (.if_ (.ueq (.var "head") (.lit .nullptr))
            (.return_ (.lit .nullptr))
            .skip)
     (.seq (.if_ (.ueq (.var "k") (.lit (.u64 (BitVec.ofNat 64 0))))
            (.return_ (.var "head"))
            .skip)
     (.seq listRotateSplit
       (.seq listRotateCut
         (.seq listRotatePassA
           (.seq listRotatePassB
             (.seq listRotateLink
               (.seq listRotatePassAll
                 (.return_ (.var "prevAll"))))))))))

def pushFrontEntryBody : CStmt :=
   pushFrontBody

end Lower

/-
Circe.Emit.VecDijkstra.Outer — R-slice outer loop: repeat select,
break when none is reachable, otherwise settle and relax.

The corpus (`tests/cpp/dijkstra.cpp`) runs `while (settled < n)`: reset
`u = n`, `best = INF`, `i = 0`, scan for the unsettled minimum, break
when `u == n || best == INF`, otherwise settle (`done[u] = 1`,
`settled++`), reset `v = 0`, and relax the settled row. The break is a
loop-scoped `break_` (the S3a precedent): firing it exits with
`fellThrough`, skipping settle and relax for the final round.
-/
import Circe.Emit.VecDijkstra.Walk
import Circe.Emit.VecDijkstra.Relax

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

/-- Outer forward: select, break when unreachable, else settle+relax. -/
def dijkstraOuterFwd (F : Nat) (mL distL prevL doneL : List (BitVec 32))
    (n settled : BitVec 64) :
    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64) :=
  match F with
  | 0 =>
    if settled.ult n then .error .AssertFail
    else .ok (distL, prevL, doneL, settled)
  | F + 1 =>
    if settled.ult n then
      match dijkstraSelectFwd F doneL distL n n 0 dijkstraInf with
      | .error e => .error e
      | .ok (u', best', _) =>
        if u' == n || best' == dijkstraInf then
          .ok (distL, prevL, doneL, settled)
        else
          match dijkstraSettleFwd doneL u' settled with
          | .error e => .error e
          | .ok (doneL', settled') =>
            match dijkstraRelaxFwd F mL distL prevL doneL' n u' 0 with
            | .error e => .error e
            | .ok (distL', prevL', _) =>
              dijkstraOuterFwd F mL distL' prevL' doneL' n settled'
    else .ok (distL, prevL, doneL, settled)

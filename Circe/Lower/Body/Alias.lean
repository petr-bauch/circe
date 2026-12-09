/-
Circe.Lower.Body.Alias — fused entry bodies (Alias family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Fused `alias_cond` entry body (mirrors `aliasCondFunc`). -/
def aliasCondEntryBody : CStmt :=
  .seq (.if_ (.var "c")
    (.mstore "p" (.lit (.u64 0))
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
    .skip)
  (.seq (.mstore "q" (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    (.return_ (.lit (.u32 0))))

/-- Fused `alias_cond2` entry body (mirrors `aliasCond2Func`). -/
def aliasCond2EntryBody : CStmt :=
  (.seq (.if_ (.var "c")
    (.mstore "p" (.lit (.u64 0))
      (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
    .skip)
  (.seq (.if_ (.var "d")
    (.mstore "q" (.lit (.u64 0))
      (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    .skip)
  (.return_ (.lit (.u32 0)))))

/-- Fused `alias_both` entry body (mirrors `aliasBothFunc`). -/
def aliasBothEntryBody : CStmt :=
  (.seq (.mstore "p" (.lit (.u64 0))
    (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
  (.seq (.mstore "q" (.lit (.u64 0))
    (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
    (.return_ (.lit (.u32 0)))))

end Lower

/-
Circe.Lower.Body.Optional — fused entry bodies (Optional family).

Split out of `Circe.Lower.Body` in 2.32 (behavior-preserving;
line budget).
-/
import Circe.CoreIR

namespace Lower


/-- Fused `_M_is_engaged` leaf body (mirrors `optHasFunc`). -/
def optHasEntryBody : CStmt :=
  .return_ (.optHas "b")

/-- Fused payload-`_M_get` leaf body (mirrors `optGetFunc`). -/
def optGetEntryBody : CStmt :=
  .return_ (.optGet "p")

/-- Fused `has_value` leaf body (mirrors `optHasValueFunc`). -/
def optHasValueEntryBody : CStmt :=
  .return_ (.optHas "o")

/-- Fused impl-`_M_get` body (mirrors `optImplGetFunc`). -/
def optImplGetEntryBody : CStmt :=
  .seq (.callRet "r" "_ZNKSt22_Optional_payload_baseIiE6_M_getEv" ["o"])
    (.return_ (.var "r"))

/-- Fused `operator*` leaf body (mirrors `optDerefOpFunc`). -/
def optDerefOpEntryBody : CStmt :=
  .return_ (.optGet "o")

/-- Fused `value()` leaf body (mirrors `optValueOpFunc`). -/
def optValueOpEntryBody : CStmt :=
  .if_ (.optHas "o") (.return_ (.optGet "o")) .fail

/-- Fused `__throw_bad_optional_access` body (mirrors `optThrowFunc`). -/
def optThrowEntryBody : CStmt :=
  .fail

/-- Fused `opt_deref` entry body (mirrors `optDerefFunc`). -/
def optDerefEntryBody : CStmt :=
  .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
  (.if_ (.var "h")
    (.seq (.callRet "v" "_ZNKRSt8optionalIiEdeEv" ["o"])
          (.return_ (.var "v")))
    (.return_ (.lit (.i32 (-1 : BitVec 32)))))

/-- Fused `opt_val_guarded` entry body (mirrors `optValueFunc`). -/
def optValueEntryBody : CStmt :=
  .seq (.callRet "h" "_ZNKSt8optionalIiE9has_valueEv" ["o"])
  (.if_ (.var "h")
    (.seq (.callRet "v" "_ZNKRSt8optionalIiE5valueEv" ["o"])
          (.return_ (.var "v")))
    (.return_ (.lit (.i32 (-1 : BitVec 32)))))

end Lower

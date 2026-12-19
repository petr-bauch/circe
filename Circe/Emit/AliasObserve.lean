/-
Circe.Emit.AliasObserve — Step 4.5: write-then-observe
through a may-alias pair (`p += 1; return q;`).

The second may-alias composition beyond the `alias_cond` /
`alias_cond2` / `alias_both` guard family: the returned
word observes the first store exactly when the two
references alias, so no pure `(p,q) → (p′, ret)` function
is sound without the address case split. The emission is
therefore an open-contract `Func` over `pinnedCell`
params with `mstore`/`mload` mirroring the source order,
proved directly in `Mem` space (transfer case-splits on
`decide (a = b)` exactly like `alias_both`, covering
`unknown` and `mayAlias`; the native split composes at
this second shape, so the Iris escalation trigger does
not fire — see `docs/PHASE4-INVENTORY.md`).
-/
import Circe.Emit.Fragment

/-- Mangled entry name (the canned `Func` carries the
    CIRGen name so GenOut output matches pipeline output
    byte-identically). -/
def aliasObserveName : String := "_Z13alias_observeRiS_"

/-- Canonical CoreIR for `tests/cpp/alias_observe.cpp`
    (`int32_t alias_observe(int &p, int &q)`: the
    unconditional `p`-store through its pin, then the
    `q` read-back as the return value). -/
def aliasObserveFunc : Func :=
  ⟨aliasObserveName,
   [{ name := "p", ty := .i 32, role := .pinnedCell },
    { name := "q", ty := .i 32, role := .pinnedCell }],
   .i 32,
   .seq (.mstore "p" (.lit (.u64 0))
     (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
   (.return_ (.mload "q" (.lit (.u64 0))))⟩

/-- Body check for the `matchFrag` arm, mirroring
    `isAliasBothBody`: the unconditional `p`-store and
    the `q` read-back return, with the exact offset and
    increment. -/
def isAliasObserveBody : CStmt → CStmt → Bool
  | .mstore "p" (.lit (.u64 z1))
      (.add (.mload "p" (.lit (.u64 z2))) (.lit (.i32 one))),
    .return_ (.mload "q" (.lit (.u64 z3))) =>
    z1 == 0 && z2 == 0 && z3 == 0 && one == 1
  | _, _ => false

/-- Open-contract mirror: the executable contract the
    `DiffAliasObserve` suite runs. Returns `(p′, ret)`:
    under aliasing the shared cell holds `p′`, so the
    return observes the store; disjoint, the return is
    the untouched `q`. -/
def aliasObserveSpec (p q : BitVec 32) (aliased : Bool) :
    Result (BitVec 32 × BitVec 32) :=
  match checkedAddI32 p 1 with
  | .error e => .error e
  | .ok a => .ok (a, if aliased then a else q)

/-
Circe.Emit.AliasBoth — two unconditional writers through a may-alias
pair (`*p += 1; *q += 2`, the `alias_cond` idiom with no guard).

This is the missing guard combination beside `alias_cond` (one
conditional arm, G3) and `alias_cond2` (two conditional arms, N15):
with no branch to hide behind, the `q` re-read after the first store
observes `p`'s write under aliasing, so no pure `(p,q)→(p′,q′)`
function is sound. The emission is therefore an open-contract `Func`
over `pinnedCell` params with `mstore`/`mload` mirroring the source
order, proved directly in `Mem` space (transfer case-splits on
`decide (a = b)` exactly like `alias_cond`/`alias_cond2`, covering
`unknown` and `mayAlias`).
-/
import Circe.Emit.Fragment

/-- Mangled entry name (F1 `reborrowName` precedent: the canned
    `Func` carries the CIRGen name so GenOut output matches pipeline
    output byte-identically). -/
def aliasBothName : String := "_Z10alias_bothRiS_"

/-- Canonical CoreIR for `tests/cpp/alias_both.cpp`
    (`void alias_both(int &p, int &q)`: the two unconditional `+=`
    stores through pins). -/
def aliasBothFunc : Func :=
  ⟨aliasBothName,
   [{ name := "p", ty := .i 32, role := .pinnedCell },
    { name := "q", ty := .i 32, role := .pinnedCell }],
   .void,
   (.seq (.mstore "p" (.lit (.u64 0))
     (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
   (.seq (.mstore "q" (.lit (.u64 0))
     (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
   (.return_ (.lit (.u32 0)))))⟩

/-- Body check for the `matchFrag` arm, mirroring
    `isAliasCondBody`: the first unconditional `p`-store and the
    rest — which must itself be the second store plus the void
    return — with the exact offsets and increments. -/
def isAliasBothBody : CStmt → CStmt → Bool
  | .mstore "p" (.lit (.u64 z1))
      (.add (.mload "p" (.lit (.u64 z2))) (.lit (.i32 one))),
    .seq (.mstore "q" (.lit (.u64 z3))
      (.add (.mload "q" (.lit (.u64 z4))) (.lit (.i32 two))))
    (.return_ (.lit (.u32 z))) =>
    z1 == 0 && z2 == 0 && z3 == 0 && z4 == 0 &&
    one == 1 && two == 2 && z == 0
  | _, _ => false

/-- Open-contract mirror: the executable contract the
    `DiffAliasBoth` suite runs. `tests/golden/AliasBoth.lean` is the
    tag-erased rendering of this def (pretty-printing trusted,
    semantics verified — the `_fwd` convention). Under aliasing both
    names read the one cell, so the arms return equal pairs. -/
def aliasBothSpec (p q : BitVec 32) (aliased : Bool) :
    Result (BitVec 32 × BitVec 32) :=
  match checkedAddI32 p 1 with
  | .error e => .error e
  | .ok a =>
    let qb := if aliased then a else q
    match checkedAddI32 qb 2 with
    | .error e => .error e
    | .ok b => .ok (if aliased then (b, b) else (a, b))

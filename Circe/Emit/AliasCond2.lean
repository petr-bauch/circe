/-
Circe.Emit.AliasCond2 — two conditional writers through a may-alias
pair (`if (c) *p += 1; if (d) *q += 2`, the `alias_cond` idiom with
a conditional second arm).

No pure `(p,q,c,d)→(p′,q′)` function is sound here: the `q` re-read
after the second branch observes the first branch's store under
aliasing, and whether the second store fires at all depends on `d`.
The emission is therefore an open-contract `Func` over `pinnedCell`
params with `mstore`/`mload` mirroring the source order, proved
directly in `Mem` space (transfer case-splits on `decide (a = b)`
exactly like `alias_cond`, covering `unknown` and `mayAlias`).
-/
import Circe.Emit.Fragment

/-- Mangled entry name (F1 `reborrowName` precedent: the canned
    `Func` carries the CIRGen name so GenOut output matches pipeline
    output byte-identically). -/
def aliasCond2Name : String := "_Z11alias_cond2RiS_bb"

/-- Canonical CoreIR for `tests/cpp/alias_cond2.cpp`
    (`void alias_cond2(int &p, int &q, bool c, bool d)`: the two
    branch-guarded `+=` stores through pins). -/
def aliasCond2Func : Func :=
  ⟨aliasCond2Name,
   [{ name := "p", ty := .i 32, role := .pinnedCell },
    { name := "q", ty := .i 32, role := .pinnedCell },
    { name := "c", ty := .bool, role := .owned },
    { name := "d", ty := .bool, role := .owned }],
   .void,
   (.seq (.if_ (.var "c")
     (.mstore "p" (.lit (.u64 0))
       (.add (.mload "p" (.lit (.u64 0))) (.lit (.i32 1))))
     .skip)
   (.seq (.if_ (.var "d")
     (.mstore "q" (.lit (.u64 0))
       (.add (.mload "q" (.lit (.u64 0))) (.lit (.i32 2))))
     .skip)
   (.return_ (.lit (.u32 0)))))⟩

/-- Body check for the `matchFrag` arm, mirroring
    `isAliasCondBody`: the first branch condition, its taken-branch
    `p`-store, and the rest — which must itself be the second guarded
    store plus the void return — with the exact offsets and
    increments. -/
def isAliasCond2Body (c : String) (t1 rest : CStmt) : Bool :=
  match t1, rest with
  | .mstore "p" (.lit (.u64 z1))
      (.add (.mload "p" (.lit (.u64 z2))) (.lit (.i32 one))),
    .seq (.if_ (.var d)
      (.mstore "q" (.lit (.u64 z3))
        (.add (.mload "q" (.lit (.u64 z4))) (.lit (.i32 two))))
      .skip)
    (.return_ (.lit (.u32 z))) =>
    c == "c" && d == "d" && z1 == 0 && z2 == 0 && z3 == 0 &&
    z4 == 0 && one == 1 && two == 2 && z == 0
  | _, _ => false

/-- Open-contract mirror (G3/S3b analogue): the executable contract
    the `DiffAliasCond2` suite runs. `tests/golden/AliasCond2.lean`
    is the tag-erased rendering of this def (pretty-printing trusted,
    semantics verified — the `_fwd` convention). Under aliasing both
    names read the one cell, so every arm returns equal pairs. -/
def aliasCond2Spec (p q : BitVec 32) (c d aliased : Bool) :
    Result (BitVec 32 × BitVec 32) :=
  match c with
  | true =>
    match checkedAddI32 p 1 with
    | .error e => .error e
    | .ok a =>
      let qb := if aliased then a else q
      match d with
      | true =>
        match checkedAddI32 qb 2 with
        | .error e => .error e
        | .ok b => .ok (if aliased then (b, b) else (a, b))
      | false => .ok (if aliased then (a, a) else (a, q))
  | false =>
    -- Under aliasing the shared cell holds `p`, so the `q` addend
    -- is `p` and both words read back the stored result.
    let qa := if aliased then p else q
    match d with
    | true =>
      match checkedAddI32 qa 2 with
      | .error e => .error e
      | .ok b => .ok (if aliased then (b, b) else (p, b))
    | false => .ok (if aliased then (p, p) else (p, q))

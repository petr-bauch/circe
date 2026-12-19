/-
Circe.Mem.Model — the addressful memory model: blocks, layout,
consistency, `memEval`/`memEvalProgStmt`/`memEvalProgFunc`,
`bindMemArgs`, and `oracleNoalias`; transfer instances live in
`Circe.Mem.Agree`.
-/
/- Part: expression-level mirror (split from `Circe.Mem.Model`, line budget;
`Circe.Mem.Model` re-exports this part). -/
import Circe.Base
import Circe.CoreIR
import Circe.Eval
import Circe.Mem.Model.Core

/-! ## `memEval`: `Eval` mirrored over memory -/

/-- Memory-level expression evaluation. Pure constructors delegate to
    `evalExpr` with memory untouched; `idx` / `idxi` / `vget` resolve
    the layout, run the tag/liveness/bounds check in `memLoad`, and
    cross-check the memory word against the value-level read
    (disagreement is `AssertFail`: memory and values can never silently
    diverge). -/
def memEvalExpr : CExpr → Env → Mem → Layout → Result Value
  | .lit l, _, _, _ => .ok (litVal l)
  | .var x, ρ, _, _ =>
    match envLookup ρ x with
    | some v => .ok v
    | none => .error .Uninit
  | .add a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.i32 x), .ok (.i32 y) => (checkedAddI32 x y).map .i32
    | .ok (.i64 x), .ok (.i64 y) => (checkedAddI64 x y).map .i64
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .uadd a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x + y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.u64 (x + y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .usub a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x - y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.u64 (x - y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .s64diff a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u64 x), .ok (.u64 y) => .ok (.i64 (x - y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .tif c t e, ρ, m, π =>
    match memEvalExpr c ρ m π with
    | .error err => .error err
    | .ok (.b true) => memEvalExpr t ρ m π
    | .ok (.b false) => memEvalExpr e ρ m π
    | .ok _ => .error .AssertFail
  | .umul a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x * y))
    | .ok (.i32 x), .ok (.i32 y) => .ok (.i32 (x * y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.u64 (x * y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .neg a, ρ, m, π =>
    match memEvalExpr a ρ m π with
    | .ok (.i32 x) => (checkedNegI32 x).map .i32
    | .ok _ => .error .AssertFail
    | .error e => .error e
  | .sdiv a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.i32 x), .ok (.i32 y) => (checkedDivI32 x y).map .i32
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .srem a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.i32 x), .ok (.i32 y) => (checkedRemI32 x y).map .i32
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .i8wrap a, ρ, m, π =>
    match memEvalExpr a ρ m π with
    | .ok (.i32 x) => .ok (.i32 (wrapI8 x))
    | .ok _ => .error .AssertFail
    | .error e => .error e
  | .bxor a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x ^^^ y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .band a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x &&& y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .bor a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.u32 (x ||| y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .bshl a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) =>
      (checkedShiftU32 x y (· <<< ·)).map .u32
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .bshr a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) =>
      (checkedShiftU32 x y (· >>> ·)).map .u32
    | .ok (.u64 x), .ok (.u64 y) =>
      (checkedShiftU64 x y (· >>> ·)).map .u64
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .ult a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.b (x.ult y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.b (x.ult y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .slt a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.i32 x), .ok (.i32 y) => .ok (.b (x.slt y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .ueq a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.b (x == y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.b (x == y))
    | .ok (.i32 x), .ok (.i32 y) => .ok (.b (x == y))
    | .ok (.i64 x), .ok (.i64 y) => .ok (.b (x == y))
    | .ok (.ptrVal x), .ok (.ptrVal y) => .ok (.b (x == y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .une a b, ρ, m, π =>
    match memEvalExpr a ρ m π, memEvalExpr b ρ m π with
    | .ok (.u32 x), .ok (.u32 y) => .ok (.b (x != y))
    | .ok (.u64 x), .ok (.u64 y) => .ok (.b (x != y))
    | .ok (.i32 x), .ok (.i32 y) => .ok (.b (x != y))
    | .ok (.i64 x), .ok (.i64 y) => .ok (.b (x != y))
    | .ok (.ptrVal x), .ok (.ptrVal y) => .ok (.b (x != y))
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .idx arr ie, ρ, m, π =>
    match layoutLookup π arr with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ arr with
      | .ok (.u32 i), some (.arr32 l) =>
        match memLoad m a t i.toNat, l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.u32 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .idxi arr ie, ρ, m, π =>
    match layoutLookup π arr with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ arr with
      | .ok (.u64 i), some (.arr32 l) =>
        match memLoad m a t i.toNat, l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.i32 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .idxu arr ie, ρ, m, π =>
    match layoutLookup π arr with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ arr with
      | .ok (.u64 i), some (.arr32 l) =>
        match memLoad m a t i.toNat, l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.u32 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .optHas o, ρ, m, π =>
    match layoutLookup π o with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 1, envLookup ρ o with
      | .ok ew, some (.optVal v) =>
        if ew == (if v.isSome then 1 else 0 : BitVec 32) then
          .ok (.b v.isSome)
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .optGet o, ρ, m, π =>
    match layoutLookup π o with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 0, memLoad m a t 1, envLookup ρ o with
      | .ok w, .ok ew, some (.optVal (some x)) =>
        if w == x then
          if ew == 1 then .ok (.i32 x) else .error .AssertFail
        else .error .AssertFail
      | .ok _, .ok _, some (.optVal none) => .error .AssertFail
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, _ => .error .AssertFail
  | .spanLen s, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 0, envLookup ρ s with
      | .ok w, some (.spanVal l) =>
        if w == BitVec.ofNat 32 l.length then
          .ok (.u64 (BitVec.ofNat 64 l.length))
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .spanAt s ie, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ s with
      | .ok (.u64 i), some (.spanVal l) =>
        match memLoad m a t (i.toNat + 1), l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.i32 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .viewLen s, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 0, envLookup ρ s with
      | .ok w, some (.viewVal l) =>
        if w == BitVec.ofNat 32 l.length then
          .ok (.u64 (BitVec.ofNat 64 l.length))
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .viewAt s ie, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ s with
      | .ok (.u64 i), some (.viewVal l) =>
        match memLoad m a t (i.toNat + 1), l[i.toNat]? with
        | .ok w, some x =>
          if w == BitVec.ofNat 32 x.toNat then
            .ok (.i32 (x.signExtend 32))
          else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .mload s ie, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π with
      | .ok (.u64 i) =>
        match memLoad m a t i.toNat with
        | .ok w => .ok (.i32 w)
        | .error e => .error e
      | .ok _ => .error .AssertFail
      | .error e => .error e
  | .pgetNext e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.ptrVal (some a)) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 1 with
        | .ok w => .ok (.ptrVal (addrOfWord w))
        | .error e => .error e
    | .ok _ => .error .AssertFail
    | .error err => .error err
  | .pgetVal e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.ptrVal (some a)) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 0 with
        | .ok w => .ok (.i32 w)
        | .error e => .error e
    | .ok _ => .error .AssertFail
    | .error err => .error err
  | .pgetRight e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.ptrVal (some a)) =>
      match memFind m a with
      | none => .error .AssertFail
      | some b =>
        match memLoad m a b.tag 2 with
        | .ok w => .ok (.ptrVal (addrOfWord w))
        | .error e => .error e
    | .ok _ => .error .AssertFail
    | .error err => .error err
  | .stdVecLen s, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 0, envLookup ρ s with
      | .ok w, some (.stdVecVal l) =>
        if w == BitVec.ofNat 32 l.length then
          .ok (.u64 (BitVec.ofNat 64 l.length))
        else .error .AssertFail
      | .ok w, some (.stdVecVal64 l) =>
        if w == BitVec.ofNat 32 l.length then
          .ok (.u64 (BitVec.ofNat 64 l.length))
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .stdVecAt s ie, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ s with
      | .ok (.u64 i), some (.stdVecVal l) =>
        match memLoad m a t (i.toNat + 1), l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.i32 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok (.u64 i), some (.stdVecVal64 l) =>
        match memLoad64 m a t i.toNat, l[i.toNat]? with
        | .ok w, some v => if w == v then .ok (.u64 v) else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .vgrowLen s, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 0, envLookup ρ s with
      | .ok w, some (.stdVecOwned _ len _) =>
        if w == BitVec.ofNat 32 len then
          .ok (.u64 (BitVec.ofNat 64 len))
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .vgrowCap s, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memLoad m a t 1, envLookup ρ s with
      | .ok w, some (.stdVecOwned _ _ cap) =>
        if w == BitVec.ofNat 32 cap then
          .ok (.u64 (BitVec.ofNat 64 cap))
        else .error .AssertFail
      | .error e, _ => .error e
      | _, _ => .error .AssertFail
  | .vgrowAt s ie, ρ, m, π =>
    match layoutLookup π s with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ s with
      | .ok (.u64 i), some (.stdVecOwned b len _) =>
        match memLoad m a t (i.toNat + 2), b.val[i.toNat]? with
        | .ok w, some v =>
          if w == v then
            if i.toNat < len then .ok (.i32 v) else .error .OOB
          else .error .AssertFail
        | .error e, _ => .error e
        | _, _ => .error .AssertFail
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .vgrowNew ce, ρ, m, π =>
    match memEvalExpr ce ρ m π with
    | .error e => .error e
    | .ok (.u64 n) =>
      match vecNew n.toNat with
      | .error e => .error e
      | .ok v => .ok (.stdVecOwned v 0 n.toNat)
    | .ok _ => .error .AssertFail
  | .vgrowSetLen s e, ρ, m, π =>
    match envLookup ρ s with
    | none => .error .Uninit
    | some (.stdVecOwned b _ cap) =>
      match memEvalExpr e ρ m π with
      | .error err => .error err
      | .ok (.u64 n) => .ok (.stdVecOwned b n.toNat cap)
      | .ok _ => .error .AssertFail
    | some _ => .error .AssertFail
  | .u64ofI64 e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok (.i64 d) => .ok (.u64 d)
    | .ok _ => .error .AssertFail
  | .vnew se, ρ, m, π =>
    match memEvalExpr se ρ m π with
    | .error e => .error e
    | .ok (.u32 n) =>
      match vecNew n.toNat with
      | .error e => .error e
      | .ok v => .ok (.vecVal v)
    | .ok (.u64 n) =>
      match vecNew64 n.toNat with
      | .error e => .error e
      | .ok v => .ok (.vecVal64 v)
    | .ok _ => .error .AssertFail
  | .vget arr ie, ρ, m, π =>
    match layoutLookup π arr with
    | none => .error .AssertFail
    | some (a, t) =>
      match memEvalExpr ie ρ m π, envLookup ρ arr with
      | .ok (.u32 i), some (.vecVal v) =>
        match memLoad m a t i.toNat, vecGet v i.toNat with
        | .ok w, .ok x => if w == x then .ok (.u32 x) else .error .AssertFail
        | .error e, _ => .error e
        | _, .error e => .error e
      | .ok (.u64 i), some (.vecVal64 v) =>
        match memLoad64 m a t i.toNat, vecGet64 v i.toNat with
        | .ok w, .ok x => if w == x then .ok (.u64 x) else .error .AssertFail
        | .error e, _ => .error e
        | _, .error e => .error e
      | .ok _, _ => .error .AssertFail
      | .error e, _ => .error e
  | .nnew, _, _, _ => .error .AssertFail
  | .nnew3, _, _, _ => .error .AssertFail
  | .arrNew _, _, _, _ => .error .AssertFail
  | .linkOf e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok (.ptrVal (some a)) => .ok (.u32 (linkWord (some a)))
    | .ok _ => .error .AssertFail
  | .ptrOf e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .error err => .error err
    | .ok (.u32 w) => .ok (.ptrVal (addrOfWord w))
    | .ok _ => .error .AssertFail
  | .boxNew se, ρ, m, π =>
    match memEvalExpr se ρ m π with
    | .error e => .error e
    | .ok (.i32 x) =>
      match boxNew x with
      | .error e => .error e
      | .ok b => .ok (.boxVal b)
    | .ok _ => .error .AssertFail
  | .boxGet b, ρ, m, π =>
    match layoutLookup π b with
    | none => .error .AssertFail
    | some (a, t) =>
      match envLookup ρ b with
      | some (.boxVal v) =>
        match memLoad m a t 0, boxGet v with
        | .ok w, .ok x => if w == x then .ok (.i32 x) else .error .AssertFail
        | .error e, _ => .error e
        | _, .error e => .error e
      | _ => .error .AssertFail
  | .fget obj field, ρ, _, _ =>
    match envLookup ρ obj with
    | none => .error .Uninit
    | some (.structVal _ fields) =>
      match fieldLookup fields field with
      | some x => .ok (.i32 x)
      | none => .error .AssertFail
    | some _ => .error .AssertFail
  | .pmk x y, ρ, m, π =>
    match memEvalExpr x ρ m π, memEvalExpr y ρ m π with
    | .ok (.i32 xv), .ok (.i32 yv) =>
      .ok (.structVal "Point" [("x", xv), ("y", yv)])
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .pair x y, ρ, m, π =>
    match memEvalExpr x ρ m π, memEvalExpr y ρ m π with
    | .ok (.i32 xv), .ok (.i32 yv) =>
      .ok (.structVal "IPair" [("a", xv), ("b", yv)])
    | .ok _, .ok _ => .error .AssertFail
    | .error e, _ => .error e
    | _, .error e => .error e
  | .i32ofU64 e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.u64 x) => .ok (.i32 (BitVec.ofNat 32 x.toNat))
    | .ok _ => .error .AssertFail
    | .error e => .error e
  | .u64ofI32 e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.i32 x) => .ok (.u64 (x.signExtend 64))
    | .ok _ => .error .AssertFail
    | .error e => .error e
  | .u64ofU32 e, ρ, m, π =>
    match memEvalExpr e ρ m π with
    | .ok (.u32 x) => .ok (.u64 (x.zeroExtend 64))
    | .ok (.i32 x) => .ok (.u64 (x.signExtend 64))
    | .ok _ => .error .AssertFail
    | .error e => .error e

/-- Pure-expression agreement for closed shapes: `lit`/`var` hold by
    definition; binary operators agree once their discriminants are
    constructor-headed (supplied per use-site via env facts — the
    equation-lemma unfolding of a `match` never reproduces a
    hand-written `match`, so there is deliberately no general
    conditional lemma for `add`/`uadd`/`umul`/`ult`/`ueq`: every
    transfer/body proof below reduces both sides fully from concrete
    facts instead, exactly like the existing `emit_correct` proofs). -/
theorem memEvalExpr_lit (l : CLit) (ρ : Env) (m : Mem) (π : Layout) :
    memEvalExpr (.lit l) ρ m π = evalExpr (.lit l) ρ := rfl

theorem memEvalExpr_var (x : String) (ρ : Env) (m : Mem) (π : Layout) :
    memEvalExpr (.var x) ρ m π = evalExpr (.var x) ρ := rfl

/-- `fget` is pure (struct values need no footprint): memory untouched,
    agreement with `Eval` by definition. -/
theorem memEvalExpr_fget (obj field : String) (ρ : Env) (m : Mem)
    (π : Layout) :
    memEvalExpr (.fget obj field) ρ m π = evalExpr (.fget obj field) ρ := rfl

/-- `add` over `fget`/`var` agrees (the `translate` shape): both sides
    read the same field and delta, then run `checkedAddI32`. -/
theorem memEvalExpr_add_fget_var (ρ : Env) (m : Mem) (π : Layout)
    (obj f xv : String) (tag : String) (fields : List (String × BitVec 32))
    (px dx : BitVec 32)
    (hobj : envLookup ρ obj = some (.structVal tag fields))
    (hfield : fieldLookup fields f = some px)
    (hvar : envLookup ρ xv = some (.i32 dx)) :
    memEvalExpr (.add (.fget obj f) (.var xv)) ρ m π =
      (checkedAddI32 px dx).map .i32 := by
  simp [memEvalExpr, hobj, hfield, hvar]

/-- `add` of a variable and an `i32` literal agrees (F1: the fused
    reborrow adds): both sides read the same variable, then run
    `checkedAddI32`. All-variable statement, like its `Eval` twin —
    see `evalExpr_add_var_lit` for why literals never appear here. -/
theorem memEvalExpr_add_var_lit (ρ : Env) (m : Mem) (π : Layout)
    (x : String) (k v : BitVec 32)
    (hx : envLookup ρ x = some (.i32 v)) :
    memEvalExpr (.add (.var x) (.lit (.i32 k))) ρ m π =
      (checkedAddI32 v k).map .i32 := by
  simp [memEvalExpr, litVal, hx]

/-- General `add` combinator (G3/S3): the checked add runs on the
    evaluated operands (mirror of `memEvalExpr_pair_ok`). -/
theorem memEvalExpr_add_ok (e₁ e₂ : CExpr) (ρ : Env) (m : Mem)
    (π : Layout) (x y : BitVec 32)
    (h₁ : memEvalExpr e₁ ρ m π = .ok (.i32 x))
    (h₂ : memEvalExpr e₂ ρ m π = .ok (.i32 y)) :
    memEvalExpr (.add e₁ e₂) ρ m π =
      (checkedAddI32 x y).map .i32 := by
  simp [memEvalExpr, h₁, h₂]

/-- `pair` on two `i32`s builds the `IPair` struct value (G2: the
    writer-pair outputs; mirror of `evalExpr_pair_ok`). -/
theorem memEvalExpr_pair_ok (x y : CExpr) (ρ : Env) (m : Mem)
    (π : Layout) (xv yv : BitVec 32)
    (hx : memEvalExpr x ρ m π = .ok (.i32 xv))
    (hy : memEvalExpr y ρ m π = .ok (.i32 yv)) :
    memEvalExpr (.pair x y) ρ m π =
      .ok (.structVal "IPair" [("a", xv), ("b", yv)]) := by
  simp [memEvalExpr, hx, hy]

/-- `idx` agreement under consistency: the layout pin resolves, the tag
    matches, the block is live, and the memory word equals the
    value-level element — so the cross-check succeeds and both sides
    read the same word. -/
theorem memEvalExpr_idx_hit (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 32)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.arr32 l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u32 i))
    (hmem : memLoad m a t i.toNat = .ok x)
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.idx arr ie) ρ m π = evalExpr (.idx arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `idxi` agreement under consistency (the `std::array` read
    shape): same tag/liveness discipline as `idx`, at a `u64` index
    with the word delivered as `i32` — so the cross-check succeeds and
    both sides read the same word. -/
theorem memEvalExpr_idxi_hit (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.arr32 l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .ok x)
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.idxi arr ie) ρ m π = evalExpr (.idxi arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `idxi` OOB agreement: when both the memory load and the value
    read fail `OOB` off the end, both sides fail loudly together
    (mirrors `evalExpr_idxi_oob`). -/
theorem memEvalExpr_idxi_oob (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.arr32 l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .error .OOB)
    (hval : l[i.toNat]? = none) :
    memEvalExpr (.idxi arr ie) ρ m π = evalExpr (.idxi arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval]

/-- `idxu` agreement under consistency (N9: the unsigned array read
    for the insertion-sort element comparison) — mirrors `idxi`, with
    the word delivered as `u32`. -/
theorem memEvalExpr_idxu_hit (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.arr32 l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .ok x)
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.idxu arr ie) ρ m π = evalExpr (.idxu arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `idxu` OOB agreement (mirrors `evalExpr_idxu_oob`). -/
theorem memEvalExpr_idxu_oob (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.arr32 l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .error .OOB)
    (hval : l[i.toNat]? = none) :
    memEvalExpr (.idxu arr ie) ρ m π = evalExpr (.idxu arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval]

/-- `optHas` agreement: the engaged-bit word in memory matches the
    `optVal` flag, so both sides report the same boolean (mirrors
    `evalExpr_optHas_some`/`evalExpr_optHas_none`; the hypothesis
    is stated per case via the `ew` word to avoid case-splitting on
    `v` inside the proof). -/
theorem memEvalExpr_optHas_hit (o : String) (ρ : Env)
    (m : Mem) (π : Layout) (v : Option (BitVec 32)) (a : Addr) (t : Nat)
    (ew : BitVec 32)
    (hlay : layoutLookup π o = some (a, t))
    (ho : envLookup ρ o = some (.optVal v))
    (hmem : memLoad m a t 1 = .ok ew)
    (hval : ew = (if v.isSome then 1 else 0 : BitVec 32)) :
    memEvalExpr (.optHas o) ρ m π = evalExpr (.optHas o) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, ho, hmem, hval, beq_self_eq_true,
    ↓reduceIte]

/-- `optGet` agreement on an engaged optional: both memory words
    (payload + engaged bit) match the `optVal` word, so both sides
    deliver it. -/
theorem memEvalExpr_optGet_hit (o : String) (ρ : Env)
    (m : Mem) (π : Layout) (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π o = some (a, t))
    (ho : envLookup ρ o = some (.optVal (some x)))
    (hmem0 : memLoad m a t 0 = .ok x)
    (hmem1 : memLoad m a t 1 = .ok 1) :
    memEvalExpr (.optGet o) ρ m π = evalExpr (.optGet o) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, ho, hmem0, hmem1, beq_self_eq_true,
    ↓reduceIte]

/-- `optGet` agreement on a disengaged optional: both sides fail
    `AssertFail` loudly (the `unreachable` assert made loud). -/
theorem memEvalExpr_optGet_oob (o : String) (ρ : Env)
    (m : Mem) (π : Layout) (w ew : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π o = some (a, t))
    (ho : envLookup ρ o = some (.optVal none))
    (hmem0 : memLoad m a t 0 = .ok w)
    (hmem1 : memLoad m a t 1 = .ok ew) :
    memEvalExpr (.optGet o) ρ m π = evalExpr (.optGet o) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, ho, hmem0, hmem1]

/-- `spanLen` agreement: the extent word in memory matches the
    `spanVal` length, so both sides report the same `u64` word. -/
theorem memEvalExpr_spanLen_hit (s : String) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.spanVal l))
    (hmem : memLoad m a t 0 = .ok (BitVec.ofNat 32 l.length)) :
    memEvalExpr (.spanLen s) ρ m π = evalExpr (.spanLen s) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hs, hmem, beq_self_eq_true,
    ↓reduceIte]

/-- `spanAt` agreement on an in-bounds index: the reified word in
    memory matches the `spanVal` word, so both sides deliver it
    (mirrors `memEvalExpr_idxi_hit`; the extent word shifts memory
    offsets by one). -/
theorem memEvalExpr_spanAt_hit (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.spanVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .ok x)
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.spanAt s ie) ρ m π = evalExpr (.spanAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `mload` delivers the pinned word (G3/S3 `B2` load, the equation
    twin of `memEvalStmtFuel_mstore_ok`). -/
theorem memEvalExpr_mload_hit (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (i : BitVec 64) (w : BitVec 32)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .ok w) :
    memEvalExpr (.mload s ie) ρ m π = .ok (.i32 w) := by
  simp only [memEvalExpr, hlay, hi, hmem]

/-- `mload` propagates `memLoad` errors (tag mismatch, dead block,
    short read, unpinned slot via the arm). -/
theorem memEvalExpr_mload_err (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (i : BitVec 64)
    (a : Addr) (t : Nat) (e : Panic)
    (hlay : layoutLookup π s = some (a, t))
    (hi : memEvalExpr ie ρ m π = .ok (.u64 i))
    (hmem : memLoad m a t i.toNat = .error e) :
    memEvalExpr (.mload s ie) ρ m π = .error e := by
  simp only [memEvalExpr, hlay, hi, hmem]

/-- `pgetNext` on a live node reads the link word at index 1 and
    decodes it (L3a: the block's own tag is used, so no layout pin
    is needed). -/
theorem memEvalExpr_pgetNext_hit (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr) (w : BitVec 32)
    (b : Block)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .ok w) :
    memEvalExpr (.pgetNext e) ρ m π =
      .ok (.ptrVal (addrOfWord w)) := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `pgetNext` on null is loud (L3a: the null miss — dereferencing
    `nullptr` is `AssertFail`, never a silent default). -/
theorem memEvalExpr_pgetNext_null (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal none)) :
    memEvalExpr (.pgetNext e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he]

/-- `pgetNext` on a missing block is loud. -/
theorem memEvalExpr_pgetNext_miss (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = none) :
    memEvalExpr (.pgetNext e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he, hfind]

/-- `pgetNext` propagates `memLoad` errors (dead block, short read). -/
theorem memEvalExpr_pgetNext_err (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (b : Block) (werr : Panic)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 1 = .error werr) :
    memEvalExpr (.pgetNext e) ρ m π = .error werr := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `pgetVal` on a live node reads the payload word at index 0
    (no decoding — payloads are raw `i32`). -/
theorem memEvalExpr_pgetVal_hit (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr) (w : BitVec 32)
    (b : Block)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 0 = .ok w) :
    memEvalExpr (.pgetVal e) ρ m π = .ok (.i32 w) := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `pgetRight` on a live node reads the right-link word at
    index 2 and decodes it (P1 tree kit: same discipline as
    `pgetNext`, one cell over). -/
theorem memEvalExpr_pgetRight_hit (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr) (w : BitVec 32)
    (b : Block)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 2 = .ok w) :
    memEvalExpr (.pgetRight e) ρ m π =
      .ok (.ptrVal (addrOfWord w)) := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `pgetRight` on null is loud (dereferencing `nullptr` is
    `AssertFail`, as for `pgetNext`). -/
theorem memEvalExpr_pgetRight_null (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal none)) :
    memEvalExpr (.pgetRight e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he]

/-- `pgetRight` on a missing block is loud. -/
theorem memEvalExpr_pgetRight_miss (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = none) :
    memEvalExpr (.pgetRight e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he, hfind]

/-- `pgetRight` propagates `memLoad` errors (dead block, short
    read). -/
theorem memEvalExpr_pgetRight_err (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (b : Block) (werr : Panic)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 2 = .error werr) :
    memEvalExpr (.pgetRight e) ρ m π = .error werr := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `pgetVal` on null is loud (dereferencing `nullptr` is
    `AssertFail`, as for `pgetNext`). -/
theorem memEvalExpr_pgetVal_null (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal none)) :
    memEvalExpr (.pgetVal e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he]

/-- `pgetVal` on a missing block is loud. -/
theorem memEvalExpr_pgetVal_miss (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = none) :
    memEvalExpr (.pgetVal e) ρ m π = .error .AssertFail := by
  simp only [memEvalExpr, he, hfind]

/-- `pgetVal` propagates `memLoad` errors (dead block, short read). -/
theorem memEvalExpr_pgetVal_err (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (a : Addr)
    (b : Block) (werr : Panic)
    (he : memEvalExpr e ρ m π = .ok (.ptrVal (some a)))
    (hfind : memFind m a = some b)
    (hmem : memLoad m a b.tag 0 = .error werr) :
    memEvalExpr (.pgetVal e) ρ m π = .error werr := by
  simp only [memEvalExpr, he, hfind, hmem]

/-- `spanAt` OOB agreement: the memory load itself fails `OOB`
    past the reified words, so both sides fail `OOB` loudly
    (mirrors `memEvalExpr_idxi_oob`). -/
theorem memEvalExpr_spanAt_oob (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.spanVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .error .OOB)
    (hval : l[i.toNat]? = none) :
    memEvalExpr (.spanAt s ie) ρ m π = evalExpr (.spanAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval]

/-- `viewLen` agreement: the length word in memory matches the
    `viewVal` length, so both sides report the same `u64` word. -/
theorem memEvalExpr_viewLen_hit (s : String) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 8)) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.viewVal l))
    (hmem : memLoad m a t 0 = .ok (BitVec.ofNat 32 l.length)) :
    memEvalExpr (.viewLen s) ρ m π = evalExpr (.viewLen s) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hs, hmem, beq_self_eq_true,
    ↓reduceIte]

/-- `viewAt` agreement on an in-bounds index: the memory word holds
    the zero-extended byte (one byte per word cell, the word-level
    abstraction — native packs bytes, the model does not), so both
    sides deliver the sign-extended `i32`. -/
theorem memEvalExpr_viewAt_hit (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 8)) (i : BitVec 64)
    (x : BitVec 8) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.viewVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .ok (BitVec.ofNat 32 x.toNat))
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.viewAt s ie) ρ m π = evalExpr (.viewAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `viewAt` OOB agreement: the memory load itself fails `OOB`
    past the reified bytes, so both sides fail `OOB` loudly. -/
theorem memEvalExpr_viewAt_oob (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 8)) (i : BitVec 64)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.viewVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .error .OOB)
    (hval : l[i.toNat]? = none) :
    memEvalExpr (.viewAt s ie) ρ m π = evalExpr (.viewAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval]

/-- `stdVecLen` agreement: the length word in memory matches the
    `stdVecVal` length, so both sides report the same `u64` word. -/
theorem memEvalExpr_stdVecLen_hit (s : String) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecVal l))
    (hmem : memLoad m a t 0 = .ok (BitVec.ofNat 32 l.length)) :
    memEvalExpr (.stdVecLen s) ρ m π = evalExpr (.stdVecLen s) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hs, hmem, beq_self_eq_true,
    ↓reduceIte]

/-- `stdVecAt` agreement on an in-bounds index: the reified word in
    memory matches the `stdVecVal` word, so both sides deliver it
    (mirrors `memEvalExpr_spanAt_hit`; the length word shifts memory
    offsets by one). -/
theorem memEvalExpr_stdVecAt_hit (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .ok x)
    (hval : l[i.toNat]? = some x) :
    memEvalExpr (.stdVecAt s ie) ρ m π = evalExpr (.stdVecAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `stdVecAt` OOB agreement: the memory load itself fails `OOB`
    past the reified words, so both sides fail `OOB` loudly
    (mirrors `memEvalExpr_spanAt_oob`). -/
theorem memEvalExpr_stdVecAt_oob (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (l : List (BitVec 32)) (i : BitVec 64)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecVal l))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad m a t (i.toNat + 1) = .error .OOB)
    (hval : l[i.toNat]? = none) :
    memEvalExpr (.stdVecAt s ie) ρ m π = evalExpr (.stdVecAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval]

/-- `usub` agreement: both sides evaluate the operands the same way,
    so the wrapping subtraction agrees (N4d-iv-b1). -/
theorem memEvalExpr_usub_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.usub a b) ρ m π = evalExpr (.usub a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `add` agreement: both sides evaluate the operands the same way,
    so the checked addition agrees (H3: the `cond_pair` let bodies;
    mirrors `memEvalExpr_usub_agree`). -/
theorem memEvalExpr_add_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.add a b) ρ m π = evalExpr (.add a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `bshr` agreement: both sides evaluate the operands first
    (V1: midpoint halving runs through `memEvalExpr` too). -/
theorem memEvalExpr_bshr_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.bshr a b) ρ m π = evalExpr (.bshr a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `slt` agreement: both sides evaluate the operands first. -/
theorem memEvalExpr_slt_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.slt a b) ρ m π = evalExpr (.slt a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `pair` agreement: both sides build the same `IPair` struct
    (H3: the `cond_pair` return; mirrors `memEvalExpr_usub_agree`). -/
theorem memEvalExpr_pair_agree (x y : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (hx : memEvalExpr x ρ m π = evalExpr x ρ)
    (hy : memEvalExpr y ρ m π = evalExpr y ρ) :
    memEvalExpr (.pair x y) ρ m π = evalExpr (.pair x y) ρ := by
  simp only [memEvalExpr, evalExpr, hx, hy]
  rfl

/-- `i32ofU64` agreement: both sides narrow the same way
    (V2: the two-sum `(int)` index casts; mirrors
    `memEvalExpr_u64ofI64_agree`). -/
theorem memEvalExpr_i32ofU64_agree (e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.i32ofU64 e) ρ m π = evalExpr (.i32ofU64 e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `u64ofI32` agreement: both sides widen the same way
    (G5a: C integer promotion on the pop-read). -/
theorem memEvalExpr_u64ofI32_agree (e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.u64ofI32 e) ρ m π = evalExpr (.u64ofI32 e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `linkOf` agreement: both sides encode the live pointer the
    same way (P1 inorder stack kit: pushing the cursor). -/
theorem memEvalExpr_linkOf_agree (e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.linkOf e) ρ m π = evalExpr (.linkOf e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `ptrOf` agreement: both sides decode the word the same way
    (P1 inorder stack kit: popping the cursor). -/
theorem memEvalExpr_ptrOf_agree (e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.ptrOf e) ρ m π = evalExpr (.ptrOf e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `arrNew` agreement: both sides fail loudly together (P1
    inorder stack kit: allocation has no value mirror, like
    `nnew3` — the allocating `let` arm does the work). -/
theorem memEvalExpr_arrNew_agree (se : CExpr) (ρ : Env) (m : Mem)
    (π : Layout) :
    memEvalExpr (.arrNew se) ρ m π = evalExpr (.arrNew se) ρ := by
  simp only [memEvalExpr, evalExpr]

/-- `s64diff` agreement: both sides evaluate the offsets the same way,
    so the bit-exact difference agrees (N4d-iv-b1). -/
theorem memEvalExpr_s64diff_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.s64diff a b) ρ m π = evalExpr (.s64diff a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `ult` agreement: both sides compare the same words
    (N4d-iv-b1; mirrors `memEvalExpr_usub_agree`). -/
theorem memEvalExpr_ult_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.ult a b) ρ m π = evalExpr (.ult a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `uadd` agreement: both sides add the same words
    (N4d-iv-b1; mirrors `memEvalExpr_usub_agree`). -/
theorem memEvalExpr_uadd_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.uadd a b) ρ m π = evalExpr (.uadd a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `vgrowNew` agreement: the capacity expression agrees, and
    `vecNew` runs purely on both sides (no memory interaction;
    N4d-iv-b1). -/
theorem memEvalExpr_vgrowNew_agree (ce : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr ce ρ m π = evalExpr ce ρ) :
    memEvalExpr (.vgrowNew ce) ρ m π = evalExpr (.vgrowNew ce) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `vgrowSetLen` agreement: the rebuild is pure on both sides (same
    buffer and capacity, length from the agreed subexpression;
    N4d-iv-b2). -/
theorem memEvalExpr_vgrowSetLen_agree (s : String) (e : CExpr) (ρ : Env)
    (m : Mem) (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.vgrowSetLen s e) ρ m π =
      evalExpr (.vgrowSetLen s e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `u64ofI64` agreement: the retag is pure on both sides (N4d-iv-b2). -/
theorem memEvalExpr_u64ofI64_agree (e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (h : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.u64ofI64 e) ρ m π = evalExpr (.u64ofI64 e) ρ := by
  simp only [memEvalExpr, evalExpr, h]
  rfl

/-- `une` agreement: the retag-free comparison is pure on both sides
    (N4d-iv-b2: the emplace `len ≠ cap` guard). -/
theorem memEvalExpr_une_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.une a b) ρ m π = evalExpr (.une a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `une` on two node capabilities in `Mem` space (L3a: the
    list-chase `cur != nullptr` guard — value-level, never a
    dereference). -/
theorem memEvalExpr_une_ptrVal (a b : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (x y : Option Addr)
    (h₁ : memEvalExpr a ρ m π = .ok (.ptrVal x))
    (h₂ : memEvalExpr b ρ m π = .ok (.ptrVal y)) :
    memEvalExpr (.une a b) ρ m π = .ok (.b (x != y)) := by
  simp only [memEvalExpr, h₁, h₂]

/-- `ueq` on two node capabilities in `Mem` space (L3a). -/
theorem memEvalExpr_ueq_ptrVal (a b : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (x y : Option Addr)
    (h₁ : memEvalExpr a ρ m π = .ok (.ptrVal x))
    (h₂ : memEvalExpr b ρ m π = .ok (.ptrVal y)) :
    memEvalExpr (.ueq a b) ρ m π = .ok (.b (x == y)) := by
  simp only [memEvalExpr, h₁, h₂]

/-- `ueq` agreement: both sides compare the same words
    (N7c: the const-iterator `operator==`). -/
theorem memEvalExpr_ueq_agree (a b : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (ha : memEvalExpr a ρ m π = evalExpr a ρ)
    (hb : memEvalExpr b ρ m π = evalExpr b ρ) :
    memEvalExpr (.ueq a b) ρ m π = evalExpr (.ueq a b) ρ := by
  simp only [memEvalExpr, evalExpr, ha, hb]
  rfl

/-- `tif` agreement on a true condition: both sides take the
    then-branch. -/
theorem memEvalExpr_tif_true (c t e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (hc : memEvalExpr c ρ m π = evalExpr c ρ)
    (hvc : evalExpr c ρ = .ok (.b true))
    (ht : memEvalExpr t ρ m π = evalExpr t ρ) :
    memEvalExpr (.tif c t e) ρ m π = evalExpr (.tif c t e) ρ := by
  simp only [memEvalExpr, evalExpr, hc, hvc, ht,
    evalExpr_tif_true c t e ρ hvc]

/-- `tif` agreement on a false condition: both sides take the
    else-branch. -/
theorem memEvalExpr_tif_false (c t e : CExpr) (ρ : Env) (m : Mem)
    (π : Layout)
    (hc : memEvalExpr c ρ m π = evalExpr c ρ)
    (hvc : evalExpr c ρ = .ok (.b false))
    (he : memEvalExpr e ρ m π = evalExpr e ρ) :
    memEvalExpr (.tif c t e) ρ m π = evalExpr (.tif c t e) ρ := by
  simp only [memEvalExpr, evalExpr, hc, hvc, he,
    evalExpr_tif_false c t e ρ hvc]

/-- `vgrowLen` agreement: the length header word in memory matches the
    triple length, so both sides report the same `u64` word
    (N4d-iv-b1; mirrors `memEvalExpr_stdVecLen_hit`). -/
theorem memEvalExpr_vgrowLen_hit (s : String) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hmem : memLoad m a t 0 = .ok (BitVec.ofNat 32 len)) :
    memEvalExpr (.vgrowLen s) ρ m π = evalExpr (.vgrowLen s) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hs, hmem, beq_self_eq_true,
    ↓reduceIte]

/-- `vgrowCap` agreement: the capacity header word in memory matches
    the triple capacity (N4d-iv-b1). -/
theorem memEvalExpr_vgrowCap_hit (s : String) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hmem : memLoad m a t 1 = .ok (BitVec.ofNat 32 cap)) :
    memEvalExpr (.vgrowCap s) ρ m π = evalExpr (.vgrowCap s) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hs, hmem, beq_self_eq_true,
    ↓reduceIte]

/-- `vgrowAt` agreement on an in-bounds offset: the stored word in
    memory matches the buffer word, so both sides deliver it
    (N4d-iv-b1; the two-word header shifts memory offsets by two). -/
theorem memEvalExpr_vgrowAt_hit (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (i : BitVec 64) (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hlive : b.freed = false)
    (hmem : memLoad m a t (i.toNat + 2) = .ok x)
    (hval : b.val[i.toNat]? = some x)
    (hlt : i.toNat < len) :
    memEvalExpr (.vgrowAt s ie) ρ m π = evalExpr (.vgrowAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    hlive, hlt, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

/-- `vgrowAt` agreement past the length: the slot is live storage but
    uninitialized, so both sides fail `OOB`. -/
theorem memEvalExpr_vgrowAt_oob_len (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (i : BitVec 64) (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hlive : b.freed = false)
    (hmem : memLoad m a t (i.toNat + 2) = .ok x)
    (hval : b.val[i.toNat]? = some x)
    (hlt : ¬ i.toNat < len) :
    memEvalExpr (.vgrowAt s ie) ρ m π = evalExpr (.vgrowAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    hlive, hlt, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

/-- `vgrowAt` agreement past the storage words: both sides fail `OOB`. -/
theorem memEvalExpr_vgrowAt_oob_miss (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (i : BitVec 64) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hlive : b.freed = false)
    (hmem : memLoad m a t (i.toNat + 2) = .error .OOB)
    (hval : b.val[i.toNat]? = none) :
    memEvalExpr (.vgrowAt s ie) ρ m π = evalExpr (.vgrowAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hval,
    hlive, Bool.false_eq_true, if_false]

/-- `vgrowAt` agreement on a consumed buffer: the dead block loads
    `AssertFail`, matching the value-side use-after-free. -/
theorem memEvalExpr_vgrowAt_freed (s : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (b : Vec32) (len cap : Nat)
    (i : BitVec 64) (a : Addr) (t : Nat)
    (hlay : layoutLookup π s = some (a, t))
    (hs : envLookup ρ s = some (.stdVecOwned b len cap))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hfree : b.freed = true)
    (hmem : memLoad m a t (i.toNat + 2) = .error .AssertFail) :
    memEvalExpr (.vgrowAt s ie) ρ m π = evalExpr (.vgrowAt s ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, hs, hmem, hfree,
    ↓reduceIte]

/-- `vget` agreement under consistency (the `vec_alloc` loop shape):
    same tag/liveness discipline as `idx`, cross-checked against
    `vecGet` on the value side. -/
theorem memEvalExpr_vget_hit (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (v : Vec32) (i : BitVec 32)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.vecVal v))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u32 i))
    (hmem : memLoad m a t i.toNat = .ok x)
    (hval : vecGet v i.toNat = .ok x) :
    memEvalExpr (.vget arr ie) ρ m π = evalExpr (.vget arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- 64-bit `vget` agreement under consistency (the `vec_alloc_u64` loop
    shape): same tag/liveness discipline over the 64-bit map,
    cross-checked against `vecGet64`. -/
theorem memEvalExpr_vget64_hit (arr : String) (ie : CExpr) (ρ : Env)
    (m : Mem) (π : Layout) (v : Vec64) (i : BitVec 64)
    (x : BitVec 64) (a : Addr) (t : Nat)
    (hlay : layoutLookup π arr = some (a, t))
    (harr : envLookup ρ arr = some (.vecVal64 v))
    (hie : memEvalExpr ie ρ m π = evalExpr ie ρ)
    (hieval : evalExpr ie ρ = .ok (.u64 i))
    (hmem : memLoad64 m a t i.toNat = .ok x)
    (hval : vecGet64 v i.toNat = .ok x) :
    memEvalExpr (.vget arr ie) ρ m π = evalExpr (.vget arr ie) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, hie, hieval, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]

/-- `boxGet` agreement under consistency (the `box_through` shape):
    the layout pin resolves, the tag matches, the block is live, and
    the single memory word equals the box value — so the cross-check
    succeeds and both sides read the same word. -/
theorem memEvalExpr_boxGet_hit (b : String) (ρ : Env)
    (m : Mem) (π : Layout) (v : Box32)
    (x : BitVec 32) (a : Addr) (t : Nat)
    (hlay : layoutLookup π b = some (a, t))
    (harr : envLookup ρ b = some (.boxVal v))
    (hmem : memLoad m a t 0 = .ok x)
    (hval : boxGet v = .ok x) :
    memEvalExpr (.boxGet b) ρ m π = evalExpr (.boxGet b) ρ := by
  simp only [memEvalExpr, evalExpr, hlay, harr, hmem, hval,
    beq_self_eq_true, ↓reduceIte]


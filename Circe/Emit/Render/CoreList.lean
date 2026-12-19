/-
Circe.Emit.Render.CoreList — Lean file-text rendering, scalar/core/list/BST rendering.

Split from `Circe.Emit.Render` (line budget); `Circe.Emit.Render`
re-exports this part. Pure string functions, no imports.
-/
import Circe.Emit.Render.Header

/-- Render the `add` forward definition (`add_fwd`). -/
def emitAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 a b\n"

/-- Render the `incr` forward definition (`incr_fwd`), with the
    caller-side rewrite in the doc comment. -/
def emitIncrText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`*p = *p + 1`, functionalized).\n"
  ++ s!"    Caller rewrite: `incr(&y)` becomes `y ← {name}_fwd y`. -/\n"
  ++ s!"def {name}_fwd (p : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedIncrI32 p\n"

/-- Render the `reborrow` forward definition (`reborrow_fwd`), with
    the caller-side rewrite in the doc comment: two sequential
    checked adds (`*x += 1`, then `*x += 2`), fail-fast. -/
def emitReborrowText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`*x += 1`, then `*x += 2` through sequential reborrows, functionalized).\n"
  ++ s!"    Caller rewrite: `reborrow(&y)` becomes `y ← {name}_fwd y`. -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match checkedAddI32 x 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok t => checkedAddI32 t 2\n"

/-- Render the `reborrow34` forward definition (`reborrow34_fwd`),
    same shape as `reborrow` with the `3`/`4` consts. -/
def emitReborrow34Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`*x += 3`, then `*x += 4` through sequential reborrows, functionalized).\n"
  ++ s!"    Caller rewrite: `reborrow34(&y)` becomes `y ← {name}_fwd y`. -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match checkedAddI32 x 3 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok t => checkedAddI32 t 4\n"

/-- Render the `wr_pair` forward definition (`wr_pair_fwd`), with the
    caller-side rewrite in the doc comment: two disjoint checked adds
    (`*p += 1`, `*q += 2`), fail-fast first-add-first. The pair is
    tag-erased to `(BitVec 32 × BitVec 32)` (the `IPair` structVal
    with tags dropped, like every rendered forward). -/
def emitWrPairText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`*p += 1`, `*q += 2` over two disjoint cells, functionalized).\n"
  ++ s!"    Caller rewrite: `(p, q) ← {name}_fwd p q`, writing both words back. -/\n"
  ++ s!"def {name}_fwd (p q : BitVec 32) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1, checkedAddI32 q 2 with\n"
  ++ "  | .ok a, .ok b => .ok (a, b)\n"
  ++ "  | .error e, _ => .error e\n"
  ++ "  | _, .error e => .error e\n"

/-- Render the `cond_pair` forward definition (`cond_pair_fwd`):
    branch-masked first add plus the unconditional second add
    (body order: branch first). Tag-erased pair as in G2. -/
def emitCondPairText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`*p += 1` under `c`, `*q += 2` always, over two disjoint cells, functionalized).\n"
  ++ s!"    Caller rewrite: `(a, b) ← {name}_fwd p q c`, writing both words back. -/\n"
  ++ s!"def {name}_fwd (p q : BitVec 32) (c : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      match checkedAddI32 q 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (a, b)\n"
  ++ "  | false =>\n"
  ++ "    match checkedAddI32 q 2 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b => .ok (p, b)\n"

/-- Render the `alias_cond` open-contract spec (`{name}_spec`): no
    pure `(p,q,c)` translation is sound (G2 — the `q` re-read
    observes `p`'s write), so the caller supplies `aliased` (`true`
    when both params address one cell). Taken-branch under
    aliasing runs the second addition on the stored value and the
    second store wins, so both words read back the `q` result; the
    masked leg reads the shared cell (`p`) under aliasing, so both
    words read back that result too. -/
def emitAliasCondText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Open-contract spec of `{name}` (`if (c) *p += 1; *q += 2` over caller-aliased cells).\n"
  ++ s!"    Caller supplies `aliased`; caller rewrite writes both words back. -/\n"
  ++ s!"def {name}_spec (p q : BitVec 32) (c aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      let q' := if aliased then a else q\n"
  ++ "      match checkedAddI32 q' 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (a, b))\n"
  ++ "  | false =>\n"
  ++ "    let q' := if aliased then p else q\n"
  ++ "    match checkedAddI32 q' 2 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b => .ok (if aliased then (b, b) else (p, b))\n"

/-- Render the `alias_cond2` open-contract spec (two conditional
    writers through a may-alias pair). -/
def emitAliasCond2Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Open-contract spec of `{name}` (`if (c) *p += 1; if (d) *q += 2` over caller-aliased cells).\n"
  ++ s!"    Caller supplies `aliased`; caller rewrite writes both words back. -/\n"
  ++ s!"def {name}_spec (p q : BitVec 32) (c d aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match c with\n"
  ++ "  | true =>\n"
  ++ "    match checkedAddI32 p 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok a =>\n"
  ++ "      let qb := if aliased then a else q\n"
  ++ "      match d with\n"
  ++ "      | true =>\n"
  ++ "        match checkedAddI32 qb 2 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok b => .ok (if aliased then (b, b) else (a, b))\n"
  ++ "      | false => .ok (if aliased then (a, a) else (a, q))\n"
  ++ "  | false =>\n"
  ++ "    let qa := if aliased then p else q\n"
  ++ "    match d with\n"
  ++ "    | true =>\n"
  ++ "      match checkedAddI32 qa 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (p, b))\n"
  ++ "    | false => .ok (if aliased then (p, p) else (p, q))\n"

/-- Render the `alias_both` open-contract spec (two unconditional
    writers through a may-alias pair). -/
def emitAliasBothText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Open-contract spec of `{name}` (`*p += 1; *q += 2` over caller-aliased cells).\n"
  ++ s!"    Caller supplies `aliased`; caller rewrite writes both words back. -/\n"
  ++ s!"def {name}_spec (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok a =>\n"
  ++ "      let qb := if aliased then a else q\n"
  ++ "      match checkedAddI32 qb 2 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok b => .ok (if aliased then (b, b) else (a, b))\n"

/-- Render the `alias_observe` open-contract spec (write-
    then-observe through a may-alias pair; the return
    observes the store exactly under aliasing). -/
def emitAliasObserveText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Open-contract spec of `{name}` (`*p += 1; return *q;` over caller-aliased cells).\n"
  ++ s!"    Caller supplies `aliased`; answers `(p', ret)` with `ret` the observed `q` word. -/\n"
  ++ s!"def {name}_spec (p q : BitVec 32) (aliased : Bool) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  match checkedAddI32 p 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok a => .ok (a, if aliased then a else q)\n"

/-- Render the default-argument delegation forward
    (Step 5.4): direct delegation to the add body with the
    materialized constant. -/
def emitDelegateConstText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates with a materialized default constant). -/\n"
  ++ s!"def {name}_fwd (a : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 a 1\n"

/-- Render the `add64` forward definition (`add64_fwd`, S3b). -/
def emitAdd64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  checkedAddI64 a b\n"

/-- Render the `addu64` forward definition (`addu64_fwd`, S3b:
    wrapping unsigned addition, never fails). -/
def emitAddu64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (wrapping `u64` addition). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  .ok (a + b)\n"

/-- Render the `neg` forward definition (`neg_fwd`, N6a: signed-32
    negation, `INT_MIN` overflows). -/
def emitNegText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: value in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedNegI32 x\n"

/-- Render the `sdiv` forward definition (`sdiv_fwd`, N6a: signed-32
    division, `DivZero` + `INT_MIN / -1` overflow). -/
def emitSdivText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedDivI32 a b\n"

/-- Render the `srem` forward definition (`srem_fwd`: signed-32
    remainder, `DivZero` + `INT_MIN % -1` overflow). -/
def emitSremText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedRemI32 a b\n"

/-- Render the `gcd` forward definition (`gcd_fwd`: tail-recursive
    signed gcd at the default fuel). -/
def emitGcdText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Gcd\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed gcd by remainder (tail recursion). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  gcdFwd a b\n"

/-- Render the `add_i8` forward definition (`add_i8_fwd`:
    checked `i32` add of sign-extended inputs, wrapped to `s8`). -/
def emitAddI8Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  (checkedAddI32 a b).map wrapI8\n"

/-- Render the `xor_u32` forward (`xor_u32_fwd`, K1: total `u32` xor). -/
def emitXorU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a ^^^ b)\n"

/-- Render the `and_u32` forward (`and_u32_fwd`, K1: total `u32` and). -/
def emitAndU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a &&& b)\n"

/-- Render the `or_u32` forward (`or_u32_fwd`, K1: total `u32` or). -/
def emitOrU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (a ||| b)\n"

/-- Render the `shl_u32` forward (`shl_u32_fwd`, K1: left shift,
    `OOB` on amounts ≥ 32). -/
def emitShlU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedShiftU32 a b (· <<< ·)\n"

/-- Render the `shr_u32` forward (`shr_u32_fwd`, K1: right shift,
    `OOB` on amounts ≥ 32). -/
def emitShrU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}`: values in, value out (no memory). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedShiftU32 a b (· >>> ·)\n"

/-- Render the `xor_n` forward (`xor_n_fwd`, K2: bounded buffer xor —
    the first buffer-result shape: tag-erased to a word list, `OOB`
    when `n` exceeds any buffer, mirroring `xorNFwd`). -/
def emitXorNText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.XorBuf\n\n"
  ++ s!"/-- Pure translation of `{name}`: buffers in, xored buffer out. -/\n"
  ++ s!"def {name}_fwd (o a b : List (BitVec 32)) (n : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  if n.toNat ≤ o.length ∧ n.toNat ≤ a.length ∧ n.toNat ≤ b.length then\n"
  ++ "    .ok (xorNList o a b n.toNat)\n"
  ++ "  else .error .OOB\n"

/-- Render the `scale` forward definition (`scale_fwd`): in-place
    prefix scaling. -/
def emitScaleText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Scale\n\n"
  ++ s!"/-- Pure translation of `{name}`: buffer in, scaled buffer out. -/\n"
  ++ s!"def {name}_fwd (o : List (BitVec 32)) (f : BitVec 32) (n : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  if n.toNat ≤ o.length then\n"
  ++ "    .ok (scaleList o f n.toNat)\n"
  ++ "  else .error .OOB\n"

/-- Render the ChaCha20 block forward definition (`chacha20_block_fwd`:
    second buffer-result shape after K2: 16-word state in, blocked
    state out, tag-erased). -/
def emitChachaBlockText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Block\n\n"
  ++ s!"/-- Pure translation of `{name}`: 16-word state in, blocked state out. -/\n"
  ++ s!"def {name}_fwd (s : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  if 16 ≤ s.length then\n"
  ++ "    .ok (addBackList s (chachaRounds 10 s) 16)\n"
  ++ "  else .error .OOB\n"

/-- Render the SHA-256 compress forward definition (`sha256_compress_fwd`:
    third buffer-result shape after K2/K4: 24-word state in (8 state +
    16 block), compressed state out, tag-erased). -/
def emitSha256CompressText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Sha\n\n"
  ++ s!"/-- Pure translation of `{name}`: 24-word state in, compressed state out. -/\n"
  ++ s!"def {name}_fwd (s : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  if 24 ≤ s.length then\n"
  ++ "    .ok (sha256CompressFwd s)\n"
  ++ "  else .error .OOB\n"

/-- Render the ChaCha20 stream forward definition
    (`chacha20_encrypt_fwd`: key/counter/nonce/message in, encrypted
    message out over the word count, tag-erased). -/
def emitChacha20EncryptText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Crypto.Stream\n\n"
  ++ s!"/-- Pure translation of `{name}`: key/counter/nonce/message in, encrypted message out. -/\n"
  ++ s!"def {name}_fwd (key : List (BitVec 32)) (counter : BitVec 32)\n"
  ++ "  (nonce msg : List (BitVec 32)) (nwords : Nat) : Result (List (BitVec 32)) :=\n"
  ++ "  chacha20EncryptList key counter nonce msg nwords 0 0\n"

/-- Render the `choose` forward definition (`choose_fwd`). -/
def emitChooseFwdText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (borrow-return): forward selection. -/\n"
  ++ s!"def {name}_fwd (b : Bool) (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (if b then x else y)\n"

/-- Render the `choose` backward definition (`choose_back`): file-local,
    concatenated after the forward text (no import of its own). -/
def emitChooseBackText (name : String) : String :=
  s!"/-- Backward propagation for `{name}`: the updated return value flows back to the selected input; the other input is unchanged. -/\n"
  ++ s!"def {name}_back (b : Bool) (x y ret : BitVec 32) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  .ok (if b then (ret, y) else (x, ret))\n"

/-- Render the `sum_array` forward definition (`sum_fwd`): the length
    hypothesis travels in the type (`BoundedList`), so the loop bound is
    structural and the body is the verified `prefixSumU32` fold. -/
def emitSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumFwd\n\n"
  ++ "/-- Pure translation of `" ++ name ++ "` (bounded `u32` accumulation, wrapping). -/\n"
  ++ "def " ++ name ++ "_fwd {n : Nat} (a : BoundedList (BitVec 32) n) : Result (BitVec 32) :=\n"
  ++ "  .ok (prefixSumU32 a.val a.val.length)\n"

/-- Render the `sum_two` forward definition (`sum_two_fwd`): two
    reader lists in, pairwise wrapping sum out; `OOB` past either
    array (the verified `pairSum` fold). -/
def emitSumTwoText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumTwo\n\n"
  ++ s!"/-- Pure translation of `{name}` (two-reader bounded `u32` accumulation, wrapping). -/\n"
  ++ s!"def {name}_fwd (a b : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length ∧ n.toNat ≤ b.length then\n"
  ++ "    .ok (pairSum a b n.toNat)\n"
  ++ "  else .error .OOB\n"

/-- Render the `switch_calc` forward definition (`switch_calc_fwd`). -/
def emitSwitchCalcText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SwitchCalc\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed switch, computed cases. -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (switchCalcFwd x)\n"

/-- Render the `switch_fall` forward definition (`switch_fall_fwd`). -/
def emitSwitchFallText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SwitchFall\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed switch, fallthrough case. -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (switchFallFwd x)\n"

/-- Render the `struct_triple` forward definition (`struct_triple_fwd`). -/
def emitTripleSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.StructTriple\n\n"
  ++ s!"/-- Pure translation of `{name}`: three-field struct sum (checked field adds). -/\n"
  ++ s!"def {name}_fwd (x y z : BitVec 32) : Result Value :=\n"
  ++ "  tripleSumFwd x y z\n"

/-- Render the `twice_sum` forward definition (`twice_sum_fwd`):
    the double checked field sum via `twiceSumFwd` (cf.
    `evalProgFunc_twiceSum`). -/
def emitTwiceSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.TwiceSum\n\n"
  ++ s!"/-- Pure translation of `{name}`: `p.sum() + p.sum()` (double checked field sum). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 32) : Result Value :=\n"
  ++ "  twiceSumFwd x y\n"

/-- Render the `sum_break` forward definition (`sum_break_fwd`):
    the verified `sumBreakList` fold behind the length guard. -/
def emitSumBreakText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumBreak\n\n"
  ++ s!"/-- Pure translation of `{name}`: bounded `u32` prefix sum stopping at the first zero (wrapping). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length then\n"
  ++ "    .ok (sumBreakList a n.toNat)\n"
  ++ "  else .error .OOB\n"

/-- Render the `sum_continue` forward definition (`sum_continue_fwd`):
    the verified `sumSkipList` fold behind the length guard. -/
def emitSumContinueText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumContinue\n\n"
  ++ s!"/-- Pure translation of `{name}`: bounded `u32` prefix sum skipping zeros (wrapping). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if n.toNat ≤ a.length then\n"
  ++ "    .ok (sumSkipList a n.toNat)\n"
  ++ "  else .error .OOB\n"

/-- Render the `find_first` forward definition (`find_first_fwd`):
    the verified `findFirstIdx` scan behind the reachability
    guard. -/
def emitFindFirstText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.FindFirst\n\n"
  ++ s!"/-- Pure translation of `{name}`: index of the first nonzero element among the first `n`, or `n` when none. -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=\n"
  ++ "  let k := findFirstIdx a n.toNat 0\n"
  ++ "  if k < a.length ∨ n.toNat ≤ a.length then\n"
  ++ "    .ok (.u32 (BitVec.ofNat 32 k))\n"
  ++ "  else .error .OOB\n"

/-- Render the `sum_do` forward definition (`sum_do_fwd`): the
    unconditional first read makes the empty buffer `OOB` at
    every bound. -/
def emitSumDoText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumDo\n\n"
  ++ s!"/-- Pure translation of `{name}`: sum of the first `max n 1` elements (the do-while body runs once unconditionally). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 32) : Result Value :=\n"
  ++ "  if a.isEmpty then .error .OOB\n"
  ++ "  else if n.toNat ≤ a.length then\n"
  ++ "    .ok (.u32 (prefixSumU32 a (max n.toNat 1)))\n"
  ++ "  else .error .OOB\n"

/-- Render the `clamp` forward definition (`clamp_fwd`). -/
def emitClampText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Clamp\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed clamp into `[lo, hi]`. -/\n"
  ++ s!"def {name}_fwd (x lo hi : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (clampFwd x lo hi)\n"

/-- Render the `abs_i32` forward definition (`abs_i32_fwd`). -/
def emitAbsText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Abs\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed absolute value (`INT_MIN` overflows-checked). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  absFwd x\n"

/-- Render the `max` forward definition (`max_fwd`). -/
def emitMaxText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Max\n\n"
  ++ s!"/-- Pure translation of `{name}`: signed maximum of two `i32` values. -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (maxFwd a b)\n"

/-- Render the `count_eq` forward definition (`count_eq_fwd`): the
    length hypothesis travels in the type (`BoundedList`), needle
    alongside; the body is the verified `countEqList` fold. -/
def emitCountEqText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CountEq\n\n"
  ++ s!"/-- Pure translation of `{name}` (bounded `u32` needle count). -/\n"
  ++ "def " ++ name ++ "_fwd {n : Nat} (a : BoundedList (BitVec 32) n) (needle : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (countEqList a.val needle a.val.length)\n"

/-- Render the `vec_alloc` forward definition (`vec_alloc_fwd`): the
    length comes in as a word, so the body is the verified
    `vecFillSumU32` fold over `n.toNat`. -/
def emitVecText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ "/-- Pure translation of `" ++ name ++ "` (uniquely-owned `u32` heap block: allocate, fill with indices, sum, free). -/\n"
  ++ "def " ++ name ++ "_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecFillSumU32 n.toNat\n"

/-- Render the `vec_copy_sum` forward definition (M1a): two live `u32`
    blocks, but the copy is value-invisible, so the body is the same
    verified `vecFillSumU32` fold over `n.toNat`. -/
def emitVec2Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ "/-- Pure translation of `" ++ name ++ "` (two live `u32` heap blocks: allocate two, fill `a` with indices, copy `a` into `b`, sum `b`, free both). -/\n"
  ++ "def " ++ name ++ "_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecFillSumU32 n.toNat\n"

/-- Render the `vec_alloc_u64` forward definition (M1b): the
    monomorphized `u64` mirror of `vec_alloc` — the verified
    `vecFillSumU64` fold over `n.toNat`. -/
def emitVec64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ "/-- Pure translation of `" ++ name ++ "` (uniquely-owned `u64` heap block: allocate, fill with indices, sum, free). -/\n"
  ++ "def " ++ name ++ "_fwd (n : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  vecFillSumU64 n.toNat\n"

/-- Render the `vec_realloc` forward definition (M1c): a uniquely-owned
    `u32` heap block grown by `realloc` — the verified
    `vecReallocFillSumU32` fold over `n.toNat` (fill `[0,n)`, resize to
    `2*n` preserving the prefix, fill `[n,2*n)`, sum, free). -/
def emitVecReallocText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecFwd\n\n"
  ++ "/-- Pure translation of `" ++ name ++ "` (uniquely-owned `u32` heap block grown by `realloc`: allocate, fill with indices, resize to `2*n`, fill the extension, sum, free). -/\n"
  ++ "def " ++ name ++ "_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  vecReallocFillSumU32 n.toNat\n"

/-- Render the `add_caller` forward definition: two sequential DAG calls
    into `add_fwd`. The file stays self-contained (only `Circe.Base` is
    imported — cross-file imports need oleans, which plain `out/` sources
    lack): the leaf body `checkedAddI32` is inlined, and
    `addCallerFwd_as_calls` certifies this is literally two `add_fwd`
    calls sequenced. -/
def emitAddCallerText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (DAG calls into `add_fwd`, twice;\n"
  ++ "    leaf body `checkedAddI32` inlined, see `addCallerFwd_as_calls`). -/\n"
  ++ s!"def {name}_fwd (x y z : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 x y\n"
  ++ "     checkedAddI32 t z\n"

/-- Render the `sum_caller` forward definition: direct delegation to the
    `sum_array` body (same `Base` op, see `sumCallerFwd_is_call`). -/
def emitSumCallerText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.SumFwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to `sum_array_fwd`). -/\n"
  ++ "def " ++ name ++ "_fwd {n : Nat} (a : BoundedList (BitVec 32) n) : Result (BitVec 32) :=\n"
  ++ "  .ok (prefixSumU32 a.val a.val.length)\n"

/-- Render the `add3` overload-leaf forward definition: two sequential
    checked adds (leaf body `checkedAddI32` inlined twice, see
    `add3Fwd_ok/err`). -/
def emitAdd3Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (3-`i32` overload leaf: two threaded `nsw` adds). -/\n"
  ++ s!"def {name}_fwd (x y z : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 x y\n"
  ++ "     checkedAddI32 t z\n"

/-- Render the `use_add` entry forward definition: direct delegation to
    the resolved overload leaf body (`checkedAddI32`, see
    `useAddFwd_is_call`). -/
def emitUseAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_Z3addii` overload body). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"

/-- Render the `use_ns_add` entry forward definition: direct delegation
    to the namespaced leaf body (see `useNsAddFwd_is_call`). -/
def emitUseNsAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_ZN2ns3addEii` namespaced body). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"

/-- Render the `use_tadd32` entry forward definition: direct delegation
    to the 32-bit instantiation body (see `useTadd32Fwd_is_call`). -/
def emitUseTadd32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_Z4taddIiET_S0_S0_` instantiation body). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  checkedAddI32 x y\n"

/-- Render the `use_tadd64` entry forward definition: direct delegation
    to the 64-bit instantiation body (see `useTadd64Fwd_is_call`). -/
def emitUseTadd64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_Z4taddIlET_S0_S0_` instantiation body). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  checkedAddI64 x y\n"

/-- Render the `_S_ref` leaf forward definition: the word at `u64`
    index `n` of the word list, `OOB` off the end (the tag-erased
    `arrayRefFwd`). -/
def emitArrayRefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (unchecked `u64` index into the 4-word `i32` array). -/\n"
  ++ s!"def {name}_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `bag_ref` forward definition: the word at `u64`
    index `n` of the erased three-word array, `OOB` off the end
    (the tag-erased `bagRefFwd`). -/
def emitBagRefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (unchecked `u64` index into the 3-word struct array field). -/\n"
  ++ s!"def {name}_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `cursor_sum` forward definition (Step 4.3):
    the checked prefix fold (`OOB` past the end, add
    overflow propagates). -/
def emitCursorSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorSum\n\n"
  ++ s!"/-- Pure translation of `{name}` (pointer-cursor loop sum). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=\n"
  ++ "  cursorSumFwd l n\n"

/-- Render the `cursor_fill` forward definition (Step 4.4):
    the checked prefix fill (`OOB` past the end). -/
def emitCursorFillText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorFill\n\n"
  ++ s!"/-- Pure translation of `{name}` (mutating pointer-cursor loop fill). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) (v : BitVec 32) : Result Value :=\n"
  ++ "  cursorFillFwd l n v\n"

/-- Render the `arr_pt0_x` forward definition: word `0` of
    the erased eight-word array (Step 3.7). -/
def emitArrPt0XText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (field `x` of element `0` over the flattened 8-word struct array). -/\n"
  ++ s!"def {name}_fwd (t : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match t[0]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `cursor_deref` forward definition (Step 4.1):
    the checked `idxi` read at the sign-preserving offset
    (`OOB` off the end). -/
def emitCursorDerefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.CursorDeref\n\n"
  ++ s!"/-- Pure translation of `{name}` (interior-pointer dereference; `OOB` off the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (k : BitVec 64) : Result Value :=\n"
  ++ "  cursorDerefFwd l k\n"

/-- Render the `operator[]` entry forward definition: the same read
    (the call edge is fused, so the rendering is the leaf rendering
    by definition, cf. `arrayAtFwd_is_call`). -/
def emitArrayAtText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_S_ref` unchecked-index body). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match a[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `array_sum` entry forward definition: three threaded
    `nsw` adds over the four words (the tag-erased `arraySumFwd`). -/
def emitArraySumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (4 reads through `operator[]`, three threaded `nsw` adds). -/\n"
  ++ s!"def {name}_fwd (a b c d : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  do let t ← checkedAddI32 a b\n"
  ++ "     let u ← checkedAddI32 t c\n"
  ++ "     checkedAddI32 u d\n"

/-- Render the u32 `_S_ref` leaf forward definition: the word at `u64`
    index `n`, `OOB` off the end (the tag-erased `arrayRefU32Fwd`). -/
def emitArrayRefU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (unchecked `u64` index into the 4-word `u32` array). -/\n"
  ++ s!"def {name}_fwd (t : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match t[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the mutating u32 `operator[]` forward definition: the same
    read (the call edge is fused, so the rendering is the leaf
    rendering by definition, cf. `arrayAtU32Fwd_is_call`). -/
def emitArrayAtU32Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the u32 `_S_ref` unchecked-index body). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match a[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `insertion_sort` forward definition: insertion before
    the first strictly greater word (equal words keep their relative
    order, matching the loop which swaps only on strict `>`), folded
    over the array (the tag-erased `insertionSortFwd`). The helpers
    are emitted inline under the entry-name prefix so the file stays
    self-contained (house style: cf. the `arrayAt` inlining above). -/
def emitInsertionSortText (name : String) (n : Nat) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (insertion sort over the {n}-word `u32` array). -/\n"
  ++ s!"def {name}_insert (x : BitVec 32) : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => [x]\n"
  ++ s!"  | y :: ys => if x.ult y then x :: y :: ys else y :: {name}_insert x ys\n"
  ++ s!"def {name}_sort : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => []\n"
  ++ s!"  | x :: xs => {name}_insert x ({name}_sort xs)\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ s!"  .ok ({name}_sort a)\n"

/-- Render an `array_sort_sum`-shaped entry forward definition: sort
    `initDoc`, add the words (wrapping; the tag-erased entry forward).
    Helpers inlined under the entry-name prefix, cf.
    `emitInsertionSortText`. `initDoc`/`addWord` come from the
    validated entry init (call site projects them from the `Func`). -/
def emitArraySortSumText (name initDoc addWord : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (sort `{initDoc}`, {addWord} wrapping adds). -/\n"
  ++ s!"def {name}_insert (x : BitVec 32) : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => [x]\n"
  ++ s!"  | y :: ys => if x.ult y then x :: y :: ys else y :: {name}_insert x ys\n"
  ++ s!"def {name}_sort : List (BitVec 32) → List (BitVec 32)\n"
  ++ "  | [] => []\n"
  ++ s!"  | x :: xs => {name}_insert x ({name}_sort xs)\n"
  ++ s!"def {name}_fwd : Result (BitVec 32) :=\n"
  ++ s!"  .ok ((({name}_sort {initDoc}).foldl (· + ·) 0))\n"

/-- Render the `_M_is_engaged` leaf forward definition: the engaged
    bit of the optional (the tag-erased `optHasFwd`, value tags
    dropped). -/
def emitOptHasText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_engaged` bit load). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Bool :=\n"
  ++ "  o.isSome\n"

/-- Render the `has_value` entry forward definition: the same bit
    (the call edge is fused, cf. `optHasValueFwd_is_call`). -/
def emitOptHasValueText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_M_is_engaged` bit body). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Bool :=\n"
  ++ "  o.isSome\n"

/-- Render the payload `_M_get` leaf forward definition: the payload
    word, `AssertFail` when disengaged (the tag-erased `optGetFwd`). -/
def emitOptGetText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_value` word load; disengaged is `AssertFail`). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the impl `_M_get` entry forward definition: pure
    delegation to the payload body (the dead assert scope is
    dropped). -/
def emitOptImplGetText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the payload `_M_get` word body). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `operator*` entry forward definition: the same word
    (two call edges fused, cf. `optDerefOpFwd_is_call`). -/
def emitOptDerefOpText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused `operator*` → impl → payload word read). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `opt_deref` entry forward definition: the payload word
    on engaged, the `-1` sentinel on disengaged (the tag-erased
    `optDerefFwd`). -/
def emitOptDerefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (guarded deref: word on engaged, `-1` sentinel otherwise). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .ok (-1)\n"

/-- Render the `value()` checked-leaf forward definition: the payload
    word, `AssertFail` when disengaged (the tag-erased
    `optValueOpFwd` — the internal engaged check kept explicit). -/
def emitOptValueOpText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (checked `.value()`: word on engaged, `AssertFail` otherwise). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the throw-helper forward definition: unconditional abort
    (the tag-erased `optThrowFwd`). -/
def emitOptThrowText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (unconditional `abort()`: always `AssertFail`). -/\n"
  ++ s!"def {name}_fwd : Result (BitVec 32) :=\n"
  ++ "  .error .AssertFail\n"

/-- Render the `opt_val_guarded` entry forward definition: the payload
    word on engaged, the `-1` sentinel on disengaged (the tag-erased
    `optValueFwd`, via the checked leaf). -/
def emitOptValueText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (guarded `.value()`: word on engaged, `-1` sentinel otherwise). -/\n"
  ++ s!"def {name}_fwd (o : Option (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match o with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .ok (-1)\n"

/-- Render the `_M_extent` leaf forward definition: the reified
    length as a `u64` word (the tag-erased `spanExtentFwd`). -/
def emitSpanExtentText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_extent_value` word load). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the `size` entry forward definition: the same read (the
    call edge is fused, cf. `spanSizeFwd_is_call`). -/
def emitSpanSizeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `_M_extent` length body). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the `operator[]` leaf forward definition: the word at
    the `u64` index, `OOB` off the end (the tag-erased
    `spanIndexFwd`). -/
def emitSpanIndexText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused `operator[]` word read; `OOB` off the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `span_sum` entry forward definition: the
    checked-add fold over the reified words (the tag-erased
    `spanSumFwd`; the local `go` mirrors `spanFold` arm for arm,
    `nsw` errors short-circuit through the `do`). -/
def emitSpanSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (index-sum over the reified words; `nsw` overflow is loud). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 32) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc x\n"
  ++ "      go xs a\n"

/-- Render the `begin` leaf forward definition: the erased `0`
    offset (the tag-erased `viewBeginFwd`). -/
def emitViewBeginText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_str` load fuses to the erased `0` offset). -/\n"
  ++ s!"def {name}_fwd : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 0\n"

/-- Render the `end` leaf forward definition: the reified length
    as a `u64` word (the tag-erased `viewEndFwd`). -/
def emitViewEndText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_str` / `_M_len` loads + `ptr_stride` fuse to the length offset). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 8)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the `view_sum` entry forward definition: the
    checked-add fold over the reified bytes (the tag-erased
    `viewSumFwd`; the local `go` mirrors `viewFold` arm for arm,
    each byte sign-extended at the head, `nsw` errors
    short-circuit through the `do`). -/
def emitViewSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (range-sum over the reified bytes; `nsw` overflow is loud). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 8)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 8) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc (x.signExtend 32)\n"
  ++ "      go xs a\n"

/-- Render the `string_view::size` leaf forward definition: the
    reified length as a `u64` word (the tag-erased `viewSizeFwd`;
    same value story as `viewEndFwd`, disambiguated by callee). -/
def emitViewSizeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_len` load fuses to the reified length). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 8)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the checked `string_view::at` leaf forward definition:
    the byte at the `u64` index, sign-extended, `OOB` off the end
    (the tag-erased `viewAtFwd`; the guard + throw fuse to the
    loud leg). -/
def emitViewAtText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused guarded read; `OOB` past the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 8)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok (x.signExtend 32)\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `ini_lookup` entry forward definition: the flat
    char state machine over the reified text (the tag-erased
    `iniLookupFwd`; malformed lines abort loud, the first match
    wins, a miss answers `dflt`). -/
def emitIniLookupText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (INI query over the reified bytes: sections, `key=value`, comments; malformed aborts loud). -/\n"
  ++ s!"def {name}_fwd (lt ls lk : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if ls.length != 1 then .error .AssertFail\n"
  ++ "  else if lk.length != 1 then .error .AssertFail\n"
  ++ "  else match ls[0]?, lk[0]? with\n"
  ++ "  | some sec, some want => loop lt sec.toNat want.toNat dflt 0 0 0 0 0 (lt.length + 1)\n"
  ++ "  | _, _ => .error .AssertFail\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 8) → Nat → Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32)\n"
  ++ "  | lt, sec, want, dflt, i, st, cur, hv, kch, 0 => epi st dflt i cur hv kch sec want lt\n"
  ++ "  | lt, sec, want, dflt, i, st, cur, hv, kch, fuel + 1 =>\n"
  ++ "    match lt[i]? with\n"
  ++ "    | none => epi st dflt i cur hv kch sec want lt\n"
  ++ "    | some b =>\n"
  ++ "      if st == 0 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 35 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "        else if b.toNat == 59 then loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "        else if b.toNat == 91 then loop lt sec want dflt (i + 1) 2 cur hv kch fuel\n"
  ++ "        else loop lt sec want dflt (i + 1) 6 cur hv b.toNat fuel\n"
  ++ "      else if st == 1 then\n"
  ++ "        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else loop lt sec want dflt (i + 1) 1 cur hv kch fuel\n"
  ++ "      else if st == 2 then\n"
  ++ "        if b.toNat == 10 then .error .AssertFail\n"
  ++ "        else loop lt sec want dflt (i + 1) 3 b.toNat hv kch fuel\n"
  ++ "      else if st == 3 then\n"
  ++ "        if b.toNat == 93 then loop lt sec want dflt (i + 1) 5 cur 1 kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 6 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 6 cur hv kch fuel\n"
  ++ "        else if b.toNat == 61 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 7 then\n"
  ++ "        if b.toNat == 32 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 7 cur hv kch fuel\n"
  ++ "        else if b.toNat == 48 then digit hv cur sec kch want 0 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 49 then digit hv cur sec kch want 1 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 50 then digit hv cur sec kch want 2 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 51 then digit hv cur sec kch want 3 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 52 then digit hv cur sec kch want 4 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 53 then digit hv cur sec kch want 5 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 54 then digit hv cur sec kch want 6 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 55 then digit hv cur sec kch want 7 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 56 then digit hv cur sec kch want 8 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else if b.toNat == 57 then digit hv cur sec kch want 9 (loop lt sec want dflt (i + 1) 5 cur hv kch fuel)\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else if st == 5 then\n"
  ++ "        if b.toNat == 10 then loop lt sec want dflt (i + 1) 0 cur hv kch fuel\n"
  ++ "        else if b.toNat == 32 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else if b.toNat == 9 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else if b.toNat == 13 then loop lt sec want dflt (i + 1) 5 cur hv kch fuel\n"
  ++ "        else .error .AssertFail\n"
  ++ "      else .error .AssertFail\n"
  ++ "  epi : Nat → BitVec 32 → Nat → Nat → Nat → Nat → Nat → Nat → List (BitVec 8) → Result (BitVec 32)\n"
  ++ "  | st, dflt, _, _, _, _, _, _, _ =>\n"
  ++ "    if st == 2 then .error .AssertFail\n"
  ++ "    else if st == 3 then .error .AssertFail\n"
  ++ "    else if st == 6 then .error .AssertFail\n"
  ++ "    else if st == 7 then .error .AssertFail\n"
  ++ "    else .ok dflt\n"
  ++ "  digit : Nat → Nat → Nat → Nat → Nat → Nat → Result (BitVec 32) → Result (BitVec 32)\n"
  ++ "  | hv, cur, sec, kch, want, d, k5 =>\n"
  ++ "    if hv == 1 then\n"
  ++ "      if cur == sec then\n"
  ++ "        if kch == want then .ok (BitVec.ofNat 32 d)\n"
  ++ "        else k5\n"
  ++ "      else k5\n"
  ++ "    else k5\n"

/-- Render the `ini_lookup_or` wrapper forward definition: try `k1`
    with the miss sentinel; on a hit answer it, otherwise retry with
    `k2` and the real default (the tag-erased `iniLookupOrFwd`). -/
def emitIniLookupOrText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.IniLookup.Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (try `k1` with the miss sentinel; on a hit answer it, else retry with `k2`). -/\n"
  ++ s!"def {name}_fwd (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match iniLookupFwd lt ls k1 (BitVec.ofNat 32 2147483648) with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok v => if v == BitVec.ofNat 32 2147483648 then iniLookupFwd lt ls k2 dflt else .ok v\n"

/-- Render the `ini_get2` wrapper forward definition (inlined `or`):
    try `k1`, then `k2`, both with the sentinel default; a double
    miss answers `dflt` (the tag-erased `iniGet2Fwd`). -/
def emitIniGet2Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.IniLookup.Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (inlined `or`: try `k1`, then `k2`; a double miss answers `dflt`). -/\n"
  ++ s!"def {name}_fwd (lt ls k1 k2 : List (BitVec 8)) (dflt : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  match iniLookupFwd lt ls k1 (BitVec.ofNat 32 2147483648) with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok v => if v == BitVec.ofNat 32 2147483648 then\n"
  ++ "      match iniLookupFwd lt ls k2 (BitVec.ofNat 32 2147483648) with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok w => if w == BitVec.ofNat 32 2147483648 then .ok dflt else .ok w\n"
  ++ "    else .ok v\n"

/-- Render the vector `size` leaf forward definition: the reified
    length as a `u64` word (the tag-erased `stdVecSizeFwd`). -/
def emitStdVecSizeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_finish` / `_M_start` `ptr_diff` + `cast`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the `vector<uint64_t>` `size` leaf forward
    definition: the reified length. -/
def emitStdVecSize64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_finish` / `_M_start` `ptr_diff` + `cast` over `u64` words). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 64)) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 l.length\n"

/-- Render the `v64_size` entry forward definition: the word
    count via `v64SizeFwd`. -/
def emitV64SizeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecRead\n\n"
  ++ s!"/-- Pure translation of `{name}`: `v.size()` over `u64` words. -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 64)) : Result Value :=\n"
  ++ "  v64SizeFwd l\n"

/-- Render the `v64_at` entry forward definition: the leaf
    read via `v64AtFwd`. -/
def emitV64AtText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecRead\n\n"
  ++ s!"/-- Pure translation of `{name}`: `v[n]` over `u64` words (`OOB` off the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 64)) (n : BitVec 64) : Result Value :=\n"
  ++ "  v64AtFwd l n\n"

/-- Render the `vec_pt_at_x` entry forward definition: field
    `x` at flattened word `2*n` (Step 3.7). -/
def emitVecPtAtXText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecRead\n\n"
  ++ s!"/-- Pure translation of `{name}`: `v[n].x` over flattened `Pt` words (`OOB` off the end, `AssertFail` past the guard). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=\n"
  ++ "  vecPtAtXFwd l n\n"

/-- Render the `vec_pt_at_y` entry forward definition: field
    `y` at flattened word `2*n + 1` (Step 3.7). -/
def emitVecPtAtYText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecRead\n\n"
  ++ s!"/-- Pure translation of `{name}`: `v[n].y` over flattened `Pt` words (`OOB` off the end, `AssertFail` past the guard). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Value :=\n"
  ++ "  vecPtAtYFwd l n\n"

/-- Render the vector `operator[]` leaf forward definition: the
    word at the `u64` index, `OOB` off the end (the tag-erased
    `stdVecIndexFwd`). -/
def emitStdVecIndexText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused `operator[]` word read; `OOB` off the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `vector<uint64_t>` `operator[]` leaf forward
    definition: the `u64` word at the index, `OOB` off the end
    (the tag-erased `stdVecIndex64Fwd`). -/
def emitStdVecIndex64Text (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused `operator[]` `u64` word read; `OOB` off the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 64)) (n : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => .ok x\n"
  ++ "  | none => .error .OOB\n"

/-- Render the `_M_range_check` forward definition: the fused `ge`
    guard; the throw arm fuses to `fail` (noreturn abort), so OOB is
    the loud `AssertFail`, never `OOB`. -/
def emitStdVecRangeCheckText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused range guard; `AssertFail` past the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result Unit :=\n"
  ++ "  if n.toNat < l.length then .ok () else .error .AssertFail\n"

/-- Render the `at()` forward definition: the guarded read; both the
    fused-throw arm and a (here unreachable) short read abort loudly. -/
def emitStdVecAtText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the fused guarded read; `AssertFail` past the end). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some x => if n.toNat < l.length then .ok x else .error .AssertFail\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `vec_at_sum` entry forward definition: the
    checked-add fold over the reified words (the guard is subsumed
    by the loop bound, so the fold never sees `AssertFail` — the
    `stdVecReadSumFwd` fold, verbatim). -/
def emitVecAtSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (checked-add fold over the reified words; `nsw` overflow is loud). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 32) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc x\n"
  ++ "      go xs a\n"

/-- Render the `stack_push` entry forward definition: the
    guarded workspace store returning the `(workspace, cursor)`
    pair (miss is `AssertFail`, the `at()`-throw precedent — the
    cursor advance is pure wrapping `uadd`). -/
def emitVecStackPushText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (cursor-stack push: guarded store, returns the workspace and the advanced cursor; miss is `AssertFail`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (top : BitVec 64) (x : BitVec 32) : Result (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match l[top.toNat]? with\n"
  ++ "  | some _ => .ok (l.set top.toNat x, top + 1)\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `mat_at` entry forward definition: the single
    checked read at the wrapped unsigned 2D index (miss is
    `AssertFail`, the `at()`-throw precedent — wrapping index
    computations that land out of range included). -/
def emitVecMatAtText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (flat-2D read at `i * ncols + j`, wrapping `u64` arithmetic; miss is `AssertFail`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (ncols i j : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match l[(i * ncols + j).toNat]? with\n"
  ++ "  | some w => .ok w\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `mark_count` entry forward definition: the visited-mark
    idiom over two reified word lists (seed `vis[u] = 1`, then the
    gated checked-add fold — `m`-exhaustion is `OOB`, `nsw` overflow
    is loud via `checkedAddI32`; fuel is structural on the tails). -/
def emitVecMarkCountText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (visited-mark idiom over the reified words; seed miss is `AssertFail`, `m`-exhaustion is `OOB`, `nsw` overflow is loud). -/\n"
  ++ s!"def {name}_fwd (m vis : List (BitVec 32)) (u : BitVec 64) : Result (BitVec 32) :=\n"
  ++ "  match vis[u.toNat]? with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some _ => go m (vis.set u.toNat 1) 0\n"
  ++ "where go : List (BitVec 32) → List (BitVec 32) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | _, [], acc => .ok acc\n"
  ++ "  | [], _ :: _, _ => .error .OOB\n"
  ++ "  | mh :: mt, vh :: vt, acc =>\n"
  ++ "      if mh != 0 then do\n"
  ++ "        let a ← checkedAddI32 acc vh\n"
  ++ "        go mt vt a\n"
  ++ "      else go mt vt acc\n"

/-- Render the `max_subarray` entry forward definition: Kadane's
    algorithm over the reified words (seed from `l[0]`, so empty
    input is `AssertFail`; `nsw` overflow is loud via `checkedAddI32`;
    fuel is structural on the tail). -/
def emitVecKadaneText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (Kadane maximum subarray over the reified words; `nsw` overflow is loud, empty input is `AssertFail`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match l with\n"
  ++ "  | [] => .error .AssertFail\n"
  ++ "  | h :: t => (go t h h).map (fun p => p.2)\n"
  ++ "where go : List (BitVec 32) → BitVec 32 → BitVec 32 → Result (BitVec 32 × BitVec 32)\n"
  ++ "  | [], cur, best => .ok (cur, best)\n"
  ++ "  | x :: xs, cur, best => do\n"
  ++ "      let s ← checkedAddI32 cur x\n"
  ++ "      let c := if s.slt x then x else s\n"
  ++ "      go xs c (if best.slt c then c else best)\n"

/-- Render the `vec_binary_search` entry forward definition: binary
    search over the reified words with the safe midpoint
    `lo + ((hi - lo) >> 1)` (no div op in the model, fuel `len + 1`;
    miss forwards to `len`, `find_eq` house style). -/
def emitVecBinarySearchText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (binary search over the reified words; miss is `len`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (t : BitVec 32) : Result (BitVec 64) :=\n"
  ++ "  go l t (l.length + 1) 0 l.length\n"
  ++ "where go (l : List (BitVec 32)) (t : BitVec 32) : Nat → Nat → Nat → Result (BitVec 64)\n"
  ++ "  | 0, _, _ => .ok (BitVec.ofNat 64 l.length)\n"
  ++ "  | fuel + 1, lo, hi =>\n"
  ++ "    if lo < hi then\n"
  ++ "      let mid := lo + (hi - lo) / 2\n"
  ++ "      match l[mid]? with\n"
  ++ "      | some x =>\n"
  ++ "        if x == t then .ok (BitVec.ofNat 64 mid)\n"
  ++ "        else if x.slt t then go l t fuel (mid + 1) hi\n"
  ++ "        else go l t fuel lo mid\n"
  ++ "      | none => .ok (BitVec.ofNat 64 l.length)\n"
  ++ "    else .ok (BitVec.ofNat 64 l.length)\n"

/-- Render the `vec_two_sum` entry forward definition: brute-force
    pair search over the reified words (outer `i`, inner `j = i + 1`;
    checked `i32` add, loud `Overflow` leg; hit returns the narrowed
    pair, miss returns the narrowed `(len, len)`). -/
def emitVecTwoSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (brute-force two-sum over the reified words; miss is `(len, len)`). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (t : BitVec 32) : Result (BitVec 32 × BitVec 32) :=\n"
  ++ "  outer l t (l.length + 1) 0\n"
  ++ "where\n"
  ++ "  outer (l : List (BitVec 32)) (t : BitVec 32) : Nat → Nat → Result (BitVec 32 × BitVec 32)\n"
  ++ "  | 0, _ => .ok (BitVec.ofNat 32 l.length, BitVec.ofNat 32 l.length)\n"
  ++ "  | fuel + 1, i =>\n"
  ++ "    if i < l.length then\n"
  ++ "      match inner l t fuel i (i + 1) with\n"
  ++ "      | .ok (some p) => .ok p\n"
  ++ "      | .ok none => outer l t fuel (i + 1)\n"
  ++ "      | .error e => .error e\n"
  ++ "    else .ok (BitVec.ofNat 32 l.length, BitVec.ofNat 32 l.length)\n"
  ++ "  inner (l : List (BitVec 32)) (t : BitVec 32) : Nat → Nat → Nat → Result (Option (BitVec 32 × BitVec 32))\n"
  ++ "  | 0, _, _ => .ok none\n"
  ++ "  | fuel + 1, i, j =>\n"
  ++ "    if j < l.length then\n"
  ++ "      match l[i]?, l[j]? with\n"
  ++ "      | some x, some y =>\n"
  ++ "        match checkedAddI32 x y with\n"
  ++ "        | .ok s =>\n"
  ++ "          if s == t then .ok (some (BitVec.ofNat 32 i, BitVec.ofNat 32 j))\n"
  ++ "          else inner l t fuel i (j + 1)\n"
  ++ "        | .error e => .error e\n"
  ++ "      | _, _ => .ok none\n"
  ++ "    else .ok none\n"

/-- Render the `vec_at_set` entry forward definition: the checked
    `at()` store over the reified words (miss aborts loudly). -/
def emitVecAtSetText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (checked `at()` store over the reified words; miss aborts). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n : BitVec 64) (x : BitVec 32) : Result (List (BitVec 32)) :=\n"
  ++ "  match l[n.toNat]? with\n"
  ++ "  | some _ => .ok (l.set n.toNat x)\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `vec_reverse` entry forward definition: list reversal
    over the reified words (the tag-erased `vecReverseFwd`). -/
def emitVecReverseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place countdown reverse over the reified words). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  .ok l.reverse\n"

/-- Render the `vec_rotate` entry forward definition: left rotation
    over the reified words (caller debt gates the loud leg). -/
def emitVecRotateText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place left rotation over the reified words). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (k : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  if k.toNat ≤ l.length then\n"
  ++ "    .ok ((l.drop k.toNat) ++ l.take k.toNat)\n"
  ++ "  else .error .AssertFail\n"

/-- Render the `list_rev` entry forward definition: the
    index-linked in-place chase that rewires each visited link to
    its predecessor (widening `at()`-style read, narrowing rewire
    store at the same site; either miss is `AssertFail`, loud like
    `at()`-throw; fuel is structural on `F`, one per chase step). -/
def emitVecListRevText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (index-linked in-place reversal over the reified link words; read miss and rewire miss are `AssertFail`). -/\n"
  ++ s!"def {name}_rev_outer_fwd (F : Nat) (nxt : List (BitVec 32)) (n prev cur : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if cur != n then .error .AssertFail\n"
  ++ "    else .ok (nxt, prev, cur)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if cur != n then\n"
  ++ "      match nxt[cur.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some w =>\n"
  ++ s!"        {name}_rev_outer_fwd F (nxt.set cur.toNat (BitVec.ofNat 32 prev.toNat))\n"
  ++ "          n cur (w.signExtend 64)\n"
  ++ "    else .ok (nxt, prev, cur)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (data nxt : List (BitVec 32)) (head n : BitVec 64) : Result (BitVec 64) :=\n"
  ++ s!"  match {name}_rev_outer_fwd F nxt n n head with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, prev, _) => .ok prev\n"

/-- Render the `list_reverse` entry forward definition: the raw-pointer
    chase over `Mem` (link load, link swing to the predecessor;
    null, missing, dead, or short reads are `AssertFail`; cyclic input
    exhausts fuel). -/
def emitLinkedReverseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (raw-pointer in-place reversal over `Mem`; the predecessor is the accumulator). -/\n"
  ++ s!"def {name}_rev_outer_fwd (F : Nat) (m : Mem) (prev cur : Option Addr) :\n"
  ++ "    Result (Mem × Option Addr) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, prev)\n"
  ++ "    | some _ => .error .AssertFail\n"
  ++ "  | F + 1 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, prev)\n"
  ++ "    | some a =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match memStore m a b.tag 1 (linkWord prev) with\n"
  ++ "          | .error e => .error e\n"
  ++ s!"          | .ok m' => {name}_rev_outer_fwd F m' cur (addrOfWord w)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr) : Result (Mem × Option Addr) :=\n"
  ++ s!"  {name}_rev_outer_fwd F m none head\n"

/-- Render the `list_erase` entry forward definition: the
    first-match chase over `Mem` (payload load, link decode), then
    unlink (head-case rewrites the return, interior-case stores the
    victim link through the predecessor) and free; a miss returns
    the head untouched, dangling links are `AssertFail`, cyclic
    input exhausts fuel. -/
def emitListEraseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (first-match erase over `Mem`; the victim is freed, the bytes kept with a dead tag). -/\n"
  ++ s!"def {name}_erase_fwd (F : Nat) (m : Mem) (prev cur : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Mem × Option Addr × Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (m, prev, none)\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if w == v then .ok (m, prev, cur)\n"
  ++ "          else match memLoad m a b.tag 1 with\n"
  ++ "               | .error e => .error e\n"
  ++ s!"               | .ok w' => {name}_erase_fwd F m (some a) (addrOfWord w') v\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_erase_fwd F m none head v with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m1, prev, cur) =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m1, head)\n"
  ++ "    | some c =>\n"
  ++ "      match memFind m1 c with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some bc =>\n"
  ++ "        match memLoad m1 c bc.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match prev with\n"
  ++ "          | none =>\n"
  ++ "            match memFree m1 c bc.tag with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok m2 => .ok (m2, addrOfWord w)\n"
  ++ "          | some p =>\n"
  ++ "            match memFind m1 p with\n"
  ++ "            | none => .error .AssertFail\n"
  ++ "            | some bp =>\n"
  ++ "              match memStore m1 p bp.tag 1 w with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok m2 =>\n"
  ++ "                match memFree m2 c bc.tag with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m3 => .ok (m3, head)\n"

/-- Render the `list_filter` entry forward definition: the
    remove-if sweep over `Mem` (payload load, link decode on a
    match), then unlink-every-match (head case rewrites the
    return, interior case stores the victim link through the
    predecessor) and free; survivors keep their relative order, a
    miss returns the head untouched, dangling links are
    `AssertFail`, cyclic input exhausts fuel. -/
def emitListFilterText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (remove-if sweep over `Mem`; every match is unlinked and freed, survivors keep order). -/\n"
  ++ s!"def {name}_filter_fwd (F : Nat) (m : Mem) (head prev cur : Option Addr)\n"
  ++ "    (v : BitVec 32) (dropped : List (Addr × Nat × List (BitVec 32))) :\n"
  ++ "    Result (Mem × Option Addr × List (Addr × Nat × List (BitVec 32))) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (m, head, dropped)\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if w == v then\n"
  ++ "            match memLoad m a b.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok w' =>\n"
  ++ "              match prev with\n"
  ++ "              | none =>\n"
  ++ "                match memFree m a b.tag with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m1 =>\n"
  ++ s!"                  {name}_filter_fwd F m1 (addrOfWord w') none (addrOfWord w') v (dropped ++ [(a, b.tag, [w, w'])])\n"
  ++ "              | some p =>\n"
  ++ "                match memFind m p with\n"
  ++ "                | none => .error .AssertFail\n"
  ++ "                | some bp =>\n"
  ++ "                  match memStore m p bp.tag 1 w' with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok m1 =>\n"
  ++ "                    match memFree m1 a b.tag with\n"
  ++ "                    | .error e => .error e\n"
  ++ s!"                    | .ok m2 => {name}_filter_fwd F m2 head (some p) (addrOfWord w') v (dropped ++ [(a, b.tag, [w, w'])])\n"
  ++ "          else\n"
  ++ "            match memLoad m a b.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ s!"            | .ok w' => {name}_filter_fwd F m head (some a) (addrOfWord w') v dropped\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_filter_fwd F m head none head v [] with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m', hd', _) => .ok (m', hd')\n"

/-- Render the `list_unique` entry forward definition: the
    trailing-pointer squeeze over `Mem` (predecessor payload
    read at `[0]`, drop test as the short-circuit conjunction,
    restitch + free + advance-only-cursor on an equal
    predecessor, step both cursors otherwise); the head never
    moves, a miss returns it untouched, dangling links are
    `AssertFail`, cyclic input exhausts fuel. -/
def emitListUniqueText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (adjacent-duplicate squeeze over `Mem`; every predecessor-equal node is unlinked and freed, survivors keep order and the head never moves). -/\n"
  ++ s!"def {name}_unique_fwd (F : Nat) (m : Mem) (head prev cur : Option Addr)\n"
  ++ "    (scanned : List (BitVec 32))\n"
  ++ "    (dropped : List (Addr × Nat × List (BitVec 32))) :\n"
  ++ "    Result (Mem × Option Addr × List (Addr × Nat × List (BitVec 32))) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (m, head, dropped)\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match prev with\n"
  ++ "          | none =>\n"
  ++ "            match memLoad m a b.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok w' =>\n"
  ++ s!"              {name}_unique_fwd F m head (some a) (addrOfWord w') (scanned ++ [w]) dropped\n"
  ++ "          | some p =>\n"
  ++ "            match memFind m p with\n"
  ++ "            | none => .error .AssertFail\n"
  ++ "            | some bp =>\n"
  ++ "              match memLoad m p bp.tag 0 with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok u =>\n"
  ++ "                if w == u then\n"
  ++ "                  match memLoad m a b.tag 1 with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok w' =>\n"
  ++ "                    match memStore m p bp.tag 1 w' with\n"
  ++ "                    | .error e => .error e\n"
  ++ "                    | .ok m1 =>\n"
  ++ "                      match memFree m1 a b.tag with\n"
  ++ "                      | .error e => .error e\n"
  ++ s!"                      | .ok m2 => {name}_unique_fwd F m2 head (some p) (addrOfWord w') (scanned ++ [w]) (dropped ++ [(a, b.tag, [w, w'])])\n"
  ++ "                else\n"
  ++ "                  match memLoad m a b.tag 1 with\n"
  ++ "                  | .error e => .error e\n"
  ++ s!"                  | .ok w' => {name}_unique_fwd F m head (some a) (addrOfWord w') (scanned ++ [w]) dropped\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr) : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_unique_fwd F m head none head [] [] with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m', hd', _) => .ok (m', hd')\n"

/-- Render the `list_find` entry forward definition: the
    first-match chase over `Mem` (payload load, link decode);
    the hit cursor is returned, a miss returns null, dangling
    links are `AssertFail`, cyclic input exhausts fuel. The
    chain is never written. -/
def emitListFindText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (first-match query over `Mem`; the chain is never modified). -/\n"
  ++ s!"def {name}_find_fwd (F : Nat) (m : Mem) (cur : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok none\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if w == v then .ok (some a)\n"
  ++ "          else match memLoad m a b.tag 1 with\n"
  ++ "               | .error e => .error e\n"
  ++ s!"               | .ok w' => {name}_find_fwd F m (addrOfWord w') v\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Option Addr) :=\n"
  ++ s!"  {name}_find_fwd F m head v\n"

/-- Render the `list_middle` entry forward definition: the
    read-only two-speed chase over `Mem` (slow advances one
    link, fast advances two with a null guard; the first hop
    breaking on a null link). Memory is never stored. -/
def emitListMiddleText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (two-speed middle chase over `Mem`; slow lands on the middle suffix, `vs.length / 2` steps in. The break leg answers the current cursors; the loop exit threads both. Memory is unmodified. -/\n"
  ++ s!"def {name}_mid_outer_fwd (F : Nat) (m : Mem)\n"
  ++ "    (slow fast : Option Addr) :\n"
  ++ "    Result (Mem × Option Addr × Option Addr) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    match fast with\n"
  ++ "    | none => .ok (m, slow, fast)\n"
  ++ "    | some _ => .error .AssertFail\n"
  ++ "  | F + 1 =>\n"
  ++ "    match fast with\n"
  ++ "    | none => .ok (m, slow, fast)\n"
  ++ "    | some a =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match addrOfWord w with\n"
  ++ "          | none => .ok (m, slow, fast)\n"
  ++ "          | some f1 =>\n"
  ++ "            match slow with\n"
  ++ "            | none => .error .AssertFail\n"
  ++ "            | some s =>\n"
  ++ "              match memFind m s with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bs =>\n"
  ++ "                match memLoad m s bs.tag 1 with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok ws =>\n"
  ++ "                  match memFind m f1 with\n"
  ++ "                  | none => .error .AssertFail\n"
  ++ "                  | some bf1 =>\n"
  ++ "                    match memLoad m f1 bf1.tag 1 with\n"
  ++ "                    | .error e => .error e\n"
  ++ "                    | .ok wf =>\n"
  ++ s!"                      {name}_mid_outer_fwd F m (addrOfWord ws) (addrOfWord wf)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr) : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_mid_outer_fwd F m head head with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m', slow', _) => .ok (m', slow')\n"

/-- Render the `bst_search` entry forward definition: the
    read-only BST descent over `Mem` (signed key test, left
    link at index 1, right link at index 2); the entry leg maps
    hit to `1` and miss to `0`. -/
def emitBstSearchText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.BinaryTree\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative BST membership query over `Mem`; the tree is never modified). -/\n"
  ++ s!"def {name}_bstSearch_fwd (F : Nat) (m : Mem) (cur : Option Addr)\n"
  ++ "    (key : BitVec 32) : Result (Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok none\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if w == key then .ok (some a)\n"
  ++ "          else if key.slt w then\n"
  ++ "            match memLoad m a b.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ s!"            | .ok w' => {name}_bstSearch_fwd F m (addrOfWord w') key\n"
  ++ "          else\n"
  ++ "            match memLoad m a b.tag 2 with\n"
  ++ "            | .error e => .error e\n"
  ++ s!"            | .ok w' => {name}_bstSearch_fwd F m (addrOfWord w') key\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (root : Option Addr)\n"
  ++ "    (key : BitVec 32) : Result Nat :=\n"
  ++ s!"  match {name}_bstSearch_fwd F m root key with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (some _) => .ok 1\n"
  ++ "  | .ok none => .ok 0\n"

/-- Render the `bst_insert` entry forward definition: the
    descend-and-attach write leg over `Mem` (signed key test,
    left link at index 1, right link at index 2); a duplicate
    key returns the old root untouched, an empty tree returns
    the fresh node. The chase outcome is `none` for dup,
    `some (parent, side)` otherwise. -/
def emitBstInsertText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.BinaryTree\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative BST insert over `Mem`: descend on signed key order, attach one fresh 3-word node at the empty child link; duplicates return the old root). -/\n"
  ++ s!"def {name}_bstInsert_fwd (F : Nat) (m : Mem) (cur : Option Addr)\n"
  ++ "    (key : BitVec 32) (parent : Option Addr)\n"
  ++ "    (wentLeft : Bool) : Result (Option (Option Addr × Bool)) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (some (parent, wentLeft))\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if w == key then .ok none\n"
  ++ "          else if key.slt w then\n"
  ++ "            match memLoad m a b.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ s!"            | .ok w' => {name}_bstInsert_fwd F m (addrOfWord w') key (some a) true\n"
  ++ "          else\n"
  ++ "            match memLoad m a b.tag 2 with\n"
  ++ "            | .error e => .error e\n"
  ++ s!"            | .ok w' => {name}_bstInsert_fwd F m (addrOfWord w') key (some a) false\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (root : Option Addr)\n"
  ++ "    (key : BitVec 32) : Result (Option Addr × Mem) :=\n"
  ++ s!"  match {name}_bstInsert_fwd F m root key none false with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok none => .ok (root, m)\n"
  ++ "  | .ok (some (parent, side)) =>\n"
  ++ "    let (m1, a) := memAlloc m 3\n"
  ++ "    match memStore m1 a a 0 key with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok m2 =>\n"
  ++ "      match memStore m2 a a 1 (linkWord none) with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok m3 =>\n"
  ++ "        match memStore m3 a a 2 (linkWord none) with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok m4 =>\n"
  ++ "          match parent with\n"
  ++ "          | none => .ok (some a, m4)\n"
  ++ "          | some p =>\n"
  ++ "            match memFind m4 p with\n"
  ++ "            | none => .error .AssertFail\n"
  ++ "            | some b =>\n"
  ++ "              match memStore m4 p b.tag (if side then 1 else 2)\n"
  ++ "                  (linkWord (some a)) with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok m5 => .ok (root, m5)\n"

/-- Render the `bst_inorder` entry forward definition: the
    explicit-stack inorder traversal over `Mem` (left-spine pushes
    onto a 64-word stack, pop-emit-swing-right; the out buffer
    receives the keys in order). The spine outcome is `none`
    for stack overflow, `some` (descended cursor, grown stack)
    otherwise; the outer outcome is `some` count on finish,
    `none` on overflow (either leg returns `-1`). -/
def emitBstInorderText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.BinaryTree\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative inorder flatten over `Mem`: push the left spine onto an explicit 64-word stack, pop the top, emit its key, swing right; the out buffer receives exactly the inorder keys). -/\n"
  ++ s!"def {name}_bstInorder_spine (F : Nat) (m : Mem) (cur : Option Addr)\n"
  ++ "    (stk : List Addr) (stA : Addr) (stT : Nat) :\n"
  ++ "    Result (Option (Option Addr × List Addr × Mem)) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (some (none, stk, m))\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      if stk.length >= 64 then .ok none\n"
  ++ "      else\n"
  ++ "        match memFind m a with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some b =>\n"
  ++ "          match memLoad m a b.tag 1 with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok l =>\n"
  ++ "            match memStore m stA stT stk.length\n"
  ++ "                (linkWord (some a)) with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok m' =>\n"
  ++ s!"              {name}_bstInorder_spine F m' (addrOfWord l)\n"
  ++ "                (stk ++ [a]) stA stT\n"
  ++ "\n"
  ++ s!"def {name}_bstInorder_outer (F : Nat) (m : Mem) (cur : Option Addr)\n"
  ++ "    (stk : List Addr) (stA : Addr) (stT : Nat)\n"
  ++ "    (outA : Addr) (outT : Nat) (cap : BitVec 32) (n : BitVec 64) :\n"
  ++ "    Result (Option (BitVec 64) × Mem) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 => .error .AssertFail\n"
  ++ "  | F + 1 =>\n"
  ++ s!"    match {name}_bstInorder_spine F m cur stk stA stT with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok none => .ok (none, m)\n"
  ++ "    | .ok (some (cur', stk', m')) =>\n"
  ++ "      match cur', stk' with\n"
  ++ "      | none, [] => .ok (some n, m')\n"
  ++ "      | _, _ =>\n"
  ++ "        match stk'.getLast? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some a =>\n"
  ++ "          match memFind m' a with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some b =>\n"
  ++ "            match memLoad m' a b.tag 0, memLoad m' a b.tag 2 with\n"
  ++ "            | .ok k, .ok r =>\n"
  ++ "              if n.toNat < (cap.signExtend 64).toNat then\n"
  ++ "                match memStore m' outA outT n.toNat k with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m'' =>\n"
  ++ s!"                  {name}_bstInorder_outer F m'' (addrOfWord r)\n"
  ++ "                    stk'.dropLast stA stT outA outT cap (n + 1)\n"
  ++ "              else .ok (none, m')\n"
  ++ "            | .error e, _ => .error e\n"
  ++ "            | _, .error e => .error e\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (root : Option Addr)\n"
  ++ "    (stA : Addr) (stT : Nat) (outA : Addr) (outT : Nat)\n"
  ++ "    (cap : BitVec 32) : Result (Option (BitVec 64) × Mem) :=\n"
  ++ s!"  {name}_bstInorder_outer F m root [] stA stT outA outT cap 0\n"

/-- Render the `list_copy` entry forward definition: the
    allocating deep copy over `Mem` (one fresh 2-word cell per
    node, payload copied, fresh link cleared, appended to the
    new tail); the input chain is never written. -/
def emitListCopyText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (allocating deep copy over `Mem`; the input chain is never modified). -/\n"
  ++ s!"def {name}_copy_fwd (F : Nat) (m : Mem) (cur nh tail : Option Addr)\n"
  ++ "    : Result (Mem × Option Addr × Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (m, nh, tail)\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match memLoad m a b.tag 1 with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok w' =>\n"
  ++ "            let (m1, nd) := memAlloc m 2\n"
  ++ "            match memStore m1 nd nd 0 w with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok m2 =>\n"
  ++ "              match memStore m2 nd nd 1 (linkWord none) with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok m3 =>\n"
  ++ "                match tail with\n"
  ++ "                | none =>\n"
  ++ s!"                  {name}_copy_fwd F m3 (addrOfWord w') (some nd) (some nd)\n"
  ++ "                | some p =>\n"
  ++ "                  match memFind m3 p with\n"
  ++ "                  | none => .error .AssertFail\n"
  ++ "                  | some bp =>\n"
  ++ "                    match memStore m3 p bp.tag 1 (linkWord (some nd)) with\n"
  ++ "                    | .error e => .error e\n"
  ++ "                    | .ok m4 =>\n"
  ++ s!"                      {name}_copy_fwd F m4 (addrOfWord w') nh (some nd)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_copy_fwd F m head none none with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m', nh', _) => .ok (m', nh')\n"

/-- Render the `list_merge` entry forward definition: the
    seed pick plus the two-cursor chase swinging `tail.next` at
    the smaller head, with the remainder splice attaching the
    survivor; null entries return the live side. -/
def emitListMergeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (destructive sorted merge by relinking; both inputs ascending and disjoint, output reuses exactly the input cells). -/\n"
  ++ s!"def {name}_merge_chase_fwd (F : Nat) (m : Mem) (a b : Option Addr)\n"
  ++ "    (tail : Addr) : Result (Mem × Addr × Option Addr × Option Addr) :=\n"
  ++ "  match a, b with\n"
  ++ "  | none, _ => .ok (m, tail, a, b)\n"
  ++ "  | _, none => .ok (m, tail, a, b)\n"
  ++ "  | some av, some bv =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m av, memFind m bv with\n"
  ++ "      | some ba, some bb =>\n"
  ++ "        match memLoad m av ba.tag 0, memLoad m bv bb.tag 0 with\n"
  ++ "        | .ok va, .ok vb =>\n"
  ++ "          if vb.slt va then\n"
  ++ "            match memLoad m bv bb.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok wb =>\n"
  ++ "              match memFind m tail with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bt =>\n"
  ++ "                match memStore m tail bt.tag 1 (linkWord (some bv)) with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m' =>\n"
  ++ s!"                  {name}_merge_chase_fwd F m' (some av) (addrOfWord wb) bv\n"
  ++ "          else\n"
  ++ "            match memLoad m av ba.tag 1 with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok wa =>\n"
  ++ "              match memFind m tail with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bt =>\n"
  ++ "                match memStore m tail bt.tag 1 (linkWord (some av)) with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m' =>\n"
  ++ s!"                  {name}_merge_chase_fwd F m' (addrOfWord wa) (some bv) av\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (a b : Option Addr) :\n"
  ++ "    Result (Mem × Option Addr) :=\n"
  ++ "  match a, b with\n"
  ++ "  | none, _ => .ok (m, b)\n"
  ++ "  | _, none => .ok (m, a)\n"
  ++ "  | some av, some bv =>\n"
  ++ "    match memFind m av, memFind m bv with\n"
  ++ "    | some ba, some bb =>\n"
  ++ "      match memLoad m av ba.tag 0, memLoad m bv bb.tag 0 with\n"
  ++ "      | .ok va, .ok vb =>\n"
  ++ "        if vb.slt va then\n"
  ++ "          match memLoad m bv bb.tag 1 with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok wb =>\n"
  ++ s!"            match {name}_merge_chase_fwd F m (some av) (addrOfWord wb) bv with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok (m', tail', a', b') =>\n"
  ++ "              match memFind m' tail' with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bt =>\n"
  ++ "                match a' with\n"
  ++ "                | some _ =>\n"
  ++ "                  match memStore m' tail' bt.tag 1 (linkWord a') with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok m'' => .ok (m'', some bv)\n"
  ++ "                | none =>\n"
  ++ "                  match memStore m' tail' bt.tag 1 (linkWord b') with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok m'' => .ok (m'', some bv)\n"
  ++ "        else\n"
  ++ "          match memLoad m av ba.tag 1 with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok wa =>\n"
  ++ s!"            match {name}_merge_chase_fwd F m (addrOfWord wa) (some bv) av with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok (m', tail', a', b') =>\n"
  ++ "              match memFind m' tail' with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bt =>\n"
  ++ "                match a' with\n"
  ++ "                | some _ =>\n"
  ++ "                  match memStore m' tail' bt.tag 1 (linkWord a') with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok m'' => .ok (m'', some av)\n"
  ++ "                | none =>\n"
  ++ "                  match memStore m' tail' bt.tag 1 (linkWord b') with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok m'' => .ok (m'', some av)\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    | _, _ => .error .AssertFail\n"

/-- Render the `list_clear` entry forward definition: the
    free-the-whole-chain chase over `Mem` (the link is saved
    before each free; every node is freed exactly once, the
    payload is never read; null, missing, or short links are
    `AssertFail`; cyclic input exhausts fuel). The entry mirror
    returns `(m', none)` — the chain is gone, the return is null. -/
def emitListClearText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (free the whole `head`-rooted chain over `Mem`; every node is freed exactly once, payload never read). -/\n"
  ++ s!"def {name}_clear_fwd (F : Nat) (m : Mem) (cur : Option Addr) :\n"
  ++ "    Result Mem :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok m\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w' =>\n"
  ++ "          match memFree m a b.tag with\n"
  ++ "          | .error e => .error e\n"
  ++ s!"          | .ok m' => {name}_clear_fwd F m' (addrOfWord w')\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_clear_fwd F m head with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok m' => .ok (m', none)\n"

/-- Render the `list_sorted_insert` entry forward definition: the
    prev/cur chase to the landing point (first node strictly
    greater than the payload, upper-bound rule), then a single
    allocation, payload store, landing-link swing, and the
    head-or-predecessor swing. Every lookup/store is matched on
    so failures stay loud and mirror the entry proof. -/
def emitListSortedInsertText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (prev/cur chase to the landing point over `Mem`; first payload strictly greater than `v` stops the chase, exhaustion lands at the tail). -/\n"
  ++ s!"def {name}_chase_fwd (F : Nat) (m : Mem) (prev cur : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Option Addr × Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .ok (prev, none)\n"
  ++ "  | some a =>\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          if (v.slt w) then .ok (prev, some a)\n"
  ++ "          else match memLoad m a b.tag 1 with\n"
  ++ "               | .error e => .error e\n"
  ++ "               | .ok w' =>\n"
  ++ s!"                 {name}_chase_fwd F m (some a) (addrOfWord w') v\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr)\n"
  ++ "    (v : BitVec 32) : Result (Mem × Option Addr) :=\n"
  ++ s!"  match {name}_chase_fwd F m none head v with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (prev, cur) =>\n"
  ++ "    let (m1, a) := memAlloc m 2\n"
  ++ "    match memFind m1 a with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some ba =>\n"
  ++ "      match memStore m1 a ba.tag 0 v with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok m2 =>\n"
  ++ "        match memFind m2 a with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some ba2 =>\n"
  ++ "          match memStore m2 a ba2.tag 1 (linkWord cur) with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok m3 =>\n"
  ++ "            match prev with\n"
  ++ "            | none => .ok (m3, some a)\n"
  ++ "            | some p =>\n"
  ++ "              match memFind m3 p with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bp =>\n"
  ++ "                match memStore m3 p bp.tag 1 (linkWord (some a)) with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m4 => .ok (m4, head)\n"

/-- Render the `list_length` entry forward definition: the
    read-only node count over `Mem` (link load only; null,
    missing, or short reads are `AssertFail`; cyclic input
    exhausts fuel). -/
def emitListLengthText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (read-only node count over `Mem`; the counter starts at zero). -/\n"
  ++ s!"def {name}_len_outer_fwd (F : Nat) (m : Mem) (cur : Option Addr) (n : Nat) :\n"
  ++ "    Result (Mem × Nat) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, n)\n"
  ++ "    | some _ => .error .AssertFail\n"
  ++ "  | F + 1 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, n)\n"
  ++ "    | some a =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ s!"        | .ok w => {name}_len_outer_fwd F m (addrOfWord w) (n + 1)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr) : Result (Mem × Nat) :=\n"
  ++ s!"  {name}_len_outer_fwd F m head 0\n"


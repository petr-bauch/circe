/-
Circe.Crypto.Stream — the K6 ChaCha20 stream cipher `chacha20_encrypt`
(`tests/c/chacha20_encrypt.c`): multi-block encryption per RFC 8439
§2.4.1 over the K4 block leaf. First admitted call-in-loop shape (G1):
the outer `cir.while` body holds exactly one `chacha20_block` call
site (plus a 16-word xor loop); the tail `cir.if` holds the second
call site (plus an ntail-word xor loop). The callee is call-free, so
the call resolves via the leaf evaluator at the same fuel (S1
`callRet` discipline); the C1 program-threading loop already runs
loop bodies under the program evaluator.

Mirror discipline: scalars that touch indices or the block counter
are u64 (`off`, `i`, `ntail`, `nwords`); the word counter `b` and
`counter` stay u32 so `state[12] = counter + b` is a plain `uadd`
(K4/K2 precedent: indices into `arrSet`/`idxu` must evaluate to u64
words). `nwords` is u64 in the mirror while the C has u32 — the wrap
divergence is unreachable under the fuel bound (off advances 16 per
iteration, iterations ≤ EVAL_FUEL) and the length hypothesis; the
native fuzz leg pins agreement on all reachable sizes. Longer inputs
pass OOB loudly via the up-front length check (K4/K5 precedent).
-/
/- Part: mirror fragments + pure forward model (split from `Circe.Crypto.Stream`, line budget;
`Circe.Crypto.Stream` re-exports this part). -/
import Circe.Emit.Fragment
import Circe.Crypto.Block
import Circe.Crypto.LoopOob

/-! ## Mirror fragments -/

/-- u32 word literal. -/
def u32lit (n : Nat) : CExpr := .lit (.u32 (BitVec.ofNat 32 n))

/-- u64 index/amount literal. -/
def u64lit (n : Nat) : CExpr := .lit (.u64 (BitVec.ofNat 64 n))

/-- `key[i]` read (u64 index, K4 `xAt` precedent). -/
def keyAt (i : Nat) : CExpr := .idxu "key" (u64lit i)

/-- `nonce[i]` read. -/
def nonceAt (i : Nat) : CExpr := .idxu "nonce" (u64lit i)

/-- One state-setup store: `st[k] = v`. -/
def stSet (k : Nat) (v : CExpr) : CStmt := .arrSet "st" (u64lit k) v

/-- `stSet` unfolds to the raw `arrSet` (composition rewrite). -/
theorem stSet_eq (k : Nat) (v : CExpr) :
    stSet k v = .arrSet "st" (u64lit k) v := rfl

/-- Block state setup: constants, key words, `counter + b`, nonce
    words (RFC 8439 §2.3 inner block). Identical for full and tail
    blocks — `b` is the running word counter in both. -/
def setupFrag : CStmt :=
  .seq (stSet 0 (u32lit 0x61707865))
  (.seq (stSet 1 (u32lit 0x3320646e))
  (.seq (stSet 2 (u32lit 0x79622d32))
  (.seq (stSet 3 (u32lit 0x6b206574))
  (.seq (stSet 4 (keyAt 0))
  (.seq (stSet 5 (keyAt 1))
  (.seq (stSet 6 (keyAt 2))
  (.seq (stSet 7 (keyAt 3))
  (.seq (stSet 8 (keyAt 4))
  (.seq (stSet 9 (keyAt 5))
  (.seq (stSet 10 (keyAt 6))
  (.seq (stSet 11 (keyAt 7))
  (.seq (stSet 12 (.uadd (.var "counter") (.var "b")))
  (.seq (stSet 13 (nonceAt 0))
  (.seq (stSet 14 (nonceAt 1))
    (stSet 15 (nonceAt 2))))))))))))))))

/-- The admitted block call: `s = chacha20_block(st)` (`callRet` into
    the call-free K4 leaf, resolved by name in the program). -/
def blockCallFrag : CStmt := .callRet "s" "chacha20_block" ["st"]

/-- Xor-loop body: `msg[off+i] ^= s[i]; i++` (K2 `xorBody`
    precedent). -/
def xorBodyFrag : CStmt :=
  .seq (.arrSet "msg" (.uadd (.var "off") (.var "i"))
          (.bxor (.idxu "msg" (.uadd (.var "off") (.var "i")))
            (.idxu "s" (.var "i"))))
       (.assign "i" (.uadd (.var "i") (u64lit 1)))

/-- Full-block xor loop (`i in [0, 16)`). -/
def xorFullFrag : CStmt :=
  .while_ (.ult (.var "i") (u64lit 16)) xorBodyFrag

/-- Tail xor loop (`i in [0, ntail)`). -/
def xorTailFrag : CStmt :=
  .while_ (.ult (.var "i") (.var "ntail")) xorBodyFrag

/-- One full iteration: reset `i`, setup, block call, xor, bump `b`
    and `off`. -/
def fullIterFrag : CStmt :=
  .seq (.assign "i" (u64lit 0))
  (.seq setupFrag
  (.seq blockCallFrag
  (.seq xorFullFrag
  (.seq (.assign "b" (.uadd (.var "b") (u32lit 1)))
        (.assign "off" (.uadd (.var "off") (u64lit 16)))))))

/-- Outer block loop (`off + 16 < nwords + 1`, i.e. `off + 16 ≤
    nwords` without unsigned `≤` in CoreIR). -/
def outerWhileFrag : CStmt :=
  .while_ (.ult (.uadd (.var "off") (u64lit 16))
                 (.uadd (.var "nwords") (u64lit 1))) fullIterFrag

/-- Tail block: reset `i`, setup, block call, partial xor. -/
def tailFrag : CStmt :=
  .seq (.assign "i" (u64lit 0))
  (.seq setupFrag
  (.seq blockCallFrag xorTailFrag))

/-- Generic slot-machine spelling of the outer loop (Step 1.7
twin reference): `u32` `off` widened at uses, `callProg` block
threading reseating the `state` slot to the result var. -/
def outerWhileGenFrag : CStmt :=
  (CStmt.while_
        (CExpr.tif
          (CExpr.ult
            (CExpr.var "nwords")
            (CExpr.u64ofU32 (CExpr.uadd (CExpr.var "off") (CExpr.lit (CLit.u32 0x00000010#32)))))
          (CExpr.lit (CLit.b false))
          (CExpr.lit (CLit.b true)))
        (CStmt.seq
          (CStmt.let_ "i" (CType.u 32) (CExpr.lit (CLit.u32 0x00000000#32)))
          (CStmt.seq
            (CStmt.arrSet "state" (CExpr.lit (CLit.u64 0x0000000000000000#64)) (CExpr.lit (CLit.u32 0x61707865#32)))
            (CStmt.seq
              (CStmt.arrSet "state" (CExpr.lit (CLit.u64 0x0000000000000001#64)) (CExpr.lit (CLit.u32 0x3320646e#32)))
              (CStmt.seq
                (CStmt.arrSet
                  "state"
                  (CExpr.lit (CLit.u64 0x0000000000000002#64))
                  (CExpr.lit (CLit.u32 0x79622d32#32)))
                (CStmt.seq
                  (CStmt.arrSet
                    "state"
                    (CExpr.lit (CLit.u64 0x0000000000000003#64))
                    (CExpr.lit (CLit.u32 0x6b206574#32)))
                  (CStmt.seq
                    (CStmt.arrSet
"state"
(CExpr.lit (CLit.u64 0x0000000000000004#64))
(CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000000#64))))
                    (CStmt.seq
(CStmt.arrSet
  "state"
  (CExpr.lit (CLit.u64 0x0000000000000005#64))
  (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000001#64))))
(CStmt.seq
  (CStmt.arrSet
    "state"
    (CExpr.lit (CLit.u64 0x0000000000000006#64))
    (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000002#64))))
  (CStmt.seq
    (CStmt.arrSet
      "state"
      (CExpr.lit (CLit.u64 0x0000000000000007#64))
      (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000003#64))))
    (CStmt.seq
      (CStmt.arrSet
        "state"
        (CExpr.lit (CLit.u64 0x0000000000000008#64))
        (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000004#64))))
      (CStmt.seq
        (CStmt.arrSet
          "state"
          (CExpr.lit (CLit.u64 0x0000000000000009#64))
          (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000005#64))))
        (CStmt.seq
          (CStmt.arrSet
            "state"
            (CExpr.lit (CLit.u64 0x000000000000000a#64))
            (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000006#64))))
          (CStmt.seq
            (CStmt.arrSet
              "state"
              (CExpr.lit (CLit.u64 0x000000000000000b#64))
              (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000007#64))))
            (CStmt.seq
              (CStmt.arrSet
                "state"
                (CExpr.lit (CLit.u64 0x000000000000000c#64))
                (CExpr.uadd (CExpr.var "counter") (CExpr.var "b")))
              (CStmt.seq
                (CStmt.arrSet
                  "state"
                  (CExpr.lit (CLit.u64 0x000000000000000d#64))
                  (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000000#64))))
                (CStmt.seq
                  (CStmt.arrSet
                    "state"
                    (CExpr.lit (CLit.u64 0x000000000000000e#64))
                    (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000001#64))))
                  (CStmt.seq
                    (CStmt.arrSet
                      "state"
                      (CExpr.lit (CLit.u64 0x000000000000000f#64))
                      (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000002#64))))
                    (CStmt.seq
                      (CStmt.callProg "s" "chacha20_block" ["state"])
                      (CStmt.seq
                        (CStmt.let_ "i" (CType.u 32) (CExpr.var "i"))
                        (CStmt.seq
                          (CStmt.while_
                            (CExpr.ult (CExpr.var "i") (CExpr.lit (CLit.u32 0x00000010#32)))
                            (CStmt.seq
                              (CStmt.arrSet
                                "msg"
                                (CExpr.u64ofU32 (CExpr.uadd (CExpr.var "off") (CExpr.var "i")))
                                (CExpr.bxor
                                  (CExpr.idxu
                                    "msg"
                                    (CExpr.u64ofU32
                                      (CExpr.uadd (CExpr.var "off") (CExpr.var "i"))))
                                  (CExpr.idxu "s" (CExpr.u64ofU32 (CExpr.var "i")))))
                              (CStmt.assign
                                "i"
                                (CExpr.uadd
                                  (CExpr.var "i")
                                  (CExpr.lit (CLit.u32 0x00000001#32))))))
                          (CStmt.seq
                            (CStmt.assign "state" (CExpr.var "s"))
                            (CStmt.seq
                              (CStmt.assign "i" (CExpr.lit (CLit.u32 0x00000000#32)))
                              (CStmt.seq
                                (CStmt.assign
                                  "b"
                                  (CExpr.uadd
                                    (CExpr.var "b")
                                    (CExpr.lit (CLit.u32 0x00000001#32))))
                                (CStmt.assign
                                  "off"
                                  (CExpr.uadd
                                    (CExpr.var "off")
                                    (CExpr.lit
                                      (CLit.u32 0x00000010#32))))))))))))))))))))))))))))


/-- Generic slot-machine spelling of the tail block (Step 1.7
twin reference). -/
def tailGenFrag : CStmt :=
  (CStmt.seq
            (CStmt.arrSet "state" (CExpr.lit (CLit.u64 0x0000000000000000#64)) (CExpr.lit (CLit.u32 0x61707865#32)))
            (CStmt.seq
              (CStmt.arrSet "state" (CExpr.lit (CLit.u64 0x0000000000000001#64)) (CExpr.lit (CLit.u32 0x3320646e#32)))
              (CStmt.seq
                (CStmt.arrSet
                  "state"
                  (CExpr.lit (CLit.u64 0x0000000000000002#64))
                  (CExpr.lit (CLit.u32 0x79622d32#32)))
                (CStmt.seq
                  (CStmt.arrSet
                    "state"
                    (CExpr.lit (CLit.u64 0x0000000000000003#64))
                    (CExpr.lit (CLit.u32 0x6b206574#32)))
                  (CStmt.seq
                    (CStmt.arrSet
"state"
(CExpr.lit (CLit.u64 0x0000000000000004#64))
(CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000000#64))))
                    (CStmt.seq
(CStmt.arrSet
  "state"
  (CExpr.lit (CLit.u64 0x0000000000000005#64))
  (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000001#64))))
(CStmt.seq
  (CStmt.arrSet
    "state"
    (CExpr.lit (CLit.u64 0x0000000000000006#64))
    (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000002#64))))
  (CStmt.seq
    (CStmt.arrSet
      "state"
      (CExpr.lit (CLit.u64 0x0000000000000007#64))
      (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000003#64))))
    (CStmt.seq
      (CStmt.arrSet
        "state"
        (CExpr.lit (CLit.u64 0x0000000000000008#64))
        (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000004#64))))
      (CStmt.seq
        (CStmt.arrSet
          "state"
          (CExpr.lit (CLit.u64 0x0000000000000009#64))
          (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000005#64))))
        (CStmt.seq
          (CStmt.arrSet
            "state"
            (CExpr.lit (CLit.u64 0x000000000000000a#64))
            (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000006#64))))
          (CStmt.seq
            (CStmt.arrSet
              "state"
              (CExpr.lit (CLit.u64 0x000000000000000b#64))
              (CExpr.idxu "key" (CExpr.lit (CLit.u64 0x0000000000000007#64))))
            (CStmt.seq
              (CStmt.arrSet
                "state"
                (CExpr.lit (CLit.u64 0x000000000000000c#64))
                (CExpr.uadd (CExpr.var "counter") (CExpr.var "b")))
              (CStmt.seq
                (CStmt.arrSet
                  "state"
                  (CExpr.lit (CLit.u64 0x000000000000000d#64))
                  (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000000#64))))
                (CStmt.seq
                  (CStmt.arrSet
                    "state"
                    (CExpr.lit (CLit.u64 0x000000000000000e#64))
                    (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000001#64))))
                  (CStmt.seq
                    (CStmt.arrSet
                      "state"
                      (CExpr.lit (CLit.u64 0x000000000000000f#64))
                      (CExpr.idxu "nonce" (CExpr.lit (CLit.u64 0x0000000000000002#64))))
                    (CStmt.seq
                      (CStmt.callProg "s" "chacha20_block" ["state"])
                      (CStmt.seq
                        (CStmt.let_
                          "ntail"
                          (CType.u 64)
                          (CExpr.usub (CExpr.var "nwords") (CExpr.u64ofU32 (CExpr.var "off"))))
                        (CStmt.seq
                          (CStmt.let_ "i" (CType.u 32) (CExpr.lit (CLit.u32 0x00000000#32)))
                          (CStmt.while_
                            (CExpr.ult (CExpr.u64ofU32 (CExpr.var "i")) (CExpr.var "ntail"))
                            (CStmt.seq
                              (CStmt.arrSet
                                "msg"
                                (CExpr.u64ofU32 (CExpr.uadd (CExpr.var "off") (CExpr.var "i")))
                                (CExpr.bxor
                                  (CExpr.idxu
                                    "msg"
                                    (CExpr.u64ofU32
                                      (CExpr.uadd (CExpr.var "off") (CExpr.var "i"))))
                                  (CExpr.idxu "s" (CExpr.u64ofU32 (CExpr.var "i")))))
                              (CStmt.assign
                                "i"
                                (CExpr.uadd
                                  (CExpr.var "i")
                                  (CExpr.lit (CLit.u32 0x00000001#32)))))))))))))))))))))))))

/-- Canonical CoreIR for `tests/c/chacha20_encrypt.c`. -/
def chacha20EncryptFunc : Func :=
  ⟨"chacha20_encrypt",
   [{ name := "key", ty := .array (.u 32) 8, role := .sharedBorrow },
    { name := "counter", ty := .u 32, role := .owned },
    { name := "nonce", ty := .array (.u 32) 3, role := .sharedBorrow },
    { name := "msg", ty := .array (.u 32) 4096, role := .mutBorrow 0 },
    { name := "nwords", ty := .u 64, role := .owned }],
   .array (.u 32) 4096,
   .seq (.let_ "b" (.u 32) (u32lit 0))
   (.seq (.let_ "off" (.u 64) (u64lit 0))
   (.seq (.let_ "i" (.u 64) (u64lit 0))
   (.seq (.let_ "st" (.array (.u 32) 16)
            (.lit (.arr32 (List.replicate 16 0))))
   (.seq outerWhileFrag
   (.seq (.let_ "ntail" (.u 64)
             (.usub (.var "nwords") (.var "off")))
   (.seq (.if_ (.une (.var "ntail") (u64lit 0)) tailFrag .skip)
         (.return_ (.var "msg"))))))))⟩

/-! ## Pure forward model -/

/-- Block state setup as a word list: constants, key words,
    `counter + b` (u32 wrap, matching the C), nonce words. -/
def encSetup (key : List (BitVec 32)) (counter : BitVec 32) (b : Nat)
    (nonce : List (BitVec 32)) : List (BitVec 32) :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
    (key.take 8) ++
    [counter + BitVec.ofNat 32 b] ++
    (nonce.take 3)

/-- The setup always builds exactly 16 words. -/
theorem encSetup_length (key : List (BitVec 32)) (counter : BitVec 32)
    (b : Nat) (nonce : List (BitVec 32))
    (hk : 8 ≤ key.length) (hn : 3 ≤ nonce.length) :
    (encSetup key counter b nonce).length = 16 := by
  simp [encSetup, List.length_take]
  omega

/-- Xor `n` keystream words into `msg` at `off` (out-of-range reads
    keep the old word via `getD`; unreachable under the length
    hypotheses the forward checks). -/
def encXor (msg : List (BitVec 32)) (off : Nat)
    (s : List (BitVec 32)) : Nat → List (BitVec 32)
  | 0 => msg
  | n+1 =>
    ((encXor msg off s n).set (off + n)
      (((encXor msg off s n)[off + n]?.getD 0) ^^^ (s[n]?.getD 0)))

/-- Unfolding the last xor step (definitional). -/
theorem encXor_succ (msg : List (BitVec 32)) (off : Nat)
    (s : List (BitVec 32)) (n : Nat) :
    encXor msg off s (n + 1) =
      ((encXor msg off s n).set (off + n)
        (((encXor msg off s n)[off + n]?.getD 0) ^^^ (s[n]?.getD 0))) :=
  rfl

/-- Xor keeps the message length. -/
theorem encXor_length (msg : List (BitVec 32)) (off : Nat)
    (s : List (BitVec 32)) (n : Nat) :
    (encXor msg off s n).length = msg.length := by
  induction n generalizing msg with
  | zero => rfl
  | succ k ih => simp [encXor, ih, List.length_set]

/-- Value-level forward for `chacha20_encrypt`: fuel-threaded block
    loop mirroring the evaluator (K5/M8 precedent). Up-front length
    checks (`OOB` below the key/nonce/message bounds); each full
    block runs the K4 forward and xors 16 words; the tail xors the
    remainder. Zero fuel is loud. -/
def chacha20EncryptFwd (key : List (BitVec 32)) (counter : BitVec 32)
    (nonce msg : List (BitVec 32)) (nwords : BitVec 64) (F : Nat) :
    Result Value :=
  match F with
  | 0 => .error .AssertFail
  | F+1 =>
    if 8 ≤ key.length ∧ 3 ≤ nonce.length ∧ nwords.toNat ≤ msg.length then
      match encLoopFwd key counter 0 nonce msg 0 nwords.toNat F with
      | .error e => .error e
      | .ok m => .ok (.arr32 m)
    else .error .OOB
where
  encLoopFwd (key : List (BitVec 32)) (counter : BitVec 32) (b : Nat)
      (nonce msg : List (BitVec 32)) (off nwords : Nat) : Nat →
      Result (List (BitVec 32))
    | 0 => .error .AssertFail
    | F+1 =>
      if off + 16 < nwords + 1 then
        match chachaBlockFwd (encSetup key counter b nonce) with
        | .error e => .error e
        | .ok (.arr32 s) =>
          encLoopFwd key counter (b + 1) nonce
            (encXor msg off s 16) (off + 16) nwords F
        | .ok _ => .error .AssertFail
      else
        let ntail := nwords - off
        if ntail = 0 then .ok msg
        else
          match chachaBlockFwd (encSetup key counter b nonce) with
          | .error e => .error e
          | .ok (.arr32 s) => .ok (encXor msg off s ntail)
          | .ok _ => .error .AssertFail

/-- Fuel-free stream encryption (structural recursion on the remaining
    word count): the reference the rendered forward and the spec stub
    share; the fuel-threaded `chacha20EncryptFwd` is proved equal to it
    at sufficient fuel (K6b). -/
def chacha20EncryptList (key : List (BitVec 32)) (counter : BitVec 32)
    (nonce msg : List (BitVec 32)) (nwords off : Nat) (b : Nat) :
    Result (List (BitVec 32)) :=
  if 8 ≤ key.length ∧ 3 ≤ nonce.length ∧ nwords ≤ msg.length then
    if off + 16 < nwords + 1 then
      match chachaBlockFwd (encSetup key counter b nonce) with
      | .error e => .error e
      | .ok (.arr32 s) =>
        chacha20EncryptList key counter nonce
          (encXor msg off s 16) nwords (off + 16) (b + 1)
      | .ok _ => .error .AssertFail
    else
      let ntail := nwords - off
      if ntail = 0 then .ok msg
      else
        match chachaBlockFwd (encSetup key counter b nonce) with
        | .error e => .error e
        | .ok (.arr32 s) => .ok (encXor msg off s ntail)
        | .ok _ => .error .AssertFail
  else .error .OOB
termination_by nwords - off

/-- Program for the stream cipher: the encrypt entry plus the admitted
    K4 block leaf (call resolution by name). -/
def chacha20EncryptProg : Prog := [chacha20EncryptFunc, chachaBlockFunc]

/-- Canonical encrypt env: `st`, `i`, `off`, `b` locals over the five
    params (K5 `mkInitEnv` precedent). `bN`/`offN` are the Nat values,
    `bB`/`i` the stored words. -/
def mkEncEnv (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) : Env :=
  [("st", .arr32 st), ("i", .u64 i),
   ("off", .u64 (BitVec.ofNat 64 offN)), ("b", .u32 bB),
   ("key", .arr32 key), ("counter", .u32 counter),
   ("nonce", .arr32 nonce), ("msg", .arr32 msg),
   ("nwords", .u64 nwords)]

theorem mkEncEnv_st (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "st" = some (.arr32 st) := by
  simp [mkEncEnv, envLookup]

theorem mkEncEnv_i (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "i" = some (.u64 i) := by
  simp [mkEncEnv, envLookup, show ("i" : String) ≠ "st" by decide]

theorem mkEncEnv_off (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "off" = some (.u64 (BitVec.ofNat 64 offN)) := by
  simp [mkEncEnv, envLookup, show ("off" : String) ≠ "st" by decide,
    show ("off" : String) ≠ "i" by decide]

theorem mkEncEnv_b (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "b" = some (.u32 bB) := by
  simp [mkEncEnv, envLookup, show ("b" : String) ≠ "st" by decide,
    show ("b" : String) ≠ "i" by decide,
    show ("b" : String) ≠ "off" by decide]

theorem mkEncEnv_key (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "key" = some (.arr32 key) := by
  simp [mkEncEnv, envLookup, show ("key" : String) ≠ "st" by decide,
    show ("key" : String) ≠ "i" by decide,
    show ("key" : String) ≠ "off" by decide,
    show ("key" : String) ≠ "b" by decide]

theorem mkEncEnv_counter (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "counter" = some (.u32 counter) := by
  simp [mkEncEnv, envLookup, show ("counter" : String) ≠ "st" by decide,
    show ("counter" : String) ≠ "i" by decide,
    show ("counter" : String) ≠ "off" by decide,
    show ("counter" : String) ≠ "b" by decide,
    show ("counter" : String) ≠ "key" by decide]

theorem mkEncEnv_nonce (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "nonce" = some (.arr32 nonce) := by
  simp [mkEncEnv, envLookup, show ("nonce" : String) ≠ "st" by decide,
    show ("nonce" : String) ≠ "i" by decide,
    show ("nonce" : String) ≠ "off" by decide,
    show ("nonce" : String) ≠ "b" by decide,
    show ("nonce" : String) ≠ "key" by decide,
    show ("nonce" : String) ≠ "counter" by decide]

theorem mkEncEnv_msg (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "msg" = some (.arr32 msg) := by
  simp [mkEncEnv, envLookup, show ("msg" : String) ≠ "st" by decide,
    show ("msg" : String) ≠ "i" by decide,
    show ("msg" : String) ≠ "off" by decide,
    show ("msg" : String) ≠ "b" by decide,
    show ("msg" : String) ≠ "key" by decide,
    show ("msg" : String) ≠ "counter" by decide,
    show ("msg" : String) ≠ "nonce" by decide]

theorem mkEncEnv_nwords (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envLookup (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "nwords" = some (.u64 nwords) := by
  simp [mkEncEnv, envLookup, show ("nwords" : String) ≠ "st" by decide,
    show ("nwords" : String) ≠ "i" by decide,
    show ("nwords" : String) ≠ "off" by decide,
    show ("nwords" : String) ≠ "b" by decide,
    show ("nwords" : String) ≠ "key" by decide,
    show ("nwords" : String) ≠ "counter" by decide,
    show ("nwords" : String) ≠ "nonce" by decide,
    show ("nwords" : String) ≠ "msg" by decide]

theorem mkEncEnv_update_st (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st l' : List (BitVec 32)) :
    envUpdate (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "st" (.arr32 l') =
      some (mkEncEnv key counter bB nonce msg nwords bN offN i l') := by
  simp [mkEncEnv, envUpdate]

theorem mkEncEnv_update_i (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i i' : BitVec 64)
    (st : List (BitVec 32)) :
    envUpdate (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "i" (.u64 i') =
      some (mkEncEnv key counter bB nonce msg nwords bN offN i' st) := by
  simp [mkEncEnv, envUpdate, show ("i" : String) ≠ "st" by decide]

theorem mkEncEnv_update_off (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN offN' : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envUpdate (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "off" (.u64 (BitVec.ofNat 64 offN')) =
      some (mkEncEnv key counter bB nonce msg nwords bN offN' i st) := by
  simp [mkEncEnv, envUpdate, show ("off" : String) ≠ "st" by decide,
    show ("off" : String) ≠ "i" by decide]

theorem mkEncEnv_update_b (key : List (BitVec 32)) (counter : BitVec 32)
    (bB bB' : BitVec 32) (nonce msg : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envUpdate (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "b" (.u32 bB') =
      some (mkEncEnv key counter bB' nonce msg nwords bN offN i st) := by
  simp [mkEncEnv, envUpdate, show ("b" : String) ≠ "st" by decide,
    show ("b" : String) ≠ "i" by decide,
    show ("b" : String) ≠ "off" by decide]

theorem mkEncEnv_update_msg (key : List (BitVec 32)) (counter : BitVec 32)
    (bB : BitVec 32) (nonce msg msg' : List (BitVec 32))
    (nwords : BitVec 64) (bN offN : Nat) (i : BitVec 64)
    (st : List (BitVec 32)) :
    envUpdate (mkEncEnv key counter bB nonce msg nwords bN offN i st)
      "msg" (.arr32 msg') =
      some (mkEncEnv key counter bB nonce msg' nwords bN offN i st) := by
  simp [mkEncEnv, envUpdate, show ("msg" : String) ≠ "st" by decide,
    show ("msg" : String) ≠ "i" by decide,
    show ("msg" : String) ≠ "off" by decide,
    show ("msg" : String) ≠ "b" by decide,
    show ("msg" : String) ≠ "key" by decide,
    show ("msg" : String) ≠ "counter" by decide,
    show ("msg" : String) ≠ "nonce" by decide]

/-- Program-level `arrSet` (K6 analogue of `revVecSet`). -/
theorem encArrSet (prog : Prog) (F : Nat) (x : String) (ie ve : CExpr)
    (ρ : Env) (i : BitVec 64) (xv : BitVec 32)
    (l : List (BitVec 32)) (w : BitVec 32) (ρ' : Env)
    (hi : evalExpr ie ρ = .ok (.u64 i))
    (hv : evalExpr ve ρ = .ok (.u32 xv))
    (harr : envLookup ρ x = some (.arr32 l))
    (hget : l[i.toNat]? = some w)
    (hu : envUpdate ρ x (.arr32 (l.set i.toNat xv)) = some ρ') :
    evalProgStmt prog F (.arrSet x ie ve) ρ = .ok (ρ', .fellThrough) := by
  simpa [evalProgStmt] using
    (evalStmtFuel_arrSet F x ie ve ρ i xv l w ρ' hi hv harr hget hu)

/-- The 16-store chain is exactly `encSetup`. -/
theorem setupChain_eq_encSetup (st key : List (BitVec 32))
    (counter bB : BitVec 32) (b : Nat) (hbN : bB.toNat = b)
    (nonce : List (BitVec 32))
    (hk8 : 8 ≤ key.length) (hn3 : 3 ≤ nonce.length)
    (hst16 : st.length = 16) :
    ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]).set 15 nonce[2]) =
      encSetup key counter b nonce := by
  have hkj0 : 0 < key.length := by omega
  have hkj1 : 1 < key.length := by omega
  have hkj2 : 2 < key.length := by omega
  have hkj3 : 3 < key.length := by omega
  have hkj4 : 4 < key.length := by omega
  have hkj5 : 5 < key.length := by omega
  have hkj6 : 6 < key.length := by omega
  have hkj7 : 7 < key.length := by omega
  have hnj0 : 0 < nonce.length := by omega
  have hnj1 : 1 < nonce.length := by omega
  have hnj2 : 2 < nonce.length := by omega
  have hbB : BitVec.ofNat 32 b = bB := by rw [← hbN]; simp
  have hlen : (((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]).set 15 nonce[2])).length = 16 := by simp [List.length_set, hst16]
  have henc : (encSetup key counter b nonce).length = 16 :=
    encSetup_length key counter b nonce hk8 hn3
  apply List.ext_getElem?
  intro i
  by_cases hi16 : i < 16
  · by_cases h0 : i = 0
    · subst h0
      have hbnd0 : 0 < (encSetup key counter b nonce).length := by omega
      simp_all [encSetup]
    · by_cases h1 : i = 1
      · subst h1
        have hbnd1 : 1 < (encSetup key counter b nonce).length := by omega
        simp_all [encSetup]
      · by_cases h2 : i = 2
        · subst h2
          have hbnd2 : 2 < (encSetup key counter b nonce).length := by omega
          simp_all [encSetup]
        · by_cases h3 : i = 3
          · subst h3
            have hbnd3 : 3 < (encSetup key counter b nonce).length := by omega
            simp_all [encSetup]
          · by_cases h4 : i = 4
            · subst h4
              have hbnd4 : 4 < (encSetup key counter b nonce).length := by omega
              simp_all [encSetup]
            · by_cases h5 : i = 5
              · subst h5
                have hbnd5 : 5 < (encSetup key counter b nonce).length := by omega
                simp_all [encSetup]
              · by_cases h6 : i = 6
                · subst h6
                  have hbnd6 : 6 < (encSetup key counter b nonce).length := by omega
                  simp_all [encSetup]
                · by_cases h7 : i = 7
                  · subst h7
                    have hbnd7 : 7 < (encSetup key counter b nonce).length := by omega
                    simp_all [encSetup]
                  · by_cases h8 : i = 8
                    · subst h8
                      have hbnd8 : 8 < (encSetup key counter b nonce).length := by omega
                      simp_all [encSetup]
                    · by_cases h9 : i = 9
                      · subst h9
                        have hbnd9 : 9 < (encSetup key counter b nonce).length := by omega
                        simp_all [encSetup]
                      · by_cases h10 : i = 10
                        · subst h10
                          have hbnd10 : 10 < (encSetup key counter b nonce).length := by omega
                          simp_all [encSetup]
                        · by_cases h11 : i = 11
                          · subst h11
                            have hbnd11 : 11 < (encSetup key counter b nonce).length := by omega
                            simp_all [encSetup]
                          · by_cases h12 : i = 12
                            · subst h12
                              have hbnd12 : 12 < (encSetup key counter b nonce).length := by omega
                              simp_all [encSetup]
                            · by_cases h13 : i = 13
                              · subst h13
                                have hbnd13 : 13 < (encSetup key counter b nonce).length := by omega
                                simp_all [encSetup]
                              · by_cases h14 : i = 14
                                · subst h14
                                  have hbnd14 : 14 < (encSetup key counter b nonce).length := by omega
                                  simp_all [encSetup]
                                · by_cases h15 : i = 15
                                  · subst h15
                                    have hbnd15 : 15 < (encSetup key counter b nonce).length := by omega
                                    simp_all [encSetup]
                                  · have hfalse : False := by omega
                                    exact False.elim hfalse
  · have e1 : (((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]).set 15 nonce[2]))[i]? = none :=
      List.getElem?_eq_none (by omega)
    have e2 : (encSetup key counter b nonce)[i]? = none :=
      List.getElem?_eq_none (by omega)
    rw [e1, e2]

/-- Lookup skips a prefix of stale bindings (old `s` keystreams,
    the `ntail` let): the workhorse for call-in-loop threading, where
    `callRet` accumulates one `s` binding per iteration. -/
theorem chainLookup (pre : Env) (ρ : Env) (x : String) (v : Value)
    (hrest : ∀ p ∈ pre, p.1 = "s" ∨ p.1 = "ntail")
    (hx : x ≠ "s" ∧ x ≠ "ntail")
    (h : envLookup ρ x = some v) :
    envLookup (pre ++ ρ) x = some v := by
  induction pre with
  | nil => exact h
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    have hk : k ≠ x := by
      have hm : (k, w) ∈ (k, w) :: tl := List.mem_cons_self
      have h2 : ((k, w)).1 ≠ x := by
        rcases hrest (k, w) hm with h' | h'
        · rw [h']; exact Ne.symm hx.1
        · rw [h']; exact Ne.symm hx.2
      exact h2
    have hkx : x ≠ k := Ne.symm hk
    have ih' := ih (fun p hp => hrest p (List.mem_cons_of_mem _ hp))
    simp only [List.cons_append, envLookup, hkx]
    exact ih'

/-- Update traverses a stale-binding prefix in place. -/
theorem chainUpdate (pre : Env) (ρ : Env) (x : String) (v : Value)
    (ρ' : Env)
    (hrest : ∀ p ∈ pre, p.1 = "s" ∨ p.1 = "ntail")
    (hx : x ≠ "s" ∧ x ≠ "ntail")
    (hu : envUpdate ρ x v = some ρ') :
    envUpdate (pre ++ ρ) x v = some (pre ++ ρ') := by
  induction pre with
  | nil => exact hu
  | cons hd tl ih =>
    obtain ⟨k, w⟩ := hd
    have hk : k ≠ x := by
      have hm : (k, w) ∈ (k, w) :: tl := List.mem_cons_self
      have h2 : ((k, w)).1 ≠ x := by
        rcases hrest (k, w) hm with h' | h'
        · rw [h']; exact Ne.symm hx.1
        · rw [h']; exact Ne.symm hx.2
      exact h2
    have hkx : x ≠ k := Ne.symm hk
    have ih' := ih (fun p hp => hrest p (List.mem_cons_of_mem _ hp))
    simp only [List.cons_append, envUpdate_miss _ _ _ _ _ hkx, ih']

/-- The 16 setup stores run straight-line, leaving `st` holding
-- exactly `encSetup` (canonical env in, canonical env out). Each
-- store threads through `encArrSet`; the closing rewrite is the
-- set-chain/`encSetup` bridge below. -/
theorem setupFrag_correct (prog : Prog) (F : Nat)
    (key : List (BitVec 32)) (counter : BitVec 32) (bB : BitVec 32)
    (b : Nat) (hbN : bB.toNat = b)
    (nonce msg : List (BitVec 32)) (nwords : BitVec 64)
    (bN offN : Nat) (iB : BitVec 64) (st : List (BitVec 32))
    (pre : Env) (hpre : ∀ p ∈ pre, p.1 = "s" ∨ p.1 = "ntail")
    (hk8 : 8 ≤ key.length) (hn3 : 3 ≤ nonce.length)
    (hst16 : st.length = 16) :
    ∃ ρ', evalProgStmt prog F setupFrag
      (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB st) =
      .ok (ρ', .fellThrough) ∧
      ρ' = pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB
        (encSetup key counter b nonce) := by
  have hkj0 : 0 < key.length := by omega
  have hkj1 : 1 < key.length := by omega
  have hkj2 : 2 < key.length := by omega
  have hkj3 : 3 < key.length := by omega
  have hkj4 : 4 < key.length := by omega
  have hkj5 : 5 < key.length := by omega
  have hkj6 : 6 < key.length := by omega
  have hkj7 : 7 < key.length := by omega
  have hnj0 : 0 < nonce.length := by omega
  have hnj1 : 1 < nonce.length := by omega
  have hnj2 : 2 < nonce.length := by omega
  have hknat0 : (BitVec.ofNat 64 0).toNat = 0 := ofNat64_toNat 0 (by omega)
  have hi0 : evalExpr (u64lit 0) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB st) = .ok (.u64 (BitVec.ofNat 64 0)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv0 : evalExpr (u32lit 0x61707865) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB st) = .ok (.u32 (BitVec.ofNat 32 0x61707865)) := by
      simp only [u32lit, evalExpr, litVal]
  have ha0 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB st)
  have hlen0 : (st).length = 16 := hst16
  have hlt0 : 0 < (st).length := by omega
  have hg0 : (st)[0]? = some (st)[0] := List.getElem?_eq_getElem hlt0
  have hu0 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (st) ((st).set (BitVec.ofNat 64 0).toNat (BitVec.ofNat 32 0x61707865)))
  rw [hknat0] at hu0
  have hs0 := encArrSet prog F "st" (u64lit 0) (u32lit 0x61707865) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB st) (BitVec.ofNat 64 0) (BitVec.ofNat 32 0x61707865) (st) (((st))[0]) _ hi0 hv0 ha0 hg0 hu0
  have hknat1 : (BitVec.ofNat 64 1).toNat = 1 := ofNat64_toNat 1 (by omega)
  have hi1 : evalExpr (u64lit 1) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (st.set 0 (BitVec.ofNat 32 0x61707865))) = .ok (.u64 (BitVec.ofNat 64 1)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv1 : evalExpr (u32lit 0x3320646e) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (st.set 0 (BitVec.ofNat 32 0x61707865))) = .ok (.u32 (BitVec.ofNat 32 0x3320646e)) := by
      simp only [u32lit, evalExpr, litVal]
  have ha1 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (st.set 0 (BitVec.ofNat 32 0x61707865)))
  have hlen1 : ((st.set 0 (BitVec.ofNat 32 0x61707865))).length = 16 := by simp [List.length_set, hlen0]
  have hlt1 : 1 < ((st.set 0 (BitVec.ofNat 32 0x61707865))).length := by omega
  have hg1 : ((st.set 0 (BitVec.ofNat 32 0x61707865)))[1]? = some ((st.set 0 (BitVec.ofNat 32 0x61707865)))[1] := List.getElem?_eq_getElem hlt1
  have hu1 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((st.set 0 (BitVec.ofNat 32 0x61707865))) (((st.set 0 (BitVec.ofNat 32 0x61707865))).set (BitVec.ofNat 64 1).toNat (BitVec.ofNat 32 0x3320646e)))
  rw [hknat1] at hu1
  have hs1 := encArrSet prog F "st" (u64lit 1) (u32lit 0x3320646e) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (st.set 0 (BitVec.ofNat 32 0x61707865))) (BitVec.ofNat 64 1) (BitVec.ofNat 32 0x3320646e) ((st.set 0 (BitVec.ofNat 32 0x61707865))) ((((st.set 0 (BitVec.ofNat 32 0x61707865))))[1]) _ hi1 hv1 ha1 hg1 hu1
  have hknat2 : (BitVec.ofNat 64 2).toNat = 2 := ofNat64_toNat 2 (by omega)
  have hi2 : evalExpr (u64lit 2) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))) = .ok (.u64 (BitVec.ofNat 64 2)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv2 : evalExpr (u32lit 0x79622d32) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))) = .ok (.u32 (BitVec.ofNat 32 0x79622d32)) := by
      simp only [u32lit, evalExpr, litVal]
  have ha2 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)))
  have hlen2 : (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))).length = 16 := by simp [List.length_set, hlen1]
  have hlt2 : 2 < (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))).length := by omega
  have hg2 : (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)))[2]? = some (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)))[2] := List.getElem?_eq_getElem hlt2
  have hu2 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))) ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))).set (BitVec.ofNat 64 2).toNat (BitVec.ofNat 32 0x79622d32)))
  rw [hknat2] at hu2
  have hs2 := encArrSet prog F "st" (u64lit 2) (u32lit 0x79622d32) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))) (BitVec.ofNat 64 2) (BitVec.ofNat 32 0x79622d32) (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))) (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e))))[2]) _ hi2 hv2 ha2 hg2 hu2
  have hknat3 : (BitVec.ofNat 64 3).toNat = 3 := ofNat64_toNat 3 (by omega)
  have hi3 : evalExpr (u64lit 3) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))) = .ok (.u64 (BitVec.ofNat 64 3)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv3 : evalExpr (u32lit 0x6b206574) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))) = .ok (.u32 (BitVec.ofNat 32 0x6b206574)) := by
      simp only [u32lit, evalExpr, litVal]
  have ha3 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)))
  have hlen3 : ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))).length = 16 := by simp [List.length_set, hlen2]
  have hlt3 : 3 < ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))).length := by omega
  have hg3 : ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)))[3]? = some ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)))[3] := List.getElem?_eq_getElem hlt3
  have hu3 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))) (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))).set (BitVec.ofNat 64 3).toNat (BitVec.ofNat 32 0x6b206574)))
  rw [hknat3] at hu3
  have hs3 := encArrSet prog F "st" (u64lit 3) (u32lit 0x6b206574) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))) (BitVec.ofNat 64 3) (BitVec.ofNat 32 0x6b206574) ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))) ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32))))[3]) _ hi3 hv3 ha3 hg3 hu3
  have hknat4 : (BitVec.ofNat 64 4).toNat = 4 := ofNat64_toNat 4 (by omega)
  have hi4 : evalExpr (u64lit 4) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))) = .ok (.u64 (BitVec.ofNat 64 4)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv4 : evalExpr (keyAt 0) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))) = .ok (.u32 key[0]) := by
      have hkj64 : (BitVec.ofNat 64 0).toNat = 0 := ofNat64_toNat 0 (by omega)
      have hget : key[0]? = some key[0] := List.getElem?_eq_getElem hkj0
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha4 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)))
  have hlen4 : (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))).length = 16 := by simp [List.length_set, hlen3]
  have hlt4 : 4 < (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))).length := by omega
  have hg4 : (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)))[4]? = some (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)))[4] := List.getElem?_eq_getElem hlt4
  have hu4 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))) ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))).set (BitVec.ofNat 64 4).toNat key[0]))
  rw [hknat4] at hu4
  have hs4 := encArrSet prog F "st" (u64lit 4) (keyAt 0) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))) (BitVec.ofNat 64 4) key[0] (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))) (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574))))[4]) _ hi4 hv4 ha4 hg4 hu4
  have hknat5 : (BitVec.ofNat 64 5).toNat = 5 := ofNat64_toNat 5 (by omega)
  have hi5 : evalExpr (u64lit 5) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])) = .ok (.u64 (BitVec.ofNat 64 5)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv5 : evalExpr (keyAt 1) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])) = .ok (.u32 key[1]) := by
      have hkj64 : (BitVec.ofNat 64 1).toNat = 1 := ofNat64_toNat 1 (by omega)
      have hget : key[1]? = some key[1] := List.getElem?_eq_getElem hkj1
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha5 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]))
  have hlen5 : ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])).length = 16 := by simp [List.length_set, hlen4]
  have hlt5 : 5 < ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])).length := by omega
  have hg5 : ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]))[5]? = some ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]))[5] := List.getElem?_eq_getElem hlt5
  have hu5 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])) (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])).set (BitVec.ofNat 64 5).toNat key[1]))
  rw [hknat5] at hu5
  have hs5 := encArrSet prog F "st" (u64lit 5) (keyAt 1) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])) (BitVec.ofNat 64 5) key[1] ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])) ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0])))[5]) _ hi5 hv5 ha5 hg5 hu5
  have hknat6 : (BitVec.ofNat 64 6).toNat = 6 := ofNat64_toNat 6 (by omega)
  have hi6 : evalExpr (u64lit 6) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])) = .ok (.u64 (BitVec.ofNat 64 6)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv6 : evalExpr (keyAt 2) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])) = .ok (.u32 key[2]) := by
      have hkj64 : (BitVec.ofNat 64 2).toNat = 2 := ofNat64_toNat 2 (by omega)
      have hget : key[2]? = some key[2] := List.getElem?_eq_getElem hkj2
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha6 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]))
  have hlen6 : (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])).length = 16 := by simp [List.length_set, hlen5]
  have hlt6 : 6 < (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])).length := by omega
  have hg6 : (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]))[6]? = some (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]))[6] := List.getElem?_eq_getElem hlt6
  have hu6 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])) ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])).set (BitVec.ofNat 64 6).toNat key[2]))
  rw [hknat6] at hu6
  have hs6 := encArrSet prog F "st" (u64lit 6) (keyAt 2) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])) (BitVec.ofNat 64 6) key[2] (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])) (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1])))[6]) _ hi6 hv6 ha6 hg6 hu6
  have hknat7 : (BitVec.ofNat 64 7).toNat = 7 := ofNat64_toNat 7 (by omega)
  have hi7 : evalExpr (u64lit 7) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])) = .ok (.u64 (BitVec.ofNat 64 7)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv7 : evalExpr (keyAt 3) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])) = .ok (.u32 key[3]) := by
      have hkj64 : (BitVec.ofNat 64 3).toNat = 3 := ofNat64_toNat 3 (by omega)
      have hget : key[3]? = some key[3] := List.getElem?_eq_getElem hkj3
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha7 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]))
  have hlen7 : ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])).length = 16 := by simp [List.length_set, hlen6]
  have hlt7 : 7 < ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])).length := by omega
  have hg7 : ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]))[7]? = some ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]))[7] := List.getElem?_eq_getElem hlt7
  have hu7 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])) (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])).set (BitVec.ofNat 64 7).toNat key[3]))
  rw [hknat7] at hu7
  have hs7 := encArrSet prog F "st" (u64lit 7) (keyAt 3) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])) (BitVec.ofNat 64 7) key[3] ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])) ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2])))[7]) _ hi7 hv7 ha7 hg7 hu7
  have hknat8 : (BitVec.ofNat 64 8).toNat = 8 := ofNat64_toNat 8 (by omega)
  have hi8 : evalExpr (u64lit 8) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])) = .ok (.u64 (BitVec.ofNat 64 8)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv8 : evalExpr (keyAt 4) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])) = .ok (.u32 key[4]) := by
      have hkj64 : (BitVec.ofNat 64 4).toNat = 4 := ofNat64_toNat 4 (by omega)
      have hget : key[4]? = some key[4] := List.getElem?_eq_getElem hkj4
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha8 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]))
  have hlen8 : (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])).length = 16 := by simp [List.length_set, hlen7]
  have hlt8 : 8 < (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])).length := by omega
  have hg8 : (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]))[8]? = some (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]))[8] := List.getElem?_eq_getElem hlt8
  have hu8 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])) ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])).set (BitVec.ofNat 64 8).toNat key[4]))
  rw [hknat8] at hu8
  have hs8 := encArrSet prog F "st" (u64lit 8) (keyAt 4) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])) (BitVec.ofNat 64 8) key[4] (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])) (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3])))[8]) _ hi8 hv8 ha8 hg8 hu8
  have hknat9 : (BitVec.ofNat 64 9).toNat = 9 := ofNat64_toNat 9 (by omega)
  have hi9 : evalExpr (u64lit 9) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])) = .ok (.u64 (BitVec.ofNat 64 9)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv9 : evalExpr (keyAt 5) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])) = .ok (.u32 key[5]) := by
      have hkj64 : (BitVec.ofNat 64 5).toNat = 5 := ofNat64_toNat 5 (by omega)
      have hget : key[5]? = some key[5] := List.getElem?_eq_getElem hkj5
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha9 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]))
  have hlen9 : ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])).length = 16 := by simp [List.length_set, hlen8]
  have hlt9 : 9 < ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])).length := by omega
  have hg9 : ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]))[9]? = some ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]))[9] := List.getElem?_eq_getElem hlt9
  have hu9 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])) (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])).set (BitVec.ofNat 64 9).toNat key[5]))
  rw [hknat9] at hu9
  have hs9 := encArrSet prog F "st" (u64lit 9) (keyAt 5) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])) (BitVec.ofNat 64 9) key[5] ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])) ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4])))[9]) _ hi9 hv9 ha9 hg9 hu9
  have hknat10 : (BitVec.ofNat 64 10).toNat = 10 := ofNat64_toNat 10 (by omega)
  have hi10 : evalExpr (u64lit 10) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])) = .ok (.u64 (BitVec.ofNat 64 10)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv10 : evalExpr (keyAt 6) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])) = .ok (.u32 key[6]) := by
      have hkj64 : (BitVec.ofNat 64 6).toNat = 6 := ofNat64_toNat 6 (by omega)
      have hget : key[6]? = some key[6] := List.getElem?_eq_getElem hkj6
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha10 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]))
  have hlen10 : (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])).length = 16 := by simp [List.length_set, hlen9]
  have hlt10 : 10 < (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])).length := by omega
  have hg10 : (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]))[10]? = some (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]))[10] := List.getElem?_eq_getElem hlt10
  have hu10 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])) ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])).set (BitVec.ofNat 64 10).toNat key[6]))
  rw [hknat10] at hu10
  have hs10 := encArrSet prog F "st" (u64lit 10) (keyAt 6) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])) (BitVec.ofNat 64 10) key[6] (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])) (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5])))[10]) _ hi10 hv10 ha10 hg10 hu10
  have hknat11 : (BitVec.ofNat 64 11).toNat = 11 := ofNat64_toNat 11 (by omega)
  have hi11 : evalExpr (u64lit 11) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])) = .ok (.u64 (BitVec.ofNat 64 11)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv11 : evalExpr (keyAt 7) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])) = .ok (.u32 key[7]) := by
      have hkj64 : (BitVec.ofNat 64 7).toNat = 7 := ofNat64_toNat 7 (by omega)
      have hget : key[7]? = some key[7] := List.getElem?_eq_getElem hkj7
      have hkey := chainLookup pre _ "key" _ hpre (by decide) (mkEncEnv_key key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]))
      simp only [evalExpr, keyAt, u64lit, litVal, hkey, hkj64, hget]
  have ha11 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]))
  have hlen11 : ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])).length = 16 := by simp [List.length_set, hlen10]
  have hlt11 : 11 < ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])).length := by omega
  have hg11 : ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]))[11]? = some ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]))[11] := List.getElem?_eq_getElem hlt11
  have hu11 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])) (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])).set (BitVec.ofNat 64 11).toNat key[7]))
  rw [hknat11] at hu11
  have hs11 := encArrSet prog F "st" (u64lit 11) (keyAt 7) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])) (BitVec.ofNat 64 11) key[7] ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])) ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6])))[11]) _ hi11 hv11 ha11 hg11 hu11
  have hknat12 : (BitVec.ofNat 64 12).toNat = 12 := ofNat64_toNat 12 (by omega)
  have hi12 : evalExpr (u64lit 12) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])) = .ok (.u64 (BitVec.ofNat 64 12)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv12 : evalExpr (.uadd (.var "counter") (.var "b")) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])) = .ok (.u32 (counter + bB)) := by
      have hcounter := chainLookup pre _ "counter" _ hpre (by decide) (mkEncEnv_counter key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]))
      have hb := chainLookup pre _ "b" _ hpre (by decide) (mkEncEnv_b key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]))
      simp only [evalExpr, hcounter, hb]
  have ha12 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]))
  have hlen12 : (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])).length = 16 := by simp [List.length_set, hlen11]
  have hlt12 : 12 < (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])).length := by omega
  have hg12 : (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]))[12]? = some (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]))[12] := List.getElem?_eq_getElem hlt12
  have hu12 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])) ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])).set (BitVec.ofNat 64 12).toNat (counter + bB)))
  rw [hknat12] at hu12
  have hs12 := encArrSet prog F "st" (u64lit 12) (.uadd (.var "counter") (.var "b")) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])) (BitVec.ofNat 64 12) (counter + bB) (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])) (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7])))[12]) _ hi12 hv12 ha12 hg12 hu12
  have hknat13 : (BitVec.ofNat 64 13).toNat = 13 := ofNat64_toNat 13 (by omega)
  have hi13 : evalExpr (u64lit 13) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))) = .ok (.u64 (BitVec.ofNat 64 13)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv13 : evalExpr (nonceAt 0) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))) = .ok (.u32 nonce[0]) := by
      have hkj64 : (BitVec.ofNat 64 0).toNat = 0 := ofNat64_toNat 0 (by omega)
      have hget : nonce[0]? = some nonce[0] := List.getElem?_eq_getElem hnj0
      have hnonce := chainLookup pre _ "nonce" _ hpre (by decide) (mkEncEnv_nonce key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)))
      simp only [evalExpr, nonceAt, u64lit, litVal, hnonce, hkj64, hget]
  have ha13 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)))
  have hlen13 : ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))).length = 16 := by simp [List.length_set, hlen12]
  have hlt13 : 13 < ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))).length := by omega
  have hg13 : ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)))[13]? = some ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)))[13] := List.getElem?_eq_getElem hlt13
  have hu13 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))) (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))).set (BitVec.ofNat 64 13).toNat nonce[0]))
  rw [hknat13] at hu13
  have hs13 := encArrSet prog F "st" (u64lit 13) (nonceAt 0) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))) (BitVec.ofNat 64 13) nonce[0] ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))) ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB))))[13]) _ hi13 hv13 ha13 hg13 hu13
  have hknat14 : (BitVec.ofNat 64 14).toNat = 14 := ofNat64_toNat 14 (by omega)
  have hi14 : evalExpr (u64lit 14) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])) = .ok (.u64 (BitVec.ofNat 64 14)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv14 : evalExpr (nonceAt 1) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])) = .ok (.u32 nonce[1]) := by
      have hkj64 : (BitVec.ofNat 64 1).toNat = 1 := ofNat64_toNat 1 (by omega)
      have hget : nonce[1]? = some nonce[1] := List.getElem?_eq_getElem hnj1
      have hnonce := chainLookup pre _ "nonce" _ hpre (by decide) (mkEncEnv_nonce key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]))
      simp only [evalExpr, nonceAt, u64lit, litVal, hnonce, hkj64, hget]
  have ha14 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]))
  have hlen14 : (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])).length = 16 := by simp [List.length_set, hlen13]
  have hlt14 : 14 < (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])).length := by omega
  have hg14 : (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]))[14]? = some (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]))[14] := List.getElem?_eq_getElem hlt14
  have hu14 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])) ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])).set (BitVec.ofNat 64 14).toNat nonce[1]))
  rw [hknat14] at hu14
  have hs14 := encArrSet prog F "st" (u64lit 14) (nonceAt 1) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])) (BitVec.ofNat 64 14) nonce[1] (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])) (((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0])))[14]) _ hi14 hv14 ha14 hg14 hu14
  have hknat15 : (BitVec.ofNat 64 15).toNat = 15 := ofNat64_toNat 15 (by omega)
  have hi15 : evalExpr (u64lit 15) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])) = .ok (.u64 (BitVec.ofNat 64 15)) := by
    simp only [u64lit, evalExpr, litVal]
  have hv15 : evalExpr (nonceAt 2) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])) = .ok (.u32 nonce[2]) := by
      have hkj64 : (BitVec.ofNat 64 2).toNat = 2 := ofNat64_toNat 2 (by omega)
      have hget : nonce[2]? = some nonce[2] := List.getElem?_eq_getElem hnj2
      have hnonce := chainLookup pre _ "nonce" _ hpre (by decide) (mkEncEnv_nonce key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]))
      simp only [evalExpr, nonceAt, u64lit, litVal, hnonce, hkj64, hget]
  have ha15 := chainLookup pre _ "st" _ hpre (by decide) (mkEncEnv_st key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]))
  have hlen15 : ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])).length = 16 := by simp [List.length_set, hlen14]
  have hlt15 : 15 < ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])).length := by omega
  have hg15 : ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]))[15]? = some ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]))[15] := List.getElem?_eq_getElem hlt15
  have hu15 := chainUpdate pre _ "st" _ _ hpre (by decide) (mkEncEnv_update_st key counter bB nonce msg nwords bN offN iB ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])) (((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])).set (BitVec.ofNat 64 15).toNat nonce[2]))
  rw [hknat15] at hu15
  have hs15 := encArrSet prog F "st" (u64lit 15) (nonceAt 2) (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB (((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])) (BitVec.ofNat 64 15) nonce[2] ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])) ((((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1])))[15]) _ hi15 hv15 ha15 hg15 hu15
  have hsetup : evalProgStmt prog F setupFrag
      (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB st) =
      .ok (pre ++ mkEncEnv key counter bB nonce msg nwords bN offN iB ((((((((((((((((st.set 0 (BitVec.ofNat 32 0x61707865)).set 1 (BitVec.ofNat 32 0x3320646e)).set 2 (BitVec.ofNat 32 0x79622d32)).set 3 (BitVec.ofNat 32 0x6b206574)).set 4 key[0]).set 5 key[1]).set 6 key[2]).set 7 key[3]).set 8 key[4]).set 9 key[5]).set 10 key[6]).set 11 key[7]).set 12 (counter + bB)).set 13 nonce[0]).set 14 nonce[1]).set 15 nonce[2]), .fellThrough) := by
    simp only [setupFrag, stSet_eq]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs0]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs1]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs2]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs3]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs4]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs5]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs6]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs7]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs8]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs9]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs10]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs11]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs12]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs13]
    rw [evalProgStmt_seq_fallthrough prog F _ _ _ _ hs14]
    exact hs15
  rw [setupChain_eq_encSetup st key counter bB b hbN nonce hk8 hn3 hst16] at hsetup
  exact ⟨_, hsetup, rfl⟩


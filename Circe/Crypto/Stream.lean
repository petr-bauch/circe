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
/- Aggregator (line budget): tables live in `Circe.Crypto.Stream.*`;
this module re-exports them. -/
import Circe.Crypto.Stream.Frag
import Circe.Crypto.Stream.Xor
import Circe.Crypto.Stream.Oob

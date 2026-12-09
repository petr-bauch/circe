/-
Circe.Lower.Frag.Crypto — chacha / sha256 / encrypt admission predicates.

Split out of `Circe.Lower.Shape` in 2.27 (behavior-preserving).
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Array
import Circe.Lower.Frag.Sum

namespace Lower

open CirParse CirNorm

/-- `chacha20_block`: single `__restrict__` u32 state buffer, void
    return, three `cir.for` (copy, ten double-rounds, add-back)
    over the QR arithmetic, no calls. Mirrors `isChachaBlockShape`. -/
def isChachaBlockFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [state] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST state &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 3 &&
    f.countOp "cir.alloca" == 5 &&
    f.countOp "cir.load" == 207 &&
    f.countOp "cir.store" == 105 &&
    f.countOp "cir.add" == 33 &&
    f.countOp "cir.sub" == 32 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 32 &&
    f.countOp "cir.shift" == 64 &&
    countSubstrOcc (renderNormFunc f) "cir.or " == 32 &&
    f.countOp "cir.cmp" == 3 &&
    f.countOp "cir.condition" == 3 &&
    f.countOp "cir.cast" == 6 &&
    f.countOp "cir.ptr_stride" == 2 &&
    f.countOp "cir.inc" == 3 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.scope" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 556 &&
    f.countOp "cir.get_element" == 226 &&
    alignLoadCount f == 99 &&
    alignStoreCount f == 50 &&
    f.countOp "cir.yield" == 6 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !f.allNames.contains "cir.and"
  | _ => false

/-- `sha256_compress`: single `__restrict__` u32 buffer (24 words),
    void return, five `cir.for` (block-init, schedule, work-init,
    64 compress rounds, add-back), no calls. Mirrors
    `isSha256Shape`. -/
def isSha256Frag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [state] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST state &&
    f.sig.ret == "" &&
    !callsFuncAST f f.sig.name &&
    !hasNonHeapCallAST f &&
    f.countOp "cir.for" == 5 &&
    f.countOp "cir.alloca" == 11 &&
    f.countOp "cir.load" == 85 &&
    f.countOp "cir.store" == 26 &&
    f.countOp "cir.add" == 12 &&
    f.countOp "cir.sub" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 12 &&
    f.countOp "cir.shift" == 22 &&
    countSubstrOcc (renderNormFunc f) "cir.or " == 10 &&
    countSubstrOcc (renderNormFunc f) "cir.and " == 4 &&
    f.countOp "cir.cmp" == 5 &&
    f.countOp "cir.condition" == 5 &&
    f.countOp "cir.cast" == 10 &&
    f.countOp "cir.ptr_stride" == 3 &&
    f.countOp "cir.inc" == 5 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.call" == 0 &&
    f.countOp "cir.scope" == 6 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 156 &&
    countSubstrOcc (renderNormFunc f) "cir.const_array" == 1 &&
    f.countOp "cir.get_element" == 56 &&
    alignLoadCount f == 28 &&
    alignStoreCount f == 10 &&
    f.countOp "cir.yield" == 10 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 1 &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.if" &&
    !f.allNames.contains "cir.while" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div"
  | _ => false

/-- `chacha20_encrypt`: `__restrict__` key/nonce/msg u32 buffers +
    u32 counter + u64 length, void return, one outer `cir.while`
    (setup + one `chacha20_block` call + 16-word xor loop per
    block), one `cir.if` tail guard. Mirrors
    `isChacha20EncryptShape` (the K6 single-`&mut` containment:
    the writer cannot collide with the readers). -/
def isChacha20EncryptFrag (f : CirFunc) : Bool :=
  match f.sig.params with
  | [key, counter, nonce, msg, nwords] =>
    noBCSwitchAST f &&
    isU32PtrNoaliasAST key && isU32 counter.ctype &&
    isU32PtrNoaliasAST nonce && isU32PtrNoaliasAST msg &&
    isU32 nwords.ctype && !isPtrType nwords.ctype &&
    f.sig.ret == "" &&
    callsFuncAST f "chacha20_block" &&
    !callsFuncAST f f.sig.name &&
    callCountTo f "chacha20_block" == 2 &&
    f.countOp "cir.call" == 2 &&
    f.countOp "cir.for" == 2 &&
    f.countOp "cir.while" == 1 &&
    f.countOp "cir.if" == 1 &&
    f.countOp "cir.alloca" == 10 &&
    f.countOp "cir.load" == 72 &&
    f.countOp "cir.store" == 48 &&
    f.countOp "cir.add" == 7 &&
    f.countOp "cir.sub" == 1 &&
    countSubstrOcc (renderNormFunc f) "cir.xor " == 2 &&
    f.countOp "cir.cmp" == 4 &&
    countSubstrOcc (renderNormFunc f) "cir.const" == 131 &&
    f.countOp "cir.return" == 1 &&
    f.countOp "cir.scope" == 5 &&
    f.countOp "cir.yield" == 5 &&
    f.countOp "cir.condition" == 3 &&
    f.countOp "cir.cast" == 14 &&
    f.countOp "cir.ptr_stride" == 24 &&
    f.countOp "cir.get_element" == 34 &&
    f.countOp "cir.inc" == 2 &&
    (f.sig.params.filter (fun p => p.noalias)).length == 3 &&
    !callsFuncAST f "malloc" &&
    !callsFuncAST f "free" &&
    !f.allNames.contains "cir.ternary" &&
    !f.allNames.contains "cir.cond_br" &&
    !f.allNames.contains "cir.switch" &&
    !f.allNames.contains "cir.get_member" &&
    !f.allNames.contains "cir.dec" &&
    !f.allNames.contains "cir.mul" &&
    !f.allNames.contains "cir.div" &&
    !containsSubstr (renderNormFunc f) "cir.rem " &&
    !f.allNames.contains "cir.and" &&
    !f.allNames.contains "cir.or" &&
    !f.allNames.contains "cir.shift"
  | _ => false

end Lower

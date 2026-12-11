/-
Circe.Lower.Frag — family admission predicate aggregator (Step 2.27).

Per-family predicates live in `Circe.Lower.Frag.*` (split out of
`Circe.Lower.Shape`, behavior-preserving); this module aggregates
them as one import plus the cross-family writer+reader exemption,
which references frags from every slice and is therefore placed
last.
-/
import Circe.Lower.Shape
import Circe.Lower.Frag.Arith
import Circe.Lower.Frag.Choose
import Circe.Lower.Frag.Pair
import Circe.Lower.Frag.Sum
import Circe.Lower.Frag.Acc
import Circe.Lower.Frag.Cls
import Circe.Lower.Frag.Box
import Circe.Lower.Frag.Misc
import Circe.Lower.Frag.Array
import Circe.Lower.Frag.Crypto
import Circe.Lower.Frag.Vec
import Circe.Lower.Frag.Alias
import Circe.Lower.Frag.Span
import Circe.Lower.Frag.View
import Circe.Lower.Frag.Optional
import Circe.Lower.Frag.VecScan
import Circe.Lower.Frag.List
import Circe.Lower.Frag.VecGrow
import Circe.Lower.Frag.VecEntry

namespace Lower

open CirParse CirNorm

/-- Writer+reader exemption: exactly the `choose`, `wr_pair`,
    `cond_pair`, `sum_two` (N2a two-reader), `xor_n` (K2
    single-`&mut` containment), `chacha20_encrypt` (K6
    single-`&mut` containment), and `bst_inorder` (P1 tree-kit
    flatten: root plus caller-owned output record, admitted
    under `noalias`; rejected under other verdicts by the
    verdict-demand arm above) shapes (other families port their
    exemption with their own slice). Placed last: it references
    frags from every slice. -/
def isExemptWriterReader (f : CirFunc) : Bool :=
  isChooseFrag f || isWrPairFrag f || isCondPairFrag f || isSumTwoFrag f ||
  isXorNFrag f || isChacha20EncryptFrag f || isBstInorderFrag f ||
  isVecGrowFrag f || isListAppendFrag f || isListMergeFrag f

end Lower

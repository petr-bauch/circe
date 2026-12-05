-- Contract-facade regression test (milestone G, G3): the
-- `vec_union` facade contract instantiates on concrete sorted
-- singletons, the invariant entry composes, and the
-- caller-side demo closes. Run from the repo root via the
-- driver (`lake exe circe-test` runs `ContractVecUnion.main`).
import Circe.Contracts.VecUnion

namespace ContractVecUnion

/-- Singleton inputs are trivially sorted. -/
theorem sortedSeg_singleton (x : BitVec 32) :
    SortedSeg [x] 0 1 := by
  intro p q hlo hpq hqk a b ha hb
  have hfalse : False := by omega
  exact hfalse.elim

/-- Contract on concrete data: `[5] ∪ [7] = [5, 7]`, count `2`. -/
example : ∃ w', memEvalProgFunc vecUnionProg 3 vecUnionFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([0, 0] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    w' = (unionOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).length :=
  vec_union_contract 3 [5] [7] [0, 0]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

/-- Invariant entry composes on the same inputs. -/
example : unionInv ([5] : List (BitVec 32))
    ([7] : List (BitVec 32)) 0 0 0
    ([0, 0] : List (BitVec 32)) ([0, 0] : List (BitVec 32)) :=
  unionInv_entry [5] [7] [0, 0] (by decide)

/-- Caller demo on concrete data. -/
example : ∃ w', memEvalProgFunc vecUnionProg 3 vecUnionFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([0, 0] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    ((unionOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).take w').length = w' :=
  caller_union_prefix_length 3 [5] [7] [0, 0]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  let o := unionOracle ([5] : List (BitVec 32)) ([7] : List (BitVec 32))
  if o != [5, 7] then
    throw (IO.userError "contract-vecunion: oracle mismatch")
  IO.println "PASS contract-vecunion oracle [concrete]"
  n := n + 1
  if o.length != 2 then
    throw (IO.userError "contract-vecunion: oracle length mismatch")
  IO.println "PASS contract-vecunion oracle-length [concrete]"
  n := n + 1
  if (o.take 2).length != 2 then
    throw (IO.userError "contract-vecunion: take length mismatch")
  IO.println "PASS contract-vecunion take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECUNION-OK passed={c}"

end ContractVecUnion

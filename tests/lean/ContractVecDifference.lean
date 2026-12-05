-- Contract-facade regression test (milestone G, G3): the
-- `vec_difference` facade contract instantiates on concrete
-- sorted singletons, the invariant entry composes, and the
-- caller-side demo closes. Run from the repo root via the
-- driver (`lake exe circe-test` runs
-- `ContractVecDifference.main`).
import Circe.Contracts.VecDifference

namespace ContractVecDifference

/-- Singleton inputs are trivially sorted. -/
theorem sortedSeg_singleton (x : BitVec 32) :
    SortedSeg [x] 0 1 := by
  intro p q hlo hpq hqk a b ha hb
  have hfalse : False := by omega
  exact hfalse.elim

/-- Contract on concrete data: `[5] \ [7] = [5]`, count `1`. -/
example : ∃ w', memEvalProgFunc vecDifferenceProg 3 vecDifferenceFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([0] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    w' = (differenceOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).length :=
  vec_difference_contract 3 [5] [7] [0]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

/-- Invariant entry composes on the same inputs. -/
example : differenceInv ([5] : List (BitVec 32))
    ([7] : List (BitVec 32)) 0 0 0
    ([0] : List (BitVec 32)) ([0] : List (BitVec 32)) :=
  differenceInv_entry [5] [7] [0] (by decide)

/-- Caller demo on concrete data. -/
example : ∃ w', memEvalProgFunc vecDifferenceProg 3 vecDifferenceFunc
    [.stdVecVal ([5] : List (BitVec 32)),
      .stdVecVal ([7] : List (BitVec 32)),
      .stdVecVal ([0] : List (BitVec 32))] =
    .ok (.u64 (BitVec.ofNat 64 w')) ∧
    ((differenceOracle ([5] : List (BitVec 32))
      ([7] : List (BitVec 32))).take w').length = w' :=
  caller_difference_prefix_length 3 [5] [7] [0]
    (by decide) (by decide) (by decide) (by decide)
    (sortedSeg_singleton 5) (sortedSeg_singleton 7) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  let o := differenceOracle ([5] : List (BitVec 32)) ([7] : List (BitVec 32))
  if o != [5] then
    throw (IO.userError "contract-vecdifference: oracle mismatch")
  IO.println "PASS contract-vecdifference oracle [concrete]"
  n := n + 1
  if o.length != 1 then
    throw (IO.userError "contract-vecdifference: oracle length mismatch")
  IO.println "PASS contract-vecdifference oracle-length [concrete]"
  n := n + 1
  if (o.take 1).length != 1 then
    throw (IO.userError "contract-vecdifference: take length mismatch")
  IO.println "PASS contract-vecdifference take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECDIFFERENCE-OK passed={c}"

end ContractVecDifference

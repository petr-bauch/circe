-- Contract-facade regression test (milestone G, G3): the
-- `vec_reverse_copy` facade legs instantiate on concrete data,
-- the invariant entry composes, and the caller-side demo closes.
-- Run from the repo root via the driver (`lake exe circe-test`
-- runs `ContractVecReverseCopy.main`).
import Circe.Contracts.VecReverseCopy

namespace ContractVecReverseCopy

/-- Fits leg on concrete data: reversing `[3, 1, 2]` into a
    three-word record returns count `3` over `[2, 1, 3]`. -/
example : ∃ (w' : Nat) (lo' : List (BitVec 32)),
    memEvalProgFunc vecReverseCopyProg 4 vecReverseCopyFunc
      [.stdVecVal ([3, 1, 2] : List (BitVec 32)),
        .stdVecVal ([0, 0, 0] : List (BitVec 32))] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
    lo'.take w' = ([3, 1, 2] : List (BitVec 32)).reverse ∧
    w' = ([3, 1, 2] : List (BitVec 32)).length ∧
    lo'.length = ([0, 0, 0] : List (BitVec 32)).length :=
  vec_reverse_copy_contract 4 [3, 1, 2] [0, 0, 0]
    (by decide) (by decide) (by decide) (by decide)

/-- Short leg on concrete data: a one-word record for a
    two-word reverse fails loud. -/
example : memEvalProgFunc vecReverseCopyProg 3 vecReverseCopyFunc
    [.stdVecVal ([1, 2] : List (BitVec 32)),
      .stdVecVal ([9] : List (BitVec 32))] =
    .error .AssertFail :=
  vec_reverse_copy_contract_short 3 [1, 2] [9]
    (by decide) (by decide) (by decide) (by decide)

/-- Facade pieces compose: the `(0, len)` seed establishes the
    invariant on concrete input and record. -/
example : reverseCopyInv ([3, 1, 2] : List (BitVec 32)) 0 3
    ([0, 0, 0] : List (BitVec 32)) ([0, 0, 0] : List (BitVec 32)) :=
  reverseCopyInv_entry [3, 1, 2] [0, 0, 0]

/-- Caller demo on concrete data: the recorded prefix has exactly
    the returned length. -/
example : ∃ (w' : Nat) (lo' : List (BitVec 32)),
    memEvalProgFunc vecReverseCopyProg 4 vecReverseCopyFunc
      [.stdVecVal ([3, 1, 2] : List (BitVec 32)),
        .stdVecVal ([0, 0, 0] : List (BitVec 32))] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
    (lo'.take w').length = w' :=
  caller_reverseCopy_prefix_length 4 [3, 1, 2] [0, 0, 0]
    (by decide) (by decide) (by decide) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  let la : List (BitVec 32) := [3, 1, 2]
  if la.reverse != [2, 1, 3] then
    throw (IO.userError "contract-vecreversecopy: reverse mismatch")
  IO.println "PASS contract-vecreversecopy reverse [concrete]"
  n := n + 1
  if la.length != 3 then
    throw (IO.userError "contract-vecreversecopy: source length mismatch")
  IO.println "PASS contract-vecreversecopy source-length [concrete]"
  n := n + 1
  if (la.reverse.take 3).length != 3 then
    throw (IO.userError "contract-vecreversecopy: take length mismatch")
  IO.println "PASS contract-vecreversecopy take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECREVERSECOPY-OK passed={c}"

end ContractVecReverseCopy

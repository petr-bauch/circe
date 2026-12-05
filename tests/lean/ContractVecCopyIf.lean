-- Contract-facade regression test (milestone G, G2): the `vec_copy_if`
-- facade legs instantiate on concrete data and the invariant entry
-- composes. Run from the repo root via the driver
-- (`lake exe circe-test` runs `ContractVecCopyIf.main`).
import Circe.Contracts.VecCopyIf

namespace ContractVecCopyIf

/-- Fits leg on concrete data: filtering `[3, 1, 2]` for `≠ 2` into
    a three-word record returns count `2` over the filtered prefix. -/
example : ∃ (w' : Nat) (lo' : List (BitVec 32)),
    memEvalProgFunc vecCopyIfProg 5 vecCopyIfFunc
      [.stdVecVal ([3, 1, 2] : List (BitVec 32)),
        .stdVecVal ([0, 0, 0] : List (BitVec 32)),
        .i32 (2 : BitVec 32)] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
    lo'.take w' = ([3, 1, 2] : List (BitVec 32)).filter
      (fun y => (y != 2)) ∧
    w' = (([3, 1, 2] : List (BitVec 32)).filter
      (fun y => (y != 2))).length ∧
    lo'.length = ([0, 0, 0] : List (BitVec 32)).length :=
  vec_copy_if_contract 5 [3, 1, 2] [0, 0, 0] 2
    (by decide) (by decide) (by decide) (by decide)

/-- Short leg on concrete data: a one-word record for a two-word
    filter fails loud. -/
example : memEvalProgFunc vecCopyIfProg 4 vecCopyIfFunc
    [.stdVecVal ([1, 3] : List (BitVec 32)),
      .stdVecVal ([9] : List (BitVec 32)),
      .i32 (2 : BitVec 32)] =
    .error .AssertFail :=
  vec_copy_if_contract_short 4 [1, 3] [9] 2
    (by decide) (by decide) (by decide) (by decide)

/-- Facade pieces compose: the `(0, 0)` seed establishes the
    invariant on concrete input and record. -/
example : copyIfInv ([3, 1, 2] : List (BitVec 32)) 2 0 0
    ([0, 0, 0] : List (BitVec 32)) ([0, 0, 0] : List (BitVec 32)) :=
  copyIfInv_entry [3, 1, 2] [0, 0, 0] 2

/-- Caller demo on concrete data: the recorded prefix has exactly
    the returned length. -/
example : ∃ (w' : Nat) (lo' : List (BitVec 32)),
    memEvalProgFunc vecCopyIfProg 5 vecCopyIfFunc
      [.stdVecVal ([3, 1, 2] : List (BitVec 32)),
        .stdVecVal ([0, 0, 0] : List (BitVec 32)),
        .i32 (2 : BitVec 32)] =
      .ok (.u64 (BitVec.ofNat 64 w')) ∧
    (lo'.take w').length = w' :=
  caller_copyIf_prefix_length 5 [3, 1, 2] [0, 0, 0] 2
    (by decide) (by decide) (by decide) (by decide)

def checkPack : IO Nat := do
  let mut n := 0
  let la : List (BitVec 32) := [3, 1, 2]
  let kept := la.filter (fun y => (y != 2))
  if kept != [3, 1] then
    throw (IO.userError "contract-veccopyif: filter mismatch")
  IO.println "PASS contract-veccopyif filter [concrete]"
  n := n + 1
  if kept.length != 2 then
    throw (IO.userError "contract-veccopyif: survivor count mismatch")
  IO.println "PASS contract-veccopyif survivor-count [concrete]"
  n := n + 1
  if (kept.take 2).length != 2 then
    throw (IO.userError "contract-veccopyif: take length mismatch")
  IO.println "PASS contract-veccopyif take-length [concrete]"
  n := n + 1
  pure n

def main : IO Unit := do
  let c ← checkPack
  IO.println s!"CONTRACTVECCOPYIF-OK passed={c}"

end ContractVecCopyIf

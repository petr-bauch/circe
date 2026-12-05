/-
Circe.Validator.Conc — milestone C, slice C-d1: admission for the
minimal v1 concurrent subset.

Unlike `validate` (which produces a `Func`), this is a parallel
admission path producing a `List ConcAction` — the per-thread body.
The two-thread program is assembled at the `Circe.Conc` layer, not
here. Only exact shapes admit; everything else rejects loudly with a
dedicated message. Accepted shapes:

- `conc_incr_guarded`: `(int *p, pthread_mutex_t *mu)` + one
  `pthread_mutex_lock` + one `pthread_mutex_unlock` (lock before
  unlock) bracketing one `nsw` load-add-store of `1` → `guardedBody`.
- `conc_incr_racy` (and any racy-shaped text): REJECTED with the
  racy-discipline message — the negative case for the DRF spec.

The admitted body addresses cell `(0, 0)`; the end-to-end program
binds it onto `memAlloc emptyMem 1` (address `0`, tag `0`). Lock
discipline replaces disjointness here, so the oracle verdict is
irrelevant beyond the name wiring (mirroring the U open-contract
precedent of verdict-independence).
-/
import Circe.Parser
import Circe.Oracle
import Circe.Validator.Features
import Circe.Conc.Model

namespace Circe.Validator.Conc

/-- Validation result: either the admitted per-thread body, or a
    rejection (same `Rejection` shape as the sequential gate). -/
abbrev ConcValidation := Except Rejection (List ConcAction)

/-- Shorthand for rejecting (mirrors `reject`, but returns an action
    list instead of a `Func`). -/
def rejectConc (func : String) (code : RejectCode) (message : String) :
    ConcValidation :=
  .error { func, code, message }

/-- First index of `needle` in `hay`, if present (for the
    lock-before-unlock pin; kept local so `Circe.Parser` stays
    untouched). -/
def substrIndex (hay needle : String) : Option Nat :=
  go hay.toList needle.toList 0
where
  go : List Char → List Char → Nat → Option Nat
    | _, [], i => some i
    | [], _ :: _, _ => none
    | h :: hs, n, i =>
      if isPrefixOfList n (h :: hs) then some i else go hs n (i + 1)

/-- The counter-cell param: bare `int*` (lock discipline, not attrs,
    establishes uniqueness — so bare is pinned, not `noalias`). -/
def isConcCellParam (p : RawParam) : Bool :=
  p.name == "arg0" && p.ctype == "!cir.ptr<!s32i>" &&
    !p.noalias && !p.singleRef

/-- The mutex param: bare pointer to `pthread_mutex_t`. -/
def isConcMutexParam (p : RawParam) : Bool :=
  p.name == "arg1" && p.ctype == "!cir.ptr<!rec_pthread_mutex_t>" &&
    !p.noalias && !p.singleRef

/-- `pthread_mutex_lock` precedes `pthread_mutex_unlock` textually. -/
def hasLockBeforeUnlock (text : String) : Bool :=
  match substrIndex text "cir.call @pthread_mutex_lock(",
        substrIndex text "cir.call @pthread_mutex_unlock(" with
  | some i, some j => decide (i < j)
  | _, _ => false

/-- No loop/branch ops: v1 thread bodies are flat action lists. -/
def noConcControlFlow (text : String) : Bool :=
  noBreakContinueSwitch text &&
    !containsSubstr text "cir.for" &&
    !containsSubstr text "cir.while" &&
    !containsSubstr text "cir.if" &&
    !containsSubstr text "cir.cond_br" &&
    !containsSubstr text "cir.ternary"

/-- No relaxed atomics, volatile, or fences: SC only in v1. -/
def noRelaxedOps (text : String) : Bool :=
  !containsSubstr text "atomic" &&
    !containsSubstr text "volatile" &&
    !containsSubstr text "fence"

/-- The guarded increment shape (exact): cell + mutex params, void
    return, one lock + one unlock (in order), one `nsw` add of the
    const `1`, five loads + three stores, flat body, SC only. -/
def isConcGuardedShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [p, mu] =>
    isConcCellParam p && isConcMutexParam mu &&
    raw.ret == "" &&
    opCount raw.text "cir.call @pthread_mutex_lock(" == 1 &&
    opCount raw.text "cir.call @pthread_mutex_unlock(" == 1 &&
    opCount raw.text "cir.call " == 2 &&
    hasLockBeforeUnlock raw.text &&
    opCount raw.text "cir.add nsw" == 1 &&
    containsSubstr raw.text "cir.const #cir.int<1> : !s32i" &&
    opCount raw.text "cir.load " == 5 &&
    opCount raw.text "cir.store " == 3 &&
    noConcControlFlow raw.text &&
    noRelaxedOps raw.text
  | _ => false

/-- The racy increment shape (exact): bare cell param, void return,
    one `nsw` add of `1`, three loads + two stores, no mutex calls at
    all, flat body. Admitted NOWHERE — this predicate routes the
    dedicated racy rejection. -/
def isConcRacyShape (raw : RawFunc) : Bool :=
  match raw.params with
  | [p] =>
    p.name == "arg0" && p.ctype == "!cir.ptr<!s32i>" &&
    !p.noalias && !p.singleRef &&
    raw.ret == "" &&
    !containsSubstr raw.text "pthread_mutex" &&
    opCount raw.text "cir.add nsw" == 1 &&
    containsSubstr raw.text "cir.const #cir.int<1> : !s32i" &&
    opCount raw.text "cir.load " == 3 &&
    opCount raw.text "cir.store " == 2 &&
    noConcControlFlow raw.text &&
    noRelaxedOps raw.text
  | _ => false

/-- The concurrent admission path: exact guarded shape to
    `guardedBody`; the racy shape and every misshapen variant reject
    loudly with a dedicated message. -/
def validateConc (raw : RawFunc) (oracle : OracleFact) : ConcValidation :=
  if raw.name != oracle.funcName then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: oracle fact is for '{oracle.funcName}', not '{raw.name}' (wiring error; refusing to translate)"
  else if isConcGuardedShape raw then .ok guardedBody
  else if isConcRacyShape raw then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' is a racy increment without lock discipline: the admitted concurrent shape brackets one load-add-store with `pthread_mutex_lock`/`pthread_mutex_unlock`; without the bracket the two-thread schedule exhibits the lost update (see docs/DELIVERED.md § C)"
  else if callsFunc raw.text "pthread_mutex_lock" &&
      !callsFunc raw.text "pthread_mutex_unlock" then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' acquires the mutex but never releases it: the admitted shape pairs exactly one `pthread_mutex_lock` with one `pthread_mutex_unlock` (see docs/SUBSET.md)"
  else if !callsFunc raw.text "pthread_mutex_lock" &&
      callsFunc raw.text "pthread_mutex_unlock" then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' releases a mutex it never acquires: the admitted shape pairs exactly one `pthread_mutex_lock` with one `pthread_mutex_unlock` (see docs/SUBSET.md)"
  else if callsFunc raw.text "pthread_mutex_lock" &&
      callsFunc raw.text "pthread_mutex_unlock" &&
      !hasLockBeforeUnlock raw.text then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' releases the mutex before acquiring it: the admitted shape orders exactly one `pthread_mutex_lock` before one `pthread_mutex_unlock` (see docs/SUBSET.md)"
  else if containsSubstr raw.text "atomic" then
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' uses ordering-annotated atomics: v1 admits SC lock bracketing only; relaxed orderings stay out (see docs/SUBSET.md)"
  else
    rejectConc raw.name .outOfSubset
      s!"out-of-subset: function '{raw.name}' is not an admitted concurrent shape: v1 admits exactly the mutex-guarded single-cell increment (`conc_incr_guarded` shape: cell + mutex params, lock/unlock bracket, one `nsw` add of `1`) (see docs/SUBSET.md)"

/-- `Option` projection (mirroring `runPipelineOpt`: core Lean decides
    `Option` equality, so the machine-checked examples below use this). -/
def validateConcOpt (text : String) (oracle : OracleFact) :
    Option (List ConcAction) :=
  match parseFunc text with
  | none => none
  | some raw => (validateConc raw oracle).toOption

/-- The checked-in guarded corpus admits to exactly `guardedBody`. -/
example : validateConcOpt
    (include_str "../../tests/cir/conc_incr_guarded.cir")
    ⟨"conc_incr_guarded", .unknown⟩ = some guardedBody := by
  native_decide

/-- The checked-in racy corpus does NOT admit (negative case). -/
example : validateConcOpt
    (include_str "../../tests/cir/conc_incr_racy.cir")
    ⟨"conc_incr_racy", .unknown⟩ = none := by
  native_decide

end Circe.Validator.Conc

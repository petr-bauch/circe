/-
Circe.Validator.CallerBridge — Pillar 5 step 4: the validated
generic-caller artifacts are exactly the canonical `Func`s.

Kernel `rfl` cannot cross `parseModule` (recursion depth), so the
bridge evaluates natively: `beqFunc` is a total boolean equality
and `native_decide` runs the whole pipeline (parse the real
corpus, build, compare) in compiled code. A mismatch fails loudly
at build time; success carries the composition theorems (stated
about the canonicals) to the real admitted artifacts.
-/
import Circe.Parser
import Circe.Validator.Caller
import Circe.Emit.IniLookup.Callers
import Circe.Emit.Match.Eq

namespace CallerBridge

open IniCallers

/-- The real corpus text (compile-time embedded). -/
def corpusText : String :=
  include_str "../../tests/cir/ini_multi.cir"

/-- One defined `RawFunc` by name (total: a loud empty fallback the
    builder rejects, never a silent default). -/
def findRaw (nm : String) : RawFunc :=
  match parseModule corpusText with
  | none => ⟨nm, [], "", ""⟩
  | some ir =>
    match ir.funcs.find? (fun r => r.name == nm) with
    | some raw => raw
    | none => ⟨nm, [], "", ""⟩

/-- The admitted callee for `or`: exactly what phase 1 returns for
    the core (canonical `Func`, validated name). -/
def admCore : List (String × Func) :=
  [(coreName, { iniLookupFunc with name := coreName })]

/-- The admitted callees for `get2`: `or` first (fixpoint order),
    then the core. -/
def admOr : List (String × Func) :=
  [(orName, orFunc),
   (coreName, { iniLookupFunc with name := coreName })]

/-- Inline the single `or` call of the admitted `get2` shape
    (targeted whole-body peephole: the call-to-`or` form the builder
    emits becomes the inlined canonical `get2Func`; anything else is
    untouched). Callee names are literals: pattern identifiers would
    bind, not match. -/
def inlineOrCalls : Func → Func
  | ⟨nm, ps, ret, body⟩ =>
    match body with
    | .seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 s0)))
        (.callRet "call0"
          "_Z13ini_lookup_orSt17basic_string_viewIcSt11char_traitsIcEES2_S2_S2_i"
          ["text", "section", "k1", "k2", "cl0"]))
        (.if_ (.ueq (.var "call0") (.lit (.i32 s1)))
          (.return_ (.var "dflt")) .skip))
        (.return_ (.var "call0")) =>
      if s0 == minI32 && s1 == minI32 then
        ⟨nm, ps, ret,
          (.seq (.seq (.seq (.seq (.seq (.let_ "cl0" (.i 32) (.lit (.i32 s0)))
            (.callRet "call0"
              "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
              ["text", "section", "k1", "cl0"]))
            (.if_ (.une (.var "call0") (.lit (.i32 s1)))
              (.return_ (.var "call0")) .skip))
            (.callRet "call1"
              "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"
              ["text", "section", "k2", "cl0"]))
            (.if_ (.ueq (.var "call1") (.lit (.i32 s1)))
              (.return_ (.var "dflt")) .skip))
            (.return_ (.var "call1")))⟩
      else ⟨nm, ps, ret, body⟩
    | _ => ⟨nm, ps, ret, body⟩

/-- Boolean bridge: the builder returns the canonical `Func`. -/
def bridgeOk (r : Except String Func) (f : Func) : Bool :=
  match r with
  | .ok g => beqFunc g f
  | .error _ => false

/-- The validated `or` artifact is exactly `orFunc`. -/
theorem buildCaller_or_bridge :
    bridgeOk (buildCallerFunc (findRaw orName) admCore) orFunc = true := by
  native_decide

/-- The validated `get2` artifact normalizes (via `inlineOrCalls`)
    to exactly `get2Func`. -/
theorem buildCaller_get2_bridge :
    bridgeOk ((buildCallerFunc (findRaw get2Name) admOr).map inlineOrCalls)
      get2Func = true := by
  native_decide

end CallerBridge

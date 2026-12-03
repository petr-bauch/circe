/- Part: loop environment construction (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry
import Circe.Emit.IniLookup.Fwd

/-! ## Loop environment -/

/-- Loop environment: views + owned scalar fixed; `sec`/`want`
    prelude lets, then the length, cursor, registers, and the
    per-iteration byte — in prelude `let_` cons order
    (then the entry args in declared order). -/
def mkIniEnv (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) : Env :=
  [("ch", .i32 ch), ("kch", .i32 kch), ("have", .i32 hv),
   ("cur", .i32 cur), ("state", .i32 state), ("i", .u64 i),
   ("n", .u64 n), ("want", .i32 want), ("sec", .i32 sec),
   ("text", .viewVal lt), ("section", .viewVal ls),
   ("key", .viewVal lk), ("dflt", .i32 dflt)]

theorem mkIniEnv_text (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "text" = some (.viewVal lt) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_section (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "section" = some (.viewVal ls) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_key (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "key" = some (.viewVal lk) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_dflt (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "dflt" = some (.i32 dflt) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_sec (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "sec" = some (.i32 sec) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_want (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "want" = some (.i32 want) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_n (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "n" = some (.u64 n) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_i (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "i" = some (.u64 i) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_state (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "state" = some (.i32 state) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_cur (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "cur" = some (.i32 cur) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_have (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "have" = some (.i32 hv) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_kch (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "kch" = some (.i32 kch) := by
  simp [mkIniEnv, envLookup]

theorem mkIniEnv_ch (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) :
    envLookup (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "ch" = some (.i32 ch) := by
  simp [mkIniEnv, envLookup]

/-- Updating `i` stays in the env family. -/
theorem iniEnv_update_i (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (i' : BitVec 64) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "i" (.u64 i') =
      some (mkIniEnv lt ls lk dflt sec want n i' state cur hv kch ch) := by
  simp [mkIniEnv, envUpdate]

/-- Updating `state` stays in the env family. -/
theorem iniEnv_update_state (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (st' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "state" (.i32 st') =
      some (mkIniEnv lt ls lk dflt sec want n i st' cur hv kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("state" : String) ≠ "i" by decide]

/-- Updating `cur` stays in the env family. -/
theorem iniEnv_update_cur (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (c' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "cur" (.i32 c') =
      some (mkIniEnv lt ls lk dflt sec want n i state c' hv kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("cur" : String) ≠ "i" by decide,
    show ("cur" : String) ≠ "state" by decide]

/-- Updating `have` stays in the env family. -/
theorem iniEnv_update_have (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (h' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "have" (.i32 h') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur h' kch ch) := by
  simp [mkIniEnv, envUpdate,
    show ("have" : String) ≠ "i" by decide,
    show ("have" : String) ≠ "state" by decide,
    show ("have" : String) ≠ "cur" by decide]

/-- Updating `kch` stays in the env family. -/
theorem iniEnv_update_kch (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (k' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "kch" (.i32 k') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur hv k' ch) := by
  simp [mkIniEnv, envUpdate]

/-- Updating `ch` stays in the env family. -/
theorem iniEnv_update_ch (lt ls lk : List (BitVec 8))
    (dflt : BitVec 32) (sec want : BitVec 32) (n i : BitVec 64)
    (state cur hv kch ch : BitVec 32) (c' : BitVec 32) :
    envUpdate (mkIniEnv lt ls lk dflt sec want n i state cur hv kch ch)
      "ch" (.i32 c') =
      some (mkIniEnv lt ls lk dflt sec want n i state cur hv kch c') := by
  simp [mkIniEnv, envUpdate]


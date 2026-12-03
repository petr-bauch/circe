/- Part: byte/state/comment/EOL/key/eq arm lemmas (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch
import Circe.Emit.IniLookup.Head
import Circe.Emit.IniLookup.Leaves
import Circe.Emit.IniLookup.Oracle
import Circe.Emit.IniLookup.Entry
import Circe.Emit.IniLookup.Fwd
import Circe.Emit.IniLookup.Env
import Circe.Emit.IniLookup.Guards

/-! ## Body-step lemmas: the byte read and transitions -/

/-- Loop-head byte read: `ch` takes the sign-extended byte. -/
theorem iniChReadShape (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chOld : BitVec 32) (i : Nat)
    (b : BitVec 8)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chOld)
    (hiN : iB.toNat = i) (hlt : i < lt.length)
    (hget : lt[i]? = some b) :
    evalProgStmt prog F
      (.assign "ch" (.viewAt "text" (.var "i"))) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB kchB (b.signExtend 32), .fellThrough) := by
  have htext : envLookup ρ "text" = some (.viewVal lt) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 iB) :=
    evalExpr_var_hit _ _ _ hi
  have hget' : lt[iB.toNat]? = some b := by rw [hiN]; exact hget
  have hev : evalExpr (.viewAt "text" (.var "i")) ρ =
      .ok (.i32 (b.signExtend 32)) :=
    evalExpr_viewAt_some _ _ _ _ _ _ htext hevI hget'
  have hu : envUpdate ρ "ch" (.i32 (b.signExtend 32)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB kchB (b.signExtend 32)) := by
    rw [hρ]; apply iniEnv_update_ch
  exact iniAssignShape prog F ρ "ch" _ _ _ hev hu

/-- State transition plus bump, with exact post-env. -/
theorem iniToStateBumpShape (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i s : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64) :
    evalProgStmt prog F
      (.seq (iniToState s) iniBump) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 s) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hevS : evalExpr (.lit (.i32 (BitVec.ofNat 32 s))) ρ =
      .ok (.i32 (BitVec.ofNat 32 s)) := by
    simp [evalExpr, litVal]
  have huS : envUpdate ρ "state"
      (.i32 (BitVec.ofNat 32 s)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 s) curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_state
  have h1 := iniAssignShape prog F ρ "state" _ _ _ hevS huS
  have hi : envLookup (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 s) curB hvB kchB chB) "i" =
      some (.u64 iB) := by
    simp [mkIniEnv, envLookup]
  have huI : envUpdate (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 s) curB hvB kchB chB) "i"
      (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 s) curB hvB kchB chB) := by
    apply iniEnv_update_i
  have h2 := iniBumpShape prog F _ _ iB i hiN hi hlt64 huI
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-! ## Body-step lemmas: line-start arms (state 0) -/

/-- State-0 space arm: bump on `ch == 32`. -/
theorem iniArm0Space32 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 32) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  simp only [iniState0]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN
    (by rw [hρ]; simp [mkIniEnv, envLookup]) hlt64 hu

/-- State-0 space arm: bump on `ch == 9`. -/
theorem iniArm0Space9 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc : (chB == BitVec.ofNat 32 9) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 space arm: bump on `ch == 13`. -/
theorem iniArm0Space13 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc : (chB == BitVec.ofNat 32 13) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 newline arm: bump on `ch == 10`. -/
theorem iniArm0Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-0 comment arm (`#`): state 1 + bump. -/
theorem iniArm0Comment35 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc : (chB == BitVec.ofNat 32 35) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 1) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 comment arm (`;`): state 1 + bump. -/
theorem iniArm0Comment59 (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc : (chB == BitVec.ofNat 32 59) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 1) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 section arm (`[`): state 2 + bump. -/
theorem iniArm0Section (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc59 : (chB == BitVec.ofNat 32 59) = false)
    (hc : (chB == BitVec.ofNat 32 91) = true) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 2) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hc59E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc59]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 91)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_false _ _ _ _ _ _ hc59E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB nB iB stB curB hvB kchB chB i _ hρ hiN hlt64

/-- State-0 key arm: records the key byte, state 6 + bump. -/
theorem iniArm0Key (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc35 : (chB == BitVec.ofNat 32 35) = false)
    (hc59 : (chB == BitVec.ofNat 32 59) = false)
    (hc91 : (chB == BitVec.ofNat 32 91) = false) :
    evalProgStmt prog F iniState0 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 6) curB hvB chB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc35E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 35)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc35]
  have hc59E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 59)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc59]
  have hc91E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 91)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc91]
  have huK : envUpdate ρ "kch" (.i32 chB) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB hvB chB chB) := by
    rw [hρ]; apply iniEnv_update_kch
  have hevCh : evalExpr (.var "ch") ρ = .ok (.i32 chB) :=
    evalExpr_var_hit _ _ _ hch
  have h1 := iniAssignShape prog F ρ "kch" (.var "ch")
    (.i32 chB) _ hevCh huK
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB curB hvB chB chB)
    lt ls lk dflt secB wantB nB iB stB curB hvB chB chB i 6
    rfl hiN hlt64
  simp only [iniState0]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc35E,
    evalProgStmt_if_false _ _ _ _ _ _ hc59E,
    evalProgStmt_if_false _ _ _ _ _ _ hc91E]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-! ## Body-step lemmas: comment and section arms -/

/-- State-1 newline arm: back to line start + bump. -/
theorem iniArm1Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState1 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hevS : evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ =
      .ok (.i32 (BitVec.ofNat 32 0)) := by
    simp [evalExpr, litVal]
  have huS : envUpdate ρ "state" (.i32 (BitVec.ofNat 32 0)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 0) curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_state
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (iniToState 0) .skip) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB iB
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniAssignShape prog F ρ "state" _ _ _ hevS huS
  have hiA : envLookup (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 0) curB hvB kchB chB) "i" =
      some (.u64 iB) := by
    simp [mkIniEnv, envLookup]
  have huA : envUpdate (mkIniEnv lt ls lk dflt secB wantB nB iB
      (BitVec.ofNat 32 0) curB hvB kchB chB) "i"
      (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB) := by
    apply iniEnv_update_i
  have hB := iniBumpShape prog F _ _ iB i hiN hiA hlt64 huA
  simp only [iniState1]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩

/-- State-1 comment arm: stay + bump. -/
theorem iniArm1Skip (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = false) :
    evalProgStmt prog F iniState1 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (iniToState 0) .skip) ρ =
      .ok (ρ, .fellThrough) := by
    rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
    exact iniSkipOk prog F ρ
  have hB := iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  simp only [iniState1]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩

/-- State-2 newline arm: truncated header aborts. -/
theorem iniArm2Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState2 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState2, iniAbort]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact iniFailOk prog F ρ

/-- State-2 record arm: takes the section char, state 3 + bump. -/
theorem iniArm2Record (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = false) :
    evalProgStmt prog F iniState2 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 3) chB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hevCh : evalExpr (.var "ch") ρ = .ok (.i32 chB) :=
    evalExpr_var_hit _ _ _ hch
  have huC : envUpdate ρ "cur" (.i32 chB) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB chB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_cur
  have h1 := iniAssignShape prog F ρ "cur" (.var "ch")
    (.i32 chB) _ hevCh huC
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB chB hvB kchB chB)
    lt ls lk dflt secB wantB nB iB stB chB hvB kchB chB i 3
    rfl hiN hlt64
  simp only [iniState2]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-- State-3 close arm: `]` sets the section flag, state 5 + bump. -/
theorem iniArm3Close (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 93) = true) :
    evalProgStmt prog F iniState3 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 5) curB (BitVec.ofNat 32 1) kchB chB,
        .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 93)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hev1 : evalExpr (.lit (.i32 (BitVec.ofNat 32 1))) ρ =
      .ok (.i32 (BitVec.ofNat 32 1)) := by
    simp [evalExpr, litVal]
  have huH : envUpdate ρ "have" (.i32 (BitVec.ofNat 32 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB iB
        stB curB (BitVec.ofNat 32 1) kchB chB) := by
    rw [hρ]; apply iniEnv_update_have
  have h1 := iniAssignShape prog F ρ "have"
    (.lit (.i32 (BitVec.ofNat 32 1))) (.i32 (BitVec.ofNat 32 1)) _
    hev1 huH
  have h2 := iniToStateBumpShape prog F
    (mkIniEnv lt ls lk dflt secB wantB nB iB stB curB
      (BitVec.ofNat 32 1) kchB chB)
    lt ls lk dflt secB wantB nB iB stB curB
    (BitVec.ofNat 32 1) kchB chB i 5
    rfl hiN hlt64
  simp only [iniState3]
  rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    h1 h2.1, h2.2⟩

/-- State-3 abort arm: anything but `]` is malformed. -/
theorem iniArm3Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc : (chB == BitVec.ofNat 32 93) = false) :
    evalProgStmt prog F iniState3 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 93)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState3, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hcE]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: to-EOL arms (state 5) -/

/-- State-5 newline arm: back to line start + bump. -/
theorem iniArm5Newline (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc : (chB == BitVec.ofNat 32 10) = true) :
    evalProgStmt prog F iniState5 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hIf : evalProgStmt prog F
      (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 10))))
        (.seq (iniToState 0) iniBump)
        (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 32))))
          iniBump
          (.if_ (.ueq (.var "ch") (.lit (.i32 (BitVec.ofNat 32 9))))
            iniBump
            (.if_ (.ueq (.var "ch")
              (.lit (.i32 (BitVec.ofNat 32 13)))) iniBump
              iniAbort)))) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 0) curB hvB kchB chB, .fellThrough) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
      nB iB stB curB hvB kchB chB i 0 hρ hiN hlt64).1
  have hB := (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 0 hρ hiN hlt64)
  simp only [iniState5]
  exact ⟨hIf, hB.2⟩

/-- State-5 space arms: bump on 32/9/13. -/
theorem iniArm5Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState5 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState5]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc10E]
  -- The taken space arm depends on which space class `w` is.
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-5 junk arm: trailing junk aborts. -/
theorem iniArm5Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc10 : (chB == BitVec.ofNat 32 10) = false)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false) :
    evalProgStmt prog F iniState5 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc10E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 10)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc10]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  simp only [iniState5, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc10E,
    evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: after-key arms (state 6) -/

/-- State-6 space arms: bump on 32/9/13. -/
theorem iniArm6Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState6 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState6]
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-6 `=` arm: state 7 + bump. -/
theorem iniArm6Eq (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc : (chB == BitVec.ofNat 32 61) = true) :
    evalProgStmt prog F iniState6 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 7) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 61)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  simp only [iniState6]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_true _ _ _ _ _ _ hcE]
  exact (iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 7 hρ hiN hlt64)

/-- State-6 abort arm: anything but spaces/`=` is malformed. -/
theorem iniArm6Abort (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hc32 : (chB == BitVec.ofNat 32 32) = false)
    (hc9 : (chB == BitVec.ofNat 32 9) = false)
    (hc13 : (chB == BitVec.ofNat 32 13) = false)
    (hc61 : (chB == BitVec.ofNat 32 61) = false) :
    evalProgStmt prog F iniState6 ρ = .error .AssertFail := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hc32E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc32]
  have hc9E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc9]
  have hc13E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 13)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc13]
  have hc61E : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 61)))) ρ = .ok (.b false) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc61]
  simp only [iniState6, iniAbort]
  rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
    evalProgStmt_if_false _ _ _ _ _ _ hc9E,
    evalProgStmt_if_false _ _ _ _ _ _ hc13E,
    evalProgStmt_if_false _ _ _ _ _ _ hc61E]
  exact iniFailOk prog F ρ

/-! ## Body-step lemmas: after-`=` arms (state 7) -/

/-- State-7 space arms: bump on 32/9/13. -/
theorem iniArm7Space (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (w : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hw : w = 32 ∨ w = 9 ∨ w = 13)
    (hc : (chB == BitVec.ofNat 32 w) = true) :
    evalProgStmt prog F iniState7 ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hch : envLookup ρ "ch" = some (.i32 chB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  have hcE : evalExpr (.ueq (.var "ch")
      (.lit (.i32 (BitVec.ofNat 32 w)))) ρ = .ok (.b true) := by
    rw [iniEvalUeqLit _ _ _ _ hch, hc]
  have hu : envUpdate ρ "i" (.u64 (iB + 1)) =
      some (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        stB curB hvB kchB chB) := by
    rw [hρ]; apply iniEnv_update_i
  have hi : envLookup ρ "i" = some (.u64 iB) := by
    rw [hρ]; simp [mkIniEnv, envLookup]
  simp only [iniState7]
  cases hw with
  | inl hw32 =>
    subst hw32
    rw [evalProgStmt_if_true _ _ _ _ _ _ hcE]
    exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
  | inr hw =>
    cases hw with
    | inl hw9 =>
      subst hw9
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 9 32
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu
    | inr hw13 =>
      subst hw13
      have hc32E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 32)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 32
          (by decide) (by decide) (by decide) hc]
      have hc9E : evalExpr (.ueq (.var "ch")
          (.lit (.i32 (BitVec.ofNat 32 9)))) ρ = .ok (.b false) := by
        rw [iniEvalUeqLit _ _ _ _ hch, iniUeqLitNe _ 13 9
          (by decide) (by decide) (by decide) hc]
      rw [evalProgStmt_if_false _ _ _ _ _ _ hc32E,
        evalProgStmt_if_false _ _ _ _ _ _ hc9E,
        evalProgStmt_if_true _ _ _ _ _ _ hcE]
      exact iniBumpShape prog F _ _ iB i hiN hi hlt64 hu

/-- State-7 digit arm, match: the three guards hold, return the
    digit at once. -/
theorem iniArm7DigitRet (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (d : Nat)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hhv : (hvB == BitVec.ofNat 32 1) = true)
    (hcur : (curB == secB) = true)
    (hkch : (kchB == wantB) = true) :
    evalProgStmt prog F (iniDigitArm d) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
  have hhvE : evalExpr (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1)))) ρ = .ok (.b true) := by
    have h : envLookup ρ "have" = some (.i32 hvB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    rw [iniEvalUeqLit _ _ _ _ h, hhv]
  have hcurE : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
      .ok (.b true) := by
    have h1 : envLookup ρ "cur" = some (.i32 curB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "sec" = some (.i32 secB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "cur") ρ = .ok (.i32 curB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "sec") ρ = .ok (.i32 secB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ curB secB hev1 hev2, hcur]
  have hkchE : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
      .ok (.b true) := by
    have h1 : envLookup ρ "kch" = some (.i32 kchB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "want" = some (.i32 wantB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "kch") ρ = .ok (.i32 kchB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "want") ρ = .ok (.i32 wantB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ kchB wantB hev1 hev2, hkch]
  have hret : evalProgStmt prog F
      (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
    have hev : evalExpr (.lit (.i32 (BitVec.ofNat 32 d))) ρ =
        .ok (.i32 (BitVec.ofNat 32 d)) := by
      simp [evalExpr, litVal]
    exact evalProgStmt_return prog F _ ρ _ hev
  have hIf : evalProgStmt prog F (.if_ (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1))))
      (.if_ (.ueq (.var "cur") (.var "sec"))
        (.if_ (.ueq (.var "kch") (.var "want"))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) .skip)
        .skip)
      .skip) ρ =
      .ok (ρ, .returned (.i32 (BitVec.ofNat 32 d))) := by
    rw [evalProgStmt_if_true _ _ _ _ _ _ hhvE,
      evalProgStmt_if_true _ _ _ _ _ _ hcurE,
      evalProgStmt_if_true _ _ _ _ _ _ hkchE]
    exact hret
  simp only [iniDigitArm]
  exact evalProgStmt_seq_returned prog F _ _ ρ ρ _ hIf

/-- State-7 digit arm, miss: at least one guard fails, fall to
    the line end + bump. -/
theorem iniArm7DigitNext (prog : Prog) (F : Nat) (ρ : Env)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (secB wantB : BitVec 32) (nB iB : BitVec 64)
    (stB curB hvB kchB chB : BitVec 32) (i : Nat) (d : Nat)
    (bh bc bk : Bool)
    (hρ : ρ = mkIniEnv lt ls lk dflt secB wantB nB iB
      stB curB hvB kchB chB)
    (hiN : iB.toNat = i) (hlt64 : i + 1 < 2 ^ 64)
    (hhv : (hvB == BitVec.ofNat 32 1) = bh)
    (hcur : (curB == secB) = bc)
    (hkch : (kchB == wantB) = bk)
    (hmiss : ¬(bh = true ∧ bc = true ∧ bk = true)) :
    evalProgStmt prog F (iniDigitArm d) ρ =
      .ok (mkIniEnv lt ls lk dflt secB wantB nB (iB + 1)
        (BitVec.ofNat 32 5) curB hvB kchB chB, .fellThrough) ∧
      (iB + 1).toNat = i + 1 := by
  have hhvE : evalExpr (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1)))) ρ = .ok (.b bh) := by
    have h : envLookup ρ "have" = some (.i32 hvB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    rw [iniEvalUeqLit _ _ _ _ h, hhv]
  have hcurE : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
      .ok (.b bc) := by
    have h1 : envLookup ρ "cur" = some (.i32 curB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "sec" = some (.i32 secB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "cur") ρ = .ok (.i32 curB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "sec") ρ = .ok (.i32 secB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ curB secB hev1 hev2, hcur]
  have hkchE : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
      .ok (.b bk) := by
    have h1 : envLookup ρ "kch" = some (.i32 kchB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have h2 : envLookup ρ "want" = some (.i32 wantB) := by
      rw [hρ]; simp [mkIniEnv, envLookup]
    have hev1 : evalExpr (.var "kch") ρ = .ok (.i32 kchB) :=
      evalExpr_var_hit _ _ _ h1
    have hev2 : evalExpr (.var "want") ρ = .ok (.i32 wantB) :=
      evalExpr_var_hit _ _ _ h2
    rw [evalExpr_ueq_i32 _ _ ρ kchB wantB hev1 hev2, hkch]
  have hB := iniToStateBumpShape prog F ρ lt ls lk dflt secB wantB
    nB iB stB curB hvB kchB chB i 5 hρ hiN hlt64
  -- Each miss leg navigates the three guards to `skip`s, then
  -- runs the state-5 transition + bump. Split lazily: the first
  -- failing guard decides the leg.
  have hIf : evalProgStmt prog F (.if_ (.ueq (.var "have")
      (.lit (.i32 (BitVec.ofNat 32 1))))
      (.if_ (.ueq (.var "cur") (.var "sec"))
        (.if_ (.ueq (.var "kch") (.var "want"))
          (.return_ (.lit (.i32 (BitVec.ofNat 32 d)))) .skip)
        .skip)
      .skip) ρ = .ok (ρ, .fellThrough) := by
    by_cases h1 : bh = true
    · by_cases h2 : bc = true
      · by_cases h3 : bk = true
        · exfalso; exact hmiss ⟨h1, h2, h3⟩
        · -- bk fails.
          have h3f : bk = false := Bool.eq_false_iff.mpr h3
          have g1 : evalExpr (.ueq (.var "have")
              (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
              .ok (.b true) := by
            rw [hhvE, h1]
          have g2 : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
              .ok (.b true) := by
            rw [hcurE, h2]
          have g3 : evalExpr (.ueq (.var "kch") (.var "want")) ρ =
              .ok (.b false) := by
            rw [hkchE, h3f]
          rw [evalProgStmt_if_true _ _ _ _ _ _ g1,
            evalProgStmt_if_true _ _ _ _ _ _ g2,
            evalProgStmt_if_false _ _ _ _ _ _ g3]
          exact iniSkipOk prog F ρ
      · have h2f : bc = false := Bool.eq_false_iff.mpr h2
        have g1 : evalExpr (.ueq (.var "have")
            (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
            .ok (.b true) := by
          rw [hhvE, h1]
        have g2 : evalExpr (.ueq (.var "cur") (.var "sec")) ρ =
            .ok (.b false) := by
          rw [hcurE, h2f]
        rw [evalProgStmt_if_true _ _ _ _ _ _ g1,
          evalProgStmt_if_false _ _ _ _ _ _ g2]
        exact iniSkipOk prog F ρ
    · have h1f : bh = false := Bool.eq_false_iff.mpr h1
      have g1 : evalExpr (.ueq (.var "have")
          (.lit (.i32 (BitVec.ofNat 32 1)))) ρ =
          .ok (.b false) := by
        rw [hhvE, h1f]
      rw [evalProgStmt_if_false _ _ _ _ _ _ g1]
      exact iniSkipOk prog F ρ
  simp only [iniDigitArm]
  exact ⟨evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _
    hIf hB.1, hB.2⟩


/- Part: entry prelude builds the loop environment (split from `Circe.Emit.IniLookup`, line budget;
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
import Circe.Emit.IniLookup.Steps
import Circe.Emit.IniLookup.Loop

/-! ## Entry: prelude builds the loop environment -/

/-- Prelude `let_` chain evaluates to `mkIniEnv` (success case:
    section/key have length 1, bytes exist). -/
theorem iniPreludeOk (prog : Prog) (F : Nat)
    (lt ls lk : List (BitVec 8)) (dflt : BitVec 32)
    (sec want : BitVec 8)
    (hls : ls.length = 1) (hlk : lk.length = 1)
    (hsec : ls[0]? = some sec) (hwant : lk[0]? = some want)
    (hlt64 : lt.length < 2 ^ 64)
    (ρ0 : Env)
    (hρ0 : ρ0 = [("text", .viewVal lt), ("section", .viewVal ls),
      ("key", .viewVal lk), ("dflt", .i32 dflt)]) :
    evalProgStmt prog F
      (.seq (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))))
      (.seq (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))))
      (.seq (.let_ "n" (.u 64) (.viewLen "text"))
      (.seq (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0))))
      (.seq (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
      (.seq (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0))))
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))))))))))) ρ0 =
      .ok (mkIniEnv lt ls lk dflt (sec.signExtend 32) (want.signExtend 32)
        (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0), .fellThrough) := by
  have hs : envLookup ρ0 "section" = some (.viewVal ls) := by
    rw [hρ0]; simp [envLookup]
  have hk : envLookup ρ0 "key" = some (.viewVal lk) := by
    rw [hρ0]; simp [envLookup]
  have ht : envLookup ρ0 "text" = some (.viewVal lt) := by
    rw [hρ0]; simp [envLookup]
  have hlit0 : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 0)) := rfl
  have h0sec : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have h0want : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have hsecE : evalExpr (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (sec.signExtend 32)) := by
    have h0 : ls[(BitVec.ofNat 64 0).toNat]? = some sec := by
      rw [h0sec]; exact hsec
    exact evalExpr_viewAt_some "section" _ ρ0 ls _ sec hs hlit0 h0
  have hwantE : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (want.signExtend 32)) := by
    have h0 : lk[(BitVec.ofNat 64 0).toNat]? = some want := by
      rw [h0want]; exact hwant
    exact evalExpr_viewAt_some "key" _ ρ0 lk _ want hk hlit0 h0
  have hlet : ∀ (x : String) (ty : CType) (e : CExpr) (ρ : Env) (v : Value),
      evalExpr e ρ = .ok v →
      evalProgStmt prog F (.let_ x ty e) ρ = .ok (envExtend ρ x v, .fellThrough) := by
    intro x ty e ρ v h
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F x ty e ρ v h
  have hnE : evalExpr (.viewLen "text") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    have hlen : (BitVec.ofNat 64 lt.length).toNat = lt.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact evalExpr_viewLen_some "text" ρ0 lt ht
  -- Value evals for the remaining lets (lits + viewLen).
  have hlitI32 : ∀ (ρ : Env),
      evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ = .ok (.i32 (BitVec.ofNat 32 0)) := by
    intro ρ; rfl
  have hlitU64 : ∀ (ρ : Env),
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ = .ok (.u64 (BitVec.ofNat 64 0)) := by
    intro ρ; rfl
  have hnE' : ∀ (ρ : Env), envLookup ρ "text" = some (.viewVal lt) →
      evalExpr (.viewLen "text") ρ = .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    intro ρ h
    exact evalExpr_viewLen_some "text" ρ lt h
  -- Nine lets, each extending the env. Chain with seq_trans (all fellThrough).
  have l1 : evalProgStmt prog F
      (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ0 =
      .ok (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)), .fellThrough) :=
    hlet _ _ _ _ _ hsecE
  have l2 : ∀ (ρ1 : Env), ρ1 = envExtend ρ0 "sec" (.i32 (sec.signExtend 32)) →
      evalProgStmt prog F
        (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ1 =
        .ok (envExtend ρ1 "want" (.i32 (want.signExtend 32)), .fellThrough) := by
    intro ρ1 h1
    have hk1 : envLookup ρ1 "key" = some (.viewVal lk) := by
      rw [h1, hρ0]; simp [envLookup, envExtend]
    have hl : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ1 =
        .ok (.u64 (BitVec.ofNat 64 0)) := hlitU64 ρ1
    have hw : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ1 =
        .ok (.i32 (want.signExtend 32)) := by
      have h0 : lk[(BitVec.ofNat 64 0).toNat]? = some want := by
        rw [h0want]; exact hwant
      exact evalExpr_viewAt_some "key" _ ρ1 lk _ want hk1 hl h0
    exact hlet _ _ _ _ _ hw
  -- Intermediate envs (explicit extend chain).
  -- ρ1..ρ9 mirror mkIniEnv; the final equality is by unfolding.
  have l3 : ∀ (ρ2 : Env),
      envLookup ρ2 "text" = some (.viewVal lt) →
      evalProgStmt prog F (.let_ "n" (.u 64) (.viewLen "text")) ρ2 =
        .ok (envExtend ρ2 "n" (.u64 (BitVec.ofNat 64 lt.length)), .fellThrough) := by
    intro ρ2 h2
    exact hlet _ _ _ _ _ (hnE' ρ2 h2)
  have l4 : ∀ (ρ3 : Env),
      evalProgStmt prog F
        (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ3 =
        .ok (envExtend ρ3 "i" (.u64 (BitVec.ofNat 64 0)), .fellThrough) := by
    intro ρ3
    exact hlet _ _ _ _ _ (hlitU64 ρ3)
  have l5 : ∀ (ρ4 : Env),
      evalProgStmt prog F
        (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ4 =
        .ok (envExtend ρ4 "state" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ4
    exact hlet _ _ _ _ _ (hlitI32 ρ4)
  have l6 : ∀ (ρ5 : Env),
      evalProgStmt prog F
        (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ5 =
        .ok (envExtend ρ5 "cur" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ5
    exact hlet _ _ _ _ _ (hlitI32 ρ5)
  have l7 : ∀ (ρ6 : Env),
      evalProgStmt prog F
        (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ6 =
        .ok (envExtend ρ6 "have" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ6
    exact hlet _ _ _ _ _ (hlitI32 ρ6)
  have l8 : ∀ (ρ7 : Env),
      evalProgStmt prog F
        (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ7 =
        .ok (envExtend ρ7 "kch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ7
    exact hlet _ _ _ _ _ (hlitI32 ρ7)
  have l9 : ∀ (ρ8 : Env),
      evalProgStmt prog F
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ8 =
        .ok (envExtend ρ8 "ch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ8
    exact hlet _ _ _ _ _ (hlitI32 ρ8)
  -- Text lookup survives the sec/want extends (different keys).
  have htext1 : envLookup (envExtend ρ0 "sec" (.i32 (sec.signExtend 32))) "text" =
      some (.viewVal lt) := by rw [hρ0]; simp [envLookup, envExtend]
  have htext2 : envLookup
      (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
        "want" (.i32 (want.signExtend 32))) "text" = some (.viewVal lt) := by
    rw [hρ0]; simp [envLookup, envExtend]
  -- Chain the nine lets with seq_trans in one goal-driven exact.
  -- Endpoints (ρ0, mkIniEnv) anchor unification; intermediates solve by matching.
  have hmk : envExtend (envExtend (envExtend (envExtend (envExtend
      (envExtend (envExtend (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
      "want" (.i32 (want.signExtend 32))) "n" (.u64 (BitVec.ofNat 64 lt.length)))
      "i" (.u64 (BitVec.ofNat 64 0))) "state" (.i32 (BitVec.ofNat 32 0)))
      "cur" (.i32 (BitVec.ofNat 32 0))) "have" (.i32 (BitVec.ofNat 32 0)))
      "kch" (.i32 (BitVec.ofNat 32 0))) "ch" (.i32 (BitVec.ofNat 32 0)) =
      mkIniEnv lt ls lk dflt (sec.signExtend 32) (want.signExtend 32)
        (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
        (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) := by
    simp [mkIniEnv, envExtend, hρ0]
  rw [← hmk]
  exact evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ l1
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l2 _ rfl)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l3 _ htext2)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l4 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l5 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l6 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l7 _)
    (evalProgStmt_seq_fallthrough_trans prog F _ _ _ _ _ (l8 _)
      (l9 _))))))))

/-- Entry: guards pass, prelude builds env, loop scans, epilogue + return agree
    with the forward model (success leg). -/
theorem iniLookupEntry (F : Nat) (lt ls lk : List (BitVec 8)) (dflt v : BitVec 32)
    (hF : lt.length + 1 ≤ F) (hlt64 : lt.length < 2 ^ 64)
    (hfwd : iniLookupFwd lt ls lk dflt = .ok v) :
    evalProgFunc iniLookupProg F iniLookupFunc
      [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] = .ok (.i32 v) := by
  have hls : ls.length = 1 := by
    cases Decidable.em (ls.length = 1) with
    | inl h => exact h
    | inr h =>
      have hT : (ls.length != 1) = true := bne_iff_ne.mpr h
      simp [iniLookupFwd, hT] at hfwd
  have hlk : lk.length = 1 := by
    cases Decidable.em (lk.length = 1) with
    | inl h => exact h
    | inr h =>
      have hT : (lk.length != 1) = true := bne_iff_ne.mpr h
      have hlsF : (ls.length != 1) = false := by simp [hls]
      simp [iniLookupFwd, hlsF, hT] at hfwd
  have hex1 : ∃ s, ls = [s] := by
    cases ls with
    | nil => simp at hls
    | cons s t =>
      cases t with
      | nil => exact ⟨s, rfl⟩
      | cons _ _ => simp at hls
  obtain ⟨sec, rfl⟩ := hex1
  have hex2 : ∃ s, lk = [s] := by
    cases lk with
    | nil => simp at hlk
    | cons s t =>
      cases t with
      | nil => exact ⟨s, rfl⟩
      | cons _ _ => simp at hlk
  obtain ⟨want, rfl⟩ := hex2
  have hsec : ([sec] : List (BitVec 8))[0]? = some sec := rfl
  have hwant : ([want] : List (BitVec 8))[0]? = some want := rfl
  -- Unfold forward to the scan (length guards pass, match succeeds).
  have hlsF : (([sec] : List (BitVec 8)).length != 1) = false := rfl
  have hlkF : (([want] : List (BitVec 8)).length != 1) = false := rfl
  have hfwdS : iniFwd lt (sec.signExtend 32) (want.signExtend 32) dflt 0
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
      (BitVec.ofNat 32 0) (lt.length + 1) = .ok v := by
    have h := hfwd
    simp [iniLookupFwd, hlsF, hlkF, hsec, hwant] at h
    exact h
  -- Bind args.
  have hbind : bindArgs iniLookupFunc.args
      [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
      some [("text", .viewVal lt), ("section", .viewVal [sec]),
        ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  let ρ0 : Env := [("text", .viewVal lt), ("section", .viewVal [sec]),
    ("key", .viewVal [want]), ("dflt", .i32 dflt)]
  have hρ0def : ρ0 = [("text", .viewVal lt), ("section", .viewVal [sec]),
      ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  have hρ0 : ρ0 = [("text", .viewVal lt), ("section", .viewVal [sec]),
      ("key", .viewVal [want]), ("dflt", .i32 dflt)] := rfl
  -- Guards: section/key lengths are 1, so both aborts are skipped.
  have hsecLen : evalExpr (.viewLen "section") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    have hs : envLookup ρ0 "section" = some (.viewVal [sec]) := by
      simp [hρ0def, envLookup]
    have h1 : ([sec] : List (BitVec 8)).length = 1 := rfl
    have he := evalExpr_viewLen_some "section" ρ0 [sec] hs
    simpa [h1] using he
  have hkeyLen : evalExpr (.viewLen "key") ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := by
    have hk : envLookup ρ0 "key" = some (.viewVal [want]) := by
      simp [hρ0def, envLookup]
    have h1 : ([want] : List (BitVec 8)).length = 1 := rfl
    have he := evalExpr_viewLen_some "key" ρ0 [want] hk
    simpa [h1] using he
  have hlit1 : evalExpr (.lit (.u64 (BitVec.ofNat 64 1))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 1)) := rfl
  have huneS : evalExpr (.une (.viewLen "section")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ0 = .ok (.b false) := by
    have h := evalExpr_une_u64 _ _ ρ0 _ _ hsecLen hlit1
    simpa using h
  have huneK : evalExpr (.une (.viewLen "key")
      (.lit (.u64 (BitVec.ofNat 64 1)))) ρ0 = .ok (.b false) := by
    have h := evalExpr_une_u64 _ _ ρ0 _ _ hkeyLen hlit1
    simpa using h
  -- Prelude builds mkIniEnv.
  have hpre := iniPreludeOk iniLookupProg F lt [sec] [want] dflt
    sec want rfl rfl rfl rfl hlt64 ρ0 hρ0
  -- Loop scans (fuel: lt.length ≤ F from hF).
  have hloop := iniLoopOk F (lt.length + 1) iniLookupProg
    (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
      (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0))
    lt [sec] [want] dflt
    (sec.signExtend 32) (want.signExtend 32)
    (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
    (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
    (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) 0 v
    rfl rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]) hlt64
    (by omega : lt.length - 0 ≤ F)
    (by omega : lt.length - 0 ≤ lt.length + 1)
    hfwdS
  obtain ⟨ρ', out, heval, iB', stB', curB', hvB', kchB', chB', i',
    hρ', hiN', hor⟩ := hloop
  -- Epilogue + return + assembly, by cases on loop outcome.
  -- Lets (duplicated from prelude for right-nested build).
  have hletE : ∀ (x : String) (ty : CType) (e : CExpr) (ρ : Env) (v : Value),
      evalExpr e ρ = .ok v →
      evalProgStmt iniLookupProg F (.let_ x ty e) ρ = .ok (envExtend ρ x v, .fellThrough) := by
    intro x ty e ρ v h
    simp only [evalProgStmt]
    exact evalStmtFuel_let_ F x ty e ρ v h
  have hsE : envLookup ρ0 "section" = some (.viewVal [sec]) := by
    simp [hρ0def, envLookup]
  have hkE : envLookup ρ0 "key" = some (.viewVal [want]) := by
    simp [hρ0def, envLookup]
  have htE : envLookup ρ0 "text" = some (.viewVal lt) := by
    simp [hρ0def, envLookup]
  have hlit0E : evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ0 =
      .ok (.u64 (BitVec.ofNat 64 0)) := rfl
  have h0secE : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have h0wantE : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have hsecE2 : evalExpr (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (sec.signExtend 32)) := by
    have h0 : ([sec] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some sec := by
      rw [h0secE]; exact hsec
    exact evalExpr_viewAt_some "section" _ ρ0 [sec] _ sec hsE hlit0E h0
  have hwantE2 : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ0 =
      .ok (.i32 (want.signExtend 32)) := by
    have h0 : ([want] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some want := by
      rw [h0wantE]; exact hwant
    exact evalExpr_viewAt_some "key" _ ρ0 [want] _ want hkE hlit0E h0
  have hlitI : ∀ (ρ : Env),
      evalExpr (.lit (.i32 (BitVec.ofNat 32 0))) ρ = .ok (.i32 (BitVec.ofNat 32 0)) := by
    intro ρ; rfl
  have hlitU : ∀ (ρ : Env),
      evalExpr (.lit (.u64 (BitVec.ofNat 64 0))) ρ = .ok (.u64 (BitVec.ofNat 64 0)) := by
    intro ρ; rfl
  have hnE2 : ∀ (ρ : Env), envLookup ρ "text" = some (.viewVal lt) →
      evalExpr (.viewLen "text") ρ = .ok (.u64 (BitVec.ofNat 64 lt.length)) := by
    intro ρ h
    exact evalExpr_viewLen_some "text" ρ lt h
  have htext2E : envLookup
      (envExtend (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)))
        "want" (.i32 (want.signExtend 32))) "text" = some (.viewVal lt) := by
    simp [hρ0def, envLookup, envExtend]
  have l1E : evalProgStmt iniLookupProg F
      (.let_ "sec" (.i 32) (.viewAt "section" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ0 =
      .ok (envExtend ρ0 "sec" (.i32 (sec.signExtend 32)), .fellThrough) :=
    hletE _ _ _ _ _ hsecE2
  have l2E : ∀ (ρ1 : Env), ρ1 = envExtend ρ0 "sec" (.i32 (sec.signExtend 32)) →
      evalProgStmt iniLookupProg F
        (.let_ "want" (.i 32) (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0))))) ρ1 =
        .ok (envExtend ρ1 "want" (.i32 (want.signExtend 32)), .fellThrough) := by
    intro ρ1 h1
    have hk1 : envLookup ρ1 "key" = some (.viewVal [want]) := by
      rw [h1]; simp [hρ0def, envLookup, envExtend]
    have hw : evalExpr (.viewAt "key" (.lit (.u64 (BitVec.ofNat 64 0)))) ρ1 =
        .ok (.i32 (want.signExtend 32)) := by
      have h0 : ([want] : List (BitVec 8))[(BitVec.ofNat 64 0).toNat]? = some want := by
        rw [h0wantE]; exact hwant
      exact evalExpr_viewAt_some "key" _ ρ1 [want] _ want hk1 (hlitU ρ1) h0
    exact hletE _ _ _ _ _ hw
  have l3E : ∀ (ρ2 : Env),
      envLookup ρ2 "text" = some (.viewVal lt) →
      evalProgStmt iniLookupProg F (.let_ "n" (.u 64) (.viewLen "text")) ρ2 =
        .ok (envExtend ρ2 "n" (.u64 (BitVec.ofNat 64 lt.length)), .fellThrough) := by
    intro ρ2 h2
    exact hletE _ _ _ _ _ (hnE2 ρ2 h2)
  have l4E : ∀ (ρ3 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "i" (.u 64) (.lit (.u64 (BitVec.ofNat 64 0)))) ρ3 =
        .ok (envExtend ρ3 "i" (.u64 (BitVec.ofNat 64 0)), .fellThrough) := by
    intro ρ3
    exact hletE _ _ _ _ _ (hlitU ρ3)
  have l5E : ∀ (ρ4 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "state" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ4 =
        .ok (envExtend ρ4 "state" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ4
    exact hletE _ _ _ _ _ (hlitI ρ4)
  have l6E : ∀ (ρ5 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "cur" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ5 =
        .ok (envExtend ρ5 "cur" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ5
    exact hletE _ _ _ _ _ (hlitI ρ5)
  have l7E : ∀ (ρ6 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "have" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ6 =
        .ok (envExtend ρ6 "have" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ6
    exact hletE _ _ _ _ _ (hlitI ρ6)
  have l8E : ∀ (ρ7 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "kch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ7 =
        .ok (envExtend ρ7 "kch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ7
    exact hletE _ _ _ _ _ (hlitI ρ7)
  have l9E : ∀ (ρ8 : Env),
      evalProgStmt iniLookupProg F
        (.let_ "ch" (.i 32) (.lit (.i32 (BitVec.ofNat 32 0)))) ρ8 =
        .ok (envExtend ρ8 "ch" (.i32 (BitVec.ofNat 32 0)), .fellThrough) := by
    intro ρ8
    exact hletE _ _ _ _ _ (hlitI ρ8)
  rcases hor with ⟨hout, _, hepi⟩ | ⟨w, hout, hwv⟩
  · -- FellThrough: states good (hepi rules out aborts), epilogue skips, return dflt.
    have hne2 : stB' ≠ BitVec.ofNat 32 2 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne3 : stB' ≠ BitVec.ofNat 32 3 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne6 : stB' ≠ BitVec.ofNat 32 6 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hne7 : stB' ≠ BitVec.ofNat 32 7 := by
      intro h
      rw [h] at hepi
      simp [iniEpilogueF] at hepi
    have hb2F : ((stB' == BitVec.ofNat 32 2) = false) := by simp [hne2]
    have hb3F : ((stB' == BitVec.ofNat 32 3) = false) := by simp [hne3]
    have hb6F : ((stB' == BitVec.ofNat 32 6) = false) := by simp [hne6]
    have hb7F : ((stB' == BitVec.ofNat 32 7) = false) := by simp [hne7]
    have hstL' : envLookup ρ' "state" = some (.i32 stB') := by
      rw [hρ']; simp [mkIniEnv, envLookup]
    have he2E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 2)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb2F]
    have he3E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 3)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb3F]
    have he6E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 6)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb6F]
    have he7E : evalExpr (.ueq (.var "state")
        (.lit (.i32 (BitVec.ofNat 32 7)))) ρ' = .ok (.b false) := by
      rw [iniEvalUeqLit _ _ _ _ hstL', hb7F]
    have hepiE : evalProgStmt iniLookupProg F iniEpilogue ρ' =
        .ok (ρ', .fellThrough) := by
      simp only [iniEpilogue]
      rw [evalProgStmt_if_false _ _ _ _ _ _ he2E,
        evalProgStmt_if_false _ _ _ _ _ _ he3E,
        evalProgStmt_if_false _ _ _ _ _ _ he6E,
        evalProgStmt_if_false _ _ _ _ _ _ he7E]
      exact iniSkipOk iniLookupProg F ρ'
    have hepiD : iniEpilogueF stB' dflt = .ok dflt := by
      simp [iniEpilogueF, hb2F, hb3F, hb6F, hb7F]
    have hvEq : v = dflt := by
      have h := hepi
      rw [hepiD] at h
      exact (Except.ok.inj h).symm
    have hdflt : envLookup ρ' "dflt" = some (.i32 dflt) := by
      rw [hρ']; simp [mkIniEnv, envLookup]
    have hretE : evalExpr (.var "dflt") ρ' = .ok (.i32 dflt) := by
      simp [evalExpr, hdflt]
    have hret : evalProgStmt iniLookupProg F (.return_ (.var "dflt")) ρ' =
        .ok (ρ', .returned (.i32 dflt)) :=
      evalProgStmt_return iniLookupProg F _ _ _ hretE
    -- Rest = seq loop (seq epilogue return); loop fellThrough, so run tail.
    have htail := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hepiE hret
    have hevalF : evalProgStmt iniLookupProg F iniLoop
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) = .ok (ρ', .fellThrough) := by
      rw [hout] at heval
      exact heval
    have hrest := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hevalF htail
    -- Guards skip (lengths are 1).
    have hg1 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "section") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneS]
      exact iniSkipOk _ _ _
    have hg2 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "key") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneK]
      exact iniSkipOk _ _ _
    -- Right-nested chain matching body.
    have c9 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l9E _) hrest
    have c8 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l8E _) c9
    have c7 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l7E _) c8
    have c6 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l6E _) c7
    have c5 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l5E _) c6
    have c4 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l4E _) c5
    have c3 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l3E _ htext2E) c4
    have c2 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l2E _ rfl) c3
    have c1 := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      l1E c2
    have hbody := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hg1 (evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _ hg2 c1)
    -- hbody returns dflt; v = dflt, so convert and apply evalProgFunc.
    have hbodyV : evalProgStmt iniLookupProg F iniLookupFunc.body ρ0 =
        .ok (ρ', .returned (.i32 v)) := by
      have h := hbody
      rw [←hvEq] at h
      simp only [iniLookupFunc, iniLookupRest] at ⊢
      exact h
    have hfunc : evalProgFunc iniLookupProg F iniLookupFunc
        [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
        .ok (.i32 v) := by
      simp only [evalProgFunc, hbind]
      rw [hbodyV]
    exact hfunc
  · -- Returned w (= v): short-circuit; evalProgFunc delivers w.
    have hevalR : evalProgStmt iniLookupProg F iniLoop
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) =
        .ok (ρ', .returned (.i32 w)) := by
      rw [hout] at heval
      exact heval
    have hrestR : evalProgStmt iniLookupProg F iniLookupRest
        (mkIniEnv lt [sec] [want] dflt (sec.signExtend 32) (want.signExtend 32)
          (BitVec.ofNat 64 lt.length) (BitVec.ofNat 64 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)
          (BitVec.ofNat 32 0) (BitVec.ofNat 32 0)) =
        .ok (ρ', .returned (.i32 w)) :=
      evalProgStmt_seq_returned iniLookupProg F _ _ _ _ _ hevalR
    -- hrestR : eval Rest ... = .ok (ρ', returned w). Guards+prelude as above.
    have hg1 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "section") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneS]
      exact iniSkipOk _ _ _
    have hg2 : evalProgStmt iniLookupProg F
        (.if_ (.une (.viewLen "key") (.lit (.u64 (BitVec.ofNat 64 1))))
          iniAbort .skip) ρ0 = .ok (ρ0, .fellThrough) := by
      rw [evalProgStmt_if_false _ _ _ _ _ _ huneK]
      exact iniSkipOk _ _ _
    have c9R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l9E _) hrestR
    have c8R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l8E _) c9R
    have c7R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l7E _) c8R
    have c6R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l6E _) c7R
    have c5R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l5E _) c6R
    have c4R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l4E _) c5R
    have c3R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l3E _ htext2E) c4R
    have c2R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      (l2E _ rfl) c3R
    have c1R := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      l1E c2R
    have hbodyR := evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _
      hg1 (evalProgStmt_seq_fallthrough_trans iniLookupProg F _ _ _ _ _ hg2 c1R)
    have hbodyV : evalProgStmt iniLookupProg F iniLookupFunc.body ρ0 =
        .ok (ρ', .returned (.i32 v)) := by
      have h := hbodyR
      rw [hwv] at h
      exact h
    have hfunc : evalProgFunc iniLookupProg F iniLookupFunc
        [.viewVal lt, .viewVal [sec], .viewVal [want], .i32 dflt] =
        .ok (.i32 v) := by
      simp only [evalProgFunc, hbind]
      rw [hbodyV]
    exact hfunc


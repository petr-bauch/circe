/-
Circe.Transfer.VecMergeRuns — M1b transfer for the `mergeRuns` helper
of `std::vector<int32_t>` merge sort.

Mem-level mirrors of the eval-level body equations in
`Circe.Emit.VecMergeRuns`: inline `stdVecAt` reads go through
`memEvalExpr_stdVecAt_hit` (length-word-skipping loads), the `tmp`
bound guard through `memEvalExpr_stdVecLen_hit` + `ult_ofNat64_len`,
stores through `memRevVecSet`, and increments through `memRevAssign`
(`envLookup_update_miss` threads lookups across the shadowing
updates). Loop inductions and the entry theorem build on these
mirrors next.
-/
/- Part: fail leg + body mirrors (split from `Circe.Transfer.VecMergeRuns`, line budget;
`Circe.Transfer.VecMergeRuns` re-exports this part). -/
import Circe.Transfer.VecReverse
import Circe.Emit.VecMergeRuns
import Circe.Derived

/-! ## Memory `fail` (the miss-leg abort) -/

/-- Program-level memory `fail` aborts loudly (via the `memEvalStmtFuel`
fallback arm; fuel-split mirrors `evalStmtFuel_fail`). -/
theorem memEvalProgStmt_fail (prog : Prog) (F : Nat) (ρ : Env)
    (m : Mem) (π : Layout) :
    memEvalProgStmt prog F .fail ρ m π = .error .AssertFail := by
  simp only [memEvalProgStmt]
  cases F <;> simp [memEvalStmtFuel, memEvalStmtZero, memEvalStmtWith]

/-! ## Main-body mirrors -/

/-- Main body, take-`i` side, on memory: guard `true`, store, advance. -/
theorem memRunsMainBody_hitI (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lt : List (BitVec 32)) (i j k : BitVec 64)
    (x y w : BitVec 32)
    (aa ab : Addr) (ta tb : Nat) (nA nB : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_tmp : layoutLookup π "tmp" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, nA :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nB :: lt⟩)
    (hmemLen : memLoad m ab tb 0 = .ok (BitVec.ofNat 32 lt.length))
    (hi_env : envLookup ρ "i" = some (.u64 i))
    (hj_env : envLookup ρ "j" = some (.u64 j))
    (hk_env : envLookup ρ "k" = some (.u64 k))
    (ha_env : envLookup ρ "a" = some (.stdVecVal la))
    (htmp_env : envLookup ρ "tmp" = some (.stdVecVal lt))
    (hgetI : la[i.toNat]? = some x) (hgetJ : la[j.toNat]? = some y)
    (hltXY : (x.slt y) = true)
    (hltK : k.toNat < lt.length)
    (hlent : lt.length < 2 ^ 64)
    (hgetK : lt[k.toNat]? = some w)
    (m' : Mem)
    (hstore : memStore m ab tb (k.toNat + 1) x = .ok m')
    (ρ' : Env)
    (hu : envUpdate ρ "tmp" (.stdVecVal (lt.set k.toNat x)) = some ρ')
    (ρI ρK : Env)
    (huI : envUpdate ρ' "i" (.u64 (i + 1)) = some ρI)
    (huK : envUpdate ρI "k" (.u64 (k + 1)) = some ρK) :
    memEvalProgStmt prog F mergeRunsMainBody ρ m π =
      .ok ((ρK, m', π), .fellThrough) := by
  have hvarI : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _ hi_env
  have hloadI : memLoad m aa ta (i.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (i.toNat + 1) (nA :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetI)
  have hagI : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la i x aa ta
      hlay_a ha_env hvarI hevI hloadI hgetI
  have hrIe : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevI hgetI
  have hrI : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      .ok (.i32 x) := hagI.trans hrIe
  have hvarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 j) :=
    evalExpr_var_hit _ _ _ hj_env
  have hloadJ : memLoad m aa ta (j.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (j.toNat + 1) (nA :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetJ)
  have hagJ : memEvalExpr (.stdVecAt "a" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "j") ρ m π la j y aa ta
      hlay_a ha_env hvarJ hevJ hloadJ hgetJ
  have hrJe : evalExpr (.stdVecAt "a" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevJ hgetJ
  have hcmpE : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j"))) ρ =
      .ok (.b (x.slt y)) :=
    evalExpr_slt_i32 _ _ _ _ _ hrIe hrJe
  have hcmp : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j")))
      ρ m π = .ok (.b true) := by
    have h := (memEvalExpr_slt_agree _ _ _ _ _ hagI hagJ).trans hcmpE
    rwa [hltXY] at h
  have hvarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hk_env
  have hlenAg : memEvalExpr (.stdVecLen "tmp") ρ m π =
      evalExpr (.stdVecLen "tmp") ρ :=
    memEvalExpr_stdVecLen_hit "tmp" ρ m π lt ab tb
      hlay_tmp htmp_env hmemLen
  have hgKE : evalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ =
      .ok (.b true) := by
    have hs := evalExpr_stdVecLen_some "tmp" _ lt htmp_env
    have h := evalExpr_ult_u64 _ _ _ _ _ hevK hs
    rwa [ult_ofNat64_len k lt.length hlent, decide_eq_true hltK] at h
  have hgK : memEvalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ m π =
      .ok (.b true) :=
    (memEvalExpr_ult_agree _ _ _ _ _ hvarK hlenAg).trans hgKE
  have hset := memRevVecSet prog F "tmp" (.var "k")
    (.stdVecAt "a" (.var "i")) ρ m π k x ab tb lt w m' ρ'
    (hvarK.trans hevK) hrI htmp_env hlay_tmp hgetK hstore hu
  have hlookI' : envLookup ρ' "i" = some (.u64 i) := by
    have h := envLookup_update_miss ρ "i" "tmp"
      (.stdVecVal (lt.set k.toNat x)) ρ' (by decide) hu
    rw [h, hi_env]
  have hevI' : evalExpr (.var "i") ρ' = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _ hlookI'
  have hev1 : evalExpr (.lit (.u64 1)) ρ' = .ok (.u64 1) := by
    simp [evalExpr, litVal]
  have hevUI : evalExpr (.uadd (.var "i") (.lit (.u64 1))) ρ' =
      .ok (.u64 (i + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevI' hev1
  have hmemI : memEvalExpr (.uadd (.var "i") (.lit (.u64 1))) ρ' m' π =
      .ok (.u64 (i + 1)) :=
    (memEvalExpr_uadd_agree _ _ _ _ _
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevUI
  have hstepI := memRevAssign prog F "i" _ ρ' m' π _ ρI
    hmemI hevUI huI
  have hlookK' : envLookup ρ' "k" = some (.u64 k) := by
    have h := envLookup_update_miss ρ "k" "tmp"
      (.stdVecVal (lt.set k.toNat x)) ρ' (by decide) hu
    rw [h, hk_env]
  have hlookKI : envLookup ρI "k" = some (.u64 k) := by
    have h := envLookup_update_miss ρ' "k" "i" (.u64 (i + 1)) ρI
      (by decide) huI
    rw [h, hlookK']
  have hevK' : evalExpr (.var "k") ρI = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hlookKI
  have hev1K : evalExpr (.lit (.u64 1)) ρI = .ok (.u64 1) := by
    simp [evalExpr, litVal]
  have hevUK : evalExpr (.uadd (.var "k") (.lit (.u64 1))) ρI =
      .ok (.u64 (k + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevK' hev1K
  have hmemK : memEvalExpr (.uadd (.var "k") (.lit (.u64 1))) ρI m' π =
      .ok (.u64 (k + 1)) :=
    (memEvalExpr_uadd_agree _ _ _ _ _
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevUK
  have hstepK := memRevAssign prog F "k" _ ρI m' π _ ρK
    hmemK hevUK huK
  have hseqIK := memEvalProgStmt_seq prog F _ _ ρ' m' π ρI m' π
    ρK m' π .fellThrough hstepI hstepK
  have hthen : memEvalProgStmt prog F
      (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
        (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "i"))) .fail)
        (.seq (.assign "i" (.uadd (.var "i") (.lit (.u64 1))))
          (.assign "k" (.uadd (.var "k") (.lit (.u64 1)))))) ρ m π =
      .ok ((ρK, m', π), .fellThrough) :=
    memEvalProgStmt_seq prog F _ _ ρ m π ρ' m' π ρK m' π .fellThrough
      ((memEvalProgStmt_if_true prog F _ _ _ _ _ _ hgK).trans hset) hseqIK
  exact (memEvalProgStmt_if_true prog F _ _ _ _ _ _ hcmp).trans hthen

/-- Main body, take-`j` side, on memory: guard `false`, store, advance. -/
theorem memRunsMainBody_hitJ (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lt : List (BitVec 32)) (i j k : BitVec 64)
    (x y w : BitVec 32)
    (aa ab : Addr) (ta tb : Nat) (nA nB : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_tmp : layoutLookup π "tmp" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, nA :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nB :: lt⟩)
    (hmemLen : memLoad m ab tb 0 = .ok (BitVec.ofNat 32 lt.length))
    (hi_env : envLookup ρ "i" = some (.u64 i))
    (hj_env : envLookup ρ "j" = some (.u64 j))
    (hk_env : envLookup ρ "k" = some (.u64 k))
    (ha_env : envLookup ρ "a" = some (.stdVecVal la))
    (htmp_env : envLookup ρ "tmp" = some (.stdVecVal lt))
    (hgetI : la[i.toNat]? = some x) (hgetJ : la[j.toNat]? = some y)
    (hltYX : (x.slt y) = false)
    (hltK : k.toNat < lt.length)
    (hlent : lt.length < 2 ^ 64)
    (hgetK : lt[k.toNat]? = some w)
    (m' : Mem)
    (hstore : memStore m ab tb (k.toNat + 1) y = .ok m')
    (ρ' : Env)
    (hu : envUpdate ρ "tmp" (.stdVecVal (lt.set k.toNat y)) = some ρ')
    (ρJ ρK : Env)
    (huJ : envUpdate ρ' "j" (.u64 (j + 1)) = some ρJ)
    (huK : envUpdate ρJ "k" (.u64 (k + 1)) = some ρK) :
    memEvalProgStmt prog F mergeRunsMainBody ρ m π =
      .ok ((ρK, m', π), .fellThrough) := by
  have hvarI : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _ hi_env
  have hloadI : memLoad m aa ta (i.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (i.toNat + 1) (nA :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetI)
  have hagI : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la i x aa ta
      hlay_a ha_env hvarI hevI hloadI hgetI
  have hrIe : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevI hgetI
  have hvarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 j) :=
    evalExpr_var_hit _ _ _ hj_env
  have hloadJ : memLoad m aa ta (j.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (j.toNat + 1) (nA :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetJ)
  have hagJ : memEvalExpr (.stdVecAt "a" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "j") ρ m π la j y aa ta
      hlay_a ha_env hvarJ hevJ hloadJ hgetJ
  have hrJe : evalExpr (.stdVecAt "a" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevJ hgetJ
  have hrJ : memEvalExpr (.stdVecAt "a" (.var "j")) ρ m π =
      .ok (.i32 y) := hagJ.trans hrJe
  have hcmpE : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j"))) ρ =
      .ok (.b (x.slt y)) :=
    evalExpr_slt_i32 _ _ _ _ _ hrIe hrJe
  have hcmp : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j")))
      ρ m π = .ok (.b false) := by
    have h := (memEvalExpr_slt_agree _ _ _ _ _ hagI hagJ).trans hcmpE
    rwa [hltYX] at h
  have hvarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hk_env
  have hlenAg : memEvalExpr (.stdVecLen "tmp") ρ m π =
      evalExpr (.stdVecLen "tmp") ρ :=
    memEvalExpr_stdVecLen_hit "tmp" ρ m π lt ab tb
      hlay_tmp htmp_env hmemLen
  have hgKE : evalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ =
      .ok (.b true) := by
    have hs := evalExpr_stdVecLen_some "tmp" _ lt htmp_env
    have h := evalExpr_ult_u64 _ _ _ _ _ hevK hs
    rwa [ult_ofNat64_len k lt.length hlent, decide_eq_true hltK] at h
  have hgK : memEvalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ m π =
      .ok (.b true) :=
    (memEvalExpr_ult_agree _ _ _ _ _ hvarK hlenAg).trans hgKE
  have hset := memRevVecSet prog F "tmp" (.var "k")
    (.stdVecAt "a" (.var "j")) ρ m π k y ab tb lt w m' ρ'
    (hvarK.trans hevK) hrJ htmp_env hlay_tmp hgetK hstore hu
  have hlookJ' : envLookup ρ' "j" = some (.u64 j) := by
    have h := envLookup_update_miss ρ "j" "tmp"
      (.stdVecVal (lt.set k.toNat y)) ρ' (by decide) hu
    rw [h, hj_env]
  have hevJ' : evalExpr (.var "j") ρ' = .ok (.u64 j) :=
    evalExpr_var_hit _ _ _ hlookJ'
  have hev1 : evalExpr (.lit (.u64 1)) ρ' = .ok (.u64 1) := by
    simp [evalExpr, litVal]
  have hevUJ : evalExpr (.uadd (.var "j") (.lit (.u64 1))) ρ' =
      .ok (.u64 (j + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevJ' hev1
  have hmemJ : memEvalExpr (.uadd (.var "j") (.lit (.u64 1))) ρ' m' π =
      .ok (.u64 (j + 1)) :=
    (memEvalExpr_uadd_agree _ _ _ _ _
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevUJ
  have hstepJ := memRevAssign prog F "j" _ ρ' m' π _ ρJ
    hmemJ hevUJ huJ
  have hlookK' : envLookup ρ' "k" = some (.u64 k) := by
    have h := envLookup_update_miss ρ "k" "tmp"
      (.stdVecVal (lt.set k.toNat y)) ρ' (by decide) hu
    rw [h, hk_env]
  have hlookKJ : envLookup ρJ "k" = some (.u64 k) := by
    have h := envLookup_update_miss ρ' "k" "j" (.u64 (j + 1)) ρJ
      (by decide) huJ
    rw [h, hlookK']
  have hevK' : evalExpr (.var "k") ρJ = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hlookKJ
  have hev1K : evalExpr (.lit (.u64 1)) ρJ = .ok (.u64 1) := by
    simp [evalExpr, litVal]
  have hevUK : evalExpr (.uadd (.var "k") (.lit (.u64 1))) ρJ =
      .ok (.u64 (k + 1)) :=
    evalExpr_uadd_u64 _ _ _ _ _ hevK' hev1K
  have hmemK : memEvalExpr (.uadd (.var "k") (.lit (.u64 1))) ρJ m' π =
      .ok (.u64 (k + 1)) :=
    (memEvalExpr_uadd_agree _ _ _ _ _
      (memEvalExpr_var _ _ _ _) (memEvalExpr_lit _ _ _ _)).trans hevUK
  have hstepK := memRevAssign prog F "k" _ ρJ m' π _ ρK
    hmemK hevUK huK
  have hseqJK := memEvalProgStmt_seq prog F _ _ ρ' m' π ρJ m' π
    ρK m' π .fellThrough hstepJ hstepK
  have hels : memEvalProgStmt prog F
      (.seq (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
        (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "j"))) .fail)
        (.seq (.assign "j" (.uadd (.var "j") (.lit (.u64 1))))
          (.assign "k" (.uadd (.var "k") (.lit (.u64 1)))))) ρ m π =
      .ok ((ρK, m', π), .fellThrough) :=
    memEvalProgStmt_seq prog F _ _ ρ m π ρ' m' π ρK m' π .fellThrough
      ((memEvalProgStmt_if_true prog F _ _ _ _ _ _ hgK).trans hset) hseqJK
  exact (memEvalProgStmt_if_false prog F _ _ _ _ _ _ hcmp).trans hels

/-- Main body, short-`tmp` miss (take-`i` side): loud abort. -/
theorem memRunsMainBody_missI (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lt : List (BitVec 32)) (i j k : BitVec 64)
    (x y : BitVec 32)
    (aa ab : Addr) (ta tb : Nat) (nA nB : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_tmp : layoutLookup π "tmp" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, nA :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nB :: lt⟩)
    (hmemLen : memLoad m ab tb 0 = .ok (BitVec.ofNat 32 lt.length))
    (hi_env : envLookup ρ "i" = some (.u64 i))
    (hj_env : envLookup ρ "j" = some (.u64 j))
    (hk_env : envLookup ρ "k" = some (.u64 k))
    (ha_env : envLookup ρ "a" = some (.stdVecVal la))
    (htmp_env : envLookup ρ "tmp" = some (.stdVecVal lt))
    (hgetI : la[i.toNat]? = some x) (hgetJ : la[j.toNat]? = some y)
    (hltXY : (x.slt y) = true)
    (hltK : ¬ k.toNat < lt.length)
    (hlent : lt.length < 2 ^ 64) :
    memEvalProgStmt prog F mergeRunsMainBody ρ m π =
      .error .AssertFail := by
  have hvarI : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _ hi_env
  have hloadI : memLoad m aa ta (i.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (i.toNat + 1) (nA :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetI)
  have hagI : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la i x aa ta
      hlay_a ha_env hvarI hevI hloadI hgetI
  have hrIe : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevI hgetI
  have hvarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 j) :=
    evalExpr_var_hit _ _ _ hj_env
  have hloadJ : memLoad m aa ta (j.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (j.toNat + 1) (nA :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetJ)
  have hagJ : memEvalExpr (.stdVecAt "a" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "j") ρ m π la j y aa ta
      hlay_a ha_env hvarJ hevJ hloadJ hgetJ
  have hrJe : evalExpr (.stdVecAt "a" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevJ hgetJ
  have hcmpE : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j"))) ρ =
      .ok (.b (x.slt y)) :=
    evalExpr_slt_i32 _ _ _ _ _ hrIe hrJe
  have hcmp : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j")))
      ρ m π = .ok (.b true) := by
    have h := (memEvalExpr_slt_agree _ _ _ _ _ hagI hagJ).trans hcmpE
    rwa [hltXY] at h
  have hvarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hk_env
  have hlenAg : memEvalExpr (.stdVecLen "tmp") ρ m π =
      evalExpr (.stdVecLen "tmp") ρ :=
    memEvalExpr_stdVecLen_hit "tmp" ρ m π lt ab tb
      hlay_tmp htmp_env hmemLen
  have hgKE : evalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ =
      .ok (.b false) := by
    have hs := evalExpr_stdVecLen_some "tmp" _ lt htmp_env
    have h := evalExpr_ult_u64 _ _ _ _ _ hevK hs
    rwa [ult_ofNat64_len k lt.length hlent, decide_eq_false hltK] at h
  have hgK : memEvalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ m π =
      .ok (.b false) :=
    (memEvalExpr_ult_agree _ _ _ _ _ hvarK hlenAg).trans hgKE
  have herr : memEvalProgStmt prog F
      (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
        (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "i"))) .fail)
      ρ m π = .error .AssertFail :=
    (memEvalProgStmt_if_false prog F _ _ _ ρ m π hgK).trans
      (memEvalProgStmt_fail prog F ρ m π)
  unfold mergeRunsMainBody
  rw [memEvalProgStmt_if_true prog F _ _ _ _ _ _ hcmp]
  exact memEvalProgStmt_seq_err prog F _ _ ρ m π .AssertFail herr

/-- Main body, short-`tmp` miss (take-`j` side): loud abort. -/
theorem memRunsMainBody_missJ (prog : Prog) (F : Nat)
    (ρ : Env) (m : Mem) (π : Layout)
    (la lt : List (BitVec 32)) (i j k : BitVec 64)
    (x y : BitVec 32)
    (aa ab : Addr) (ta tb : Nat) (nA nB : BitVec 32)
    (hlay_a : layoutLookup π "a" = some (aa, ta))
    (hlay_tmp : layoutLookup π "tmp" = some (ab, tb))
    (hmem_a : memFind m aa = some ⟨ta, true, nA :: la⟩)
    (hmem_b : memFind m ab = some ⟨tb, true, nB :: lt⟩)
    (hmemLen : memLoad m ab tb 0 = .ok (BitVec.ofNat 32 lt.length))
    (hi_env : envLookup ρ "i" = some (.u64 i))
    (hj_env : envLookup ρ "j" = some (.u64 j))
    (hk_env : envLookup ρ "k" = some (.u64 k))
    (ha_env : envLookup ρ "a" = some (.stdVecVal la))
    (htmp_env : envLookup ρ "tmp" = some (.stdVecVal lt))
    (hgetI : la[i.toNat]? = some x) (hgetJ : la[j.toNat]? = some y)
    (hltYX : (x.slt y) = false)
    (hltK : ¬ k.toNat < lt.length)
    (hlent : lt.length < 2 ^ 64) :
    memEvalProgStmt prog F mergeRunsMainBody ρ m π =
      .error .AssertFail := by
  have hvarI : memEvalExpr (.var "i") ρ m π = evalExpr (.var "i") ρ :=
    memEvalExpr_var _ _ _ _
  have hevI : evalExpr (.var "i") ρ = .ok (.u64 i) :=
    evalExpr_var_hit _ _ _ hi_env
  have hloadI : memLoad m aa ta (i.toNat + 1) = .ok x :=
    memLoad_cellsAt m aa ta (i.toNat + 1) (nA :: la) x hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetI)
  have hagI : memEvalExpr (.stdVecAt "a" (.var "i")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "i")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "i") ρ m π la i x aa ta
      hlay_a ha_env hvarI hevI hloadI hgetI
  have hrIe : evalExpr (.stdVecAt "a" (.var "i")) ρ = .ok (.i32 x) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevI hgetI
  have hvarJ : memEvalExpr (.var "j") ρ m π = evalExpr (.var "j") ρ :=
    memEvalExpr_var _ _ _ _
  have hevJ : evalExpr (.var "j") ρ = .ok (.u64 j) :=
    evalExpr_var_hit _ _ _ hj_env
  have hloadJ : memLoad m aa ta (j.toNat + 1) = .ok y :=
    memLoad_cellsAt m aa ta (j.toNat + 1) (nA :: la) y hmem_a
      (by rw [List.getElem?_cons_succ]; exact hgetJ)
  have hagJ : memEvalExpr (.stdVecAt "a" (.var "j")) ρ m π =
      evalExpr (.stdVecAt "a" (.var "j")) ρ :=
    memEvalExpr_stdVecAt_hit "a" (.var "j") ρ m π la j y aa ta
      hlay_a ha_env hvarJ hevJ hloadJ hgetJ
  have hrJe : evalExpr (.stdVecAt "a" (.var "j")) ρ = .ok (.i32 y) :=
    evalExpr_stdVecAt_some "a" _ _ _ _ _ ha_env hevJ hgetJ
  have hcmpE : evalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j"))) ρ =
      .ok (.b (x.slt y)) :=
    evalExpr_slt_i32 _ _ _ _ _ hrIe hrJe
  have hcmp : memEvalExpr
      (.slt (.stdVecAt "a" (.var "i")) (.stdVecAt "a" (.var "j")))
      ρ m π = .ok (.b false) := by
    have h := (memEvalExpr_slt_agree _ _ _ _ _ hagI hagJ).trans hcmpE
    rwa [hltYX] at h
  have hvarK : memEvalExpr (.var "k") ρ m π = evalExpr (.var "k") ρ :=
    memEvalExpr_var _ _ _ _
  have hevK : evalExpr (.var "k") ρ = .ok (.u64 k) :=
    evalExpr_var_hit _ _ _ hk_env
  have hlenAg : memEvalExpr (.stdVecLen "tmp") ρ m π =
      evalExpr (.stdVecLen "tmp") ρ :=
    memEvalExpr_stdVecLen_hit "tmp" ρ m π lt ab tb
      hlay_tmp htmp_env hmemLen
  have hgKE : evalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ =
      .ok (.b false) := by
    have hs := evalExpr_stdVecLen_some "tmp" _ lt htmp_env
    have h := evalExpr_ult_u64 _ _ _ _ _ hevK hs
    rwa [ult_ofNat64_len k lt.length hlent, decide_eq_false hltK] at h
  have hgK : memEvalExpr (.ult (.var "k") (.stdVecLen "tmp")) ρ m π =
      .ok (.b false) :=
    (memEvalExpr_ult_agree _ _ _ _ _ hvarK hlenAg).trans hgKE
  have herr : memEvalProgStmt prog F
      (.if_ (.ult (.var "k") (.stdVecLen "tmp"))
        (.vecSet "tmp" (.var "k") (.stdVecAt "a" (.var "j"))) .fail)
      ρ m π = .error .AssertFail :=
    (memEvalProgStmt_if_false prog F _ _ _ ρ m π hgK).trans
      (memEvalProgStmt_fail prog F ρ m π)
  unfold mergeRunsMainBody
  rw [memEvalProgStmt_if_false prog F _ _ _ _ _ _ hcmp]
  exact memEvalProgStmt_seq_err prog F _ _ ρ m π .AssertFail herr


/-
Circe.Emit.DijkstraShell — Step 5.3: the R4 whole-program
shell over the proved Dijkstra kernel, on the generalized
`MainShell` kit (`Circe.Emit.MainShell`), following the
P5-close INI precedent: stdin text decodes (purely) to the
kernel input discipline (`1 ≤ n ≤ 64`, weights `0` or
`1..99`), the proved entry forward runs, the answer word
prints; malformed input aborts loudly (nothing printed,
nonzero exit — the native driver's contract in
`tests/diff/driver_dijkstra_main.cpp`, which is the
differential oracle). Unreachable destinations answer
`INF = 1_000_000_000`.

Agreement is proved against the independent Bellman–Ford
oracle (`bfRounds` from `Circe.Contracts.VecBellmanFord`)
through the two kernel characterizations: the Dijkstra
kernel (`dijkstra_kernel_dst`: `INF` iff no path, else
optimal) and BF optimality (`bf_upper` + `bf_facade`).
The entry/walk decomposition hypotheses are explicit
(the house hypothesis-form, mirroring `dijkstra_contract`);
fuel adequacy at the shell's fixed fuel is covered
differentially by `DiffDijkstraShell` against the native
split binary, as with every fuel-indexed forward.
-/
import Circe.Emit.MainShell
import Circe.Emit.VecDijkstra.Entry
import Circe.Contracts.VecDijkstra
import Circe.Contracts.VecBellmanFord

namespace DijkstraShell

open MainShell

/-- Shell fuel for the entry forward (loops are bounded by
    `n ≤ 64`; adequacy is diff-covered, see header). -/
def SHELL_FUEL : Nat := 100000

/-- Kernel run over decoded lists: entry forward at fuel
    `F`, answer is the final `dist[dst]` word. -/
def dijkstraShellRun (F : Nat) (mL : List (BitVec 32))
    (n src dst : Nat) : Result (BitVec 32) :=
  match dijkstraEntryFwd F mL (List.replicate n 0)
      (List.replicate n 0) (List.replicate n 0)
      (List.replicate n 0)
      (BitVec.ofNat 64 n) (BitVec.ofNat 64 src)
      (BitVec.ofNat 64 dst) with
  | .ok (_, distF, _, _, _) =>
    match distF[dst]? with
    | some d => .ok d
    | none => .error .AssertFail
  | .error e => .error e

/-- Independent oracle: Bellman–Ford rounds over the
    matrix weight function, `INF` when unreachable. -/
def dijkstraShellOracle (mL : List (BitVec 32))
    (n src dst : Nat) : BitVec 32 :=
  match BFKernel.bfRounds (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) n src n dst with
  | none => dijkstraInf
  | some d => BitVec.ofNat 32 d

/-- Whole-program modeled `main`: decode stdin bytes
    (`n`, then `n*n` weights, then `src dst` — unsigned
    decimal fields only), validate the kernel discipline,
    run the kernel, answer `dist[dst]`. -/
def dijkstraShellFwd (bytes : List (BitVec 8)) :
    Result (BitVec 32) :=
  match shellParseInts bytes with
  | .error e => .error e
  | .ok [] => .error .AssertFail
  | .ok (n :: rest) =>
    if !(1 ≤ n ∧ n ≤ 64) then .error .AssertFail
    else if rest.length != n * n + 2 then .error .AssertFail
    else
      let ws := rest.take (n * n)
      match rest[n * n]?, rest[n * n + 1]? with
      | some src, some dst =>
        if ws.any (fun w => 99 < w) || n ≤ src || n ≤ dst then
          .error .AssertFail
        else
          dijkstraShellRun SHELL_FUEL
            (ws.map (BitVec.ofNat 32)) n src dst
      | _, _ => .error .AssertFail

/-- The reversal forward preserves the buffer length
    (in-place swaps), like the walk's length lemma. -/
theorem dijkstraReverseFwd_length (F : Nat)
    (pathL : List (BitVec 32)) (len i : BitVec 64)
    (pathL' : List (BitVec 32)) (i' : BitVec 64)
    (hfwd : dijkstraReverseFwd F pathL len i =
      .ok (pathL', i')) :
    pathL'.length = pathL.length := by
  induction F generalizing pathL len i pathL' i' with
  | zero =>
    simp only [dijkstraReverseFwd] at hfwd
    by_cases hcond : (2 * i + 1).ult len = true
    · rw [if_pos hcond] at hfwd
      cases hfwd
    · rw [if_neg (by simpa using hcond)] at hfwd
      injection hfwd with h1
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1]
  | succ F ih =>
    simp only [dijkstraReverseFwd] at hfwd
    by_cases hcond : (2 * i + 1).ult len = true
    · rw [if_pos hcond] at hfwd
      match hget1 : pathL[i.toNat]? with
      | none =>
        rw [hget1] at hfwd
        cases hfwd
      | some tv =>
        rw [hget1] at hfwd
        match hget2 : pathL[(len - 1 - i).toNat]? with
        | none =>
          rw [hget2] at hfwd
          cases hfwd
        | some tv2 =>
          rw [hget2] at hfwd
          have hlen := ih _ _ _ _ _ hfwd
          simpa [List.length_set] using hlen
    · rw [if_neg (by simpa using hcond)] at hfwd
      injection hfwd with h1
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1]

/-- Type equality for `DPath` endpoint transport (no
    Mathlib `congrArg₂` in this build). -/
def dpathCastEq (w : Nat → Nat → Nat) {u v u' v' : Nat}
    (e1 : u = u') (e2 : v = v') :
    DijkstraKernel.DPath w u v = DijkstraKernel.DPath w u' v' :=
  (congrArg (fun f : Nat → Type => f v)
    (congrArg (DijkstraKernel.DPath w) e1)).trans
    (congrArg (DijkstraKernel.DPath w u') e2)

/-- Weight-function range for the BF oracle: nonzero
    `dijkstraW` entries stay inside the matrix. -/
theorem dijkstraW_range (mL : List (BitVec 32)) (nn : BitVec 64)
    {a b : Nat}
    (hab : DijkstraKernel.dijkstraW mL nn a b ≠ 0) :
    a < nn.toNat ∧ b < nn.toNat := by
  unfold DijkstraKernel.dijkstraW at hab
  by_cases hc : a < nn.toNat ∧ b < nn.toNat
  · exact hc
  · rw [if_neg hc] at hab
    exact absurd rfl hab

/-- Kernel-vs-BF agreement for the shell run (conditional
    on the entry decomposition, house hypothesis-form):
    the kernel answer word equals the Bellman–Ford oracle
    word on every in-discipline input. Proof: the kernel
    characterization (`dijkstra_kernel_dst`) and the
    contract's prev-chain coincide with BF optimality
    (`bf_upper` on the contract chain, `bf_facade`'s path
    under the kernel lower bound) — the two optimal values
    are equal; `INF` agrees via the no-path leg. -/
theorem dijkstraShellRun_agree (F : Nat) (mL : List (BitVec 32))
    (n src dst : Nat)
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hmlen : mL.length = n * n)
    (hw : ∀ (i : Nat) (w : BitVec 32), mL[i]? = some w →
      w = BitVec.ofNat 32 0 ∨ 1 ≤ w.toNat ∧ w.toNat ≤ 99)
    (hsrc : src < n) (hdst : dst < n)
    (dist1 prev1 done1 : List (BitVec 32)) (i1 : BitVec 64)
    (hinit : dijkstraInitFwd F (List.replicate n 0)
      (List.replicate n 0) (List.replicate n 0)
      (BitVec.ofNat 64 n) 0 = .ok (dist1, prev1, done1, i1))
    (dist3 prev3 done3 : List (BitVec 32)) (settled3 : BitVec 64)
    (houter : dijkstraOuterFwd F mL
      (dist1.set src (BitVec.ofNat 32 0))
      (prev1.set src dijkstraNegOne) done1
      (BitVec.ofNat 64 n) 0 =
        .ok (dist3, prev3, done3, settled3))
    (d : BitVec 32) (hdd : dist3[dst]? = some d)
    (path1 : List (BitVec 32)) (len1 cur1 : BitVec 64)
    (hwalk : dijkstraWalkFwd F (List.replicate n 0) prev3 0
      (BitVec.ofNat 64 dst) (BitVec.ofNat 64 src) =
        .ok (path1, len1, cur1))
    (path2 : List (BitVec 32)) (len2 : BitVec 64)
    (happend : dijkstraSrcAppendFwd path1 len1
      (BitVec.ofNat 64 src) = .ok (path2, len2))
    (path3 : List (BitVec 32)) (i3 : BitVec 64)
    (hreverse : dijkstraReverseFwd F path2 len2 0 =
      .ok (path3, i3)) :
    dijkstraShellRun F mL n src dst =
      .ok (dijkstraShellOracle mL n src dst) := by
  have hnt : (BitVec.ofNat 64 n).toNat = n :=
    ofNat64_toNat n (by omega)
  have hst : (BitVec.ofNat 64 src).toNat = src :=
    ofNat64_toNat src (by omega)
  have hdt : (BitVec.ofNat 64 dst).toNat = dst :=
    ofNat64_toNat dst (by omega)
  have hmlen' : mL.length =
      (BitVec.ofNat 64 n).toNat * (BitVec.ofNat 64 n).toNat := by
    rw [hnt]; exact hmlen
  have hsrc' : (BitVec.ofNat 64 src).toNat <
      (BitVec.ofNat 64 n).toNat := by rw [hst, hnt]; exact hsrc
  have hdst' : (BitVec.ofNat 64 dst).toNat <
      (BitVec.ofNat 64 n).toNat := by rw [hdt, hnt]; exact hdst
  have hkern := DijkstraKernel.dijkstra_kernel_dst F mL
    (List.replicate n 0) (List.replicate n 0) (List.replicate n 0)
    (BitVec.ofNat 64 n) (BitVec.ofNat 64 src)
    (by rw [hnt]; exact hn1) (by rw [hnt]; exact hn64)
    (by rw [hnt]; exact hmlen)
    (by simp [hnt]) (by simp [hnt]) (by simp [hnt])
    hw hsrc'
    dist1 prev1 done1 i1 hinit
    dist3 prev3 done3 settled3 (by rw [hst]; exact houter)
    (BitVec.ofNat 64 dst) hdst' d (by rw [hdt]; exact hdd)
  have hcontract := DijkstraKernel.dijkstra_contract F mL
    (List.replicate n 0) (List.replicate n 0) (List.replicate n 0)
    (List.replicate n 0)
    (BitVec.ofNat 64 n) (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)
    (by rw [hnt]; exact hn1) (by rw [hnt]; exact hn64)
    (by rw [hnt]; exact hmlen)
    (by simp [hnt]) (by simp [hnt]) (by simp [hnt]) (by simp [hnt])
    hw hsrc' hdst'
    dist1 prev1 done1 i1 hinit
    dist3 prev3 done3 settled3 (by rw [hst]; exact houter)
    d (by rw [hdt]; exact hdd)
  have hwR : ∀ a b, DijkstraKernel.dijkstraW mL
        (BitVec.ofNat 64 n) a b ≠ 0 → a < n ∧ b < n := by
    intro a b hab
    have h := dijkstraW_range mL (BitVec.ofNat 64 n) hab
    rwa [hnt] at h
  -- The shell run evaluates to `.ok d` by decomposition.
  have hrun : dijkstraShellRun F mL n src dst = .ok d := by
    have hlen := dijkstraInitFwd_lengths F (List.replicate n 0)
      (List.replicate n 0) (List.replicate n 0)
      (BitVec.ofNat 64 n) 0 dist1 prev1 done1 i1 hinit
    have hd1len : dist1.length = n := by
      rw [hlen.1]; simp
    have hp1len : prev1.length = n := by
      rw [hlen.2.1]; simp
    obtain ⟨vsrc, hsrc1⟩ :
        ∃ v, dist1[(BitVec.ofNat 64 src).toNat]? = some v := by
      rw [hst]
      exact ⟨dist1[src]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨vprev, hprev1⟩ :
        ∃ v, prev1[(BitVec.ofNat 64 src).toNat]? = some v := by
      rw [hst]
      exact ⟨prev1[src]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hdd' : dist3[(BitVec.ofNat 64 dst).toNat]? = some d := by
      rw [hdt]; exact hdd
    have houter' : dijkstraOuterFwd F mL
        (dist1.set (BitVec.ofNat 64 src).toNat (BitVec.ofNat 32 0))
        (prev1.set (BitVec.ofNat 64 src).toNat dijkstraNegOne) done1
        (BitVec.ofNat 64 n) 0 =
          .ok (dist3, prev3, done3, settled3) := by
      rw [hst]; exact houter
    have hentry : dijkstraEntryFwd F mL (List.replicate n 0)
        (List.replicate n 0) (List.replicate n 0) (List.replicate n 0)
        (BitVec.ofNat 64 n) (BitVec.ofNat 64 src)
        (BitVec.ofNat 64 dst) =
        if d == dijkstraInf then
          .ok (0, dist3, prev3, done3, List.replicate n 0)
        else
          .ok (len2, dist3, prev3, done3, path3) := by
      by_cases hinf : d = dijkstraInf
      · simp only [dijkstraEntryFwd, hinit, hsrc1, hprev1, houter', hdd',
          ite_true, ite_false, hinf,
          show ((dijkstraInf == dijkstraInf) = true) from by decide]
      · simp only [dijkstraEntryFwd, hinit, hsrc1, hprev1, houter', hdd',
          hwalk, happend, hreverse, ite_true, ite_false,
          show ¬((d == dijkstraInf) = true) from by simp [hinf]]
    unfold dijkstraShellRun
    rw [hentry]
    by_cases hinf : d = dijkstraInf <;> simp [hinf, hdd]
  rw [hrun]
  unfold dijkstraShellOracle
  by_cases hinf : d = dijkstraInf
  · rw [hinf]
    cases hb : BFKernel.bfRounds
        (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) n src n dst with
    | none => rfl
    | some d' =>
      exfalso
      obtain ⟨p, -, -⟩ := BFKernel.bf_facade
        (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) n src dst
        hwR d' hb
      have hp : DijkstraKernel.DPath
          (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n))
          (BitVec.ofNat 64 src).toNat (BitVec.ofNat 64 dst).toNat :=
        cast (dpathCastEq _ hst.symm hdt.symm) p
      exact (hkern.1 hinf) hp
  · obtain ⟨hfw_ex, hlb⟩ := hcontract.2 hinf
      path1 len1 cur1 hwalk
      path2 len2 happend path3 i3 hreverse
    obtain ⟨fw, hhead, hlast, hfwEq, hchain, hcost⟩ := hfw_ex
    have hpathlen : path3.length = n := by
      rw [dijkstraReverseFwd_length F path2 len2 0 path3 i3 hreverse]
      have h2 : path2.length = path1.length := by
        cases hlen1 : path1[len1.toNat]? with
        | none =>
          simp [dijkstraSrcAppendFwd, hlen1] at happend
        | some _ =>
          have h := happend
          simp only [dijkstraSrcAppendFwd, hlen1, Except.ok.injEq,
            Prod.mk.injEq] at h
          rw [← h.1, List.length_set]
      rw [h2]
      have h1 := dijkstraWalkFwd_length F (List.replicate n 0)
        prev3 0 (BitVec.ofNat 64 dst) (BitVec.ofNat 64 src)
        path1 len1 cur1 hwalk
      rw [h1]; simp
    have hfwlen : fw.length ≤ n := by
      rw [← hfwEq]
      calc ((path3.take len2.toNat).map BitVec.toNat).length
          = (path3.take len2.toNat).length := by simp
        _ ≤ path3.length := by
          rw [List.length_take]; exact Nat.min_le_right _ _
        _ = n := hpathlen
    have hhead' : fw.head? = some src := by
      have h := hhead; rwa [hst] at h
    have hlast' : fw.getLast? = some dst := by
      have h := hlast; rwa [hdt] at h
    obtain ⟨d', hd', hd'le⟩ := BFKernel.bf_upper
      (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) n src
      hwR n dst fw hhead' hlast' (by omega) hchain
    obtain ⟨p', hp'cost, -⟩ := BFKernel.bf_facade
      (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) n src dst
      hwR d' hd'
    have hcostcast : ∀ {u v u' v' : Nat}
        (q : DijkstraKernel.DPath
          (DijkstraKernel.dijkstraW mL (BitVec.ofNat 64 n)) u v)
        (e1 : u = u') (e2 : v = v'),
        (cast (dpathCastEq _ e1 e2) q).cost = q.cost := by
      intro u v u' v' q e1 e2
      subst e1; subst e2; rfl
    have hle1 : d.toNat ≤ d' := by
      have h := (hkern.2 hinf).1
        (cast (dpathCastEq _ hst.symm hdt.symm) p')
      rw [hcostcast p' hst.symm hdt.symm, hp'cost] at h
      exact h
    have hle2 : d' ≤ d.toNat := by
      rwa [hcost] at hd'le
    have heq : d.toNat = d' := by omega
    rw [hd']
    show Except.ok d = Except.ok (BitVec.ofNat 32 d')
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    have hdlt : d' < 2 ^ 32 := by
      rw [← heq]; exact d.isLt
    rw [Nat.mod_eq_of_lt hdlt]
    exact heq

/-- Decode-valid inputs run the kernel: the byte shell on
    a well-formed token stream equals the list-level run. -/
theorem dijkstraShellFwd_eq_run (bytes : List (BitVec 8))
    (ws : List Nat) (n src dst : Nat)
    (hparse : shellParseInts bytes = .ok (n :: (ws ++ [src, dst])))
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hwslen : ws.length = n * n)
    (hwsbound : ∀ w ∈ ws, w ≤ 99) (hsrc : src < n) (hdst : dst < n) :
    dijkstraShellFwd bytes =
      dijkstraShellRun SHELL_FUEL (ws.map (BitVec.ofNat 32))
        n src dst := by
  have hrestlen : (ws ++ [src, dst]).length = n * n + 2 := by
    simp [hwslen]
  have htake : (ws ++ [src, dst]).take (n * n) = ws := by
    rw [← hwslen]
    exact List.take_left
  have hsrcIdx : (ws ++ [src, dst])[n * n]? = some src := by
    rw [← hwslen, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hdstIdx : (ws ++ [src, dst])[n * n + 1]? = some dst := by
    rw [← hwslen, List.getElem?_append_right (by omega)]
    simp
  have hany : ws.any (fun w => 99 < w) = false := by
    rw [List.any_eq_false]
    intro w hw
    have hb := hwsbound w hw
    exact fun h => Nat.not_lt.mpr hb (of_decide_eq_true h)
  have e1 : (ws ++ [src, dst])[n * n]'(by omega) = src := by
    have h := hsrcIdx
    rw [List.getElem?_eq_getElem (by omega :
      n * n < (ws ++ [src, dst]).length)] at h
    exact Option.some.inj h
  have e2 : (ws ++ [src, dst])[n * n + 1]'(by omega) = dst := by
    have h := hdstIdx
    rw [List.getElem?_eq_getElem (by omega :
      n * n + 1 < (ws ++ [src, dst]).length)] at h
    exact Option.some.inj h
  unfold dijkstraShellFwd
  simp [hparse, hrestlen, htake, hsrcIdx, hdstIdx, hany, hn1, hn64, e1, e2,
    show ¬ n ≤ src from by omega, show ¬ n ≤ dst from by omega]

/-- Malformed input aborts loudly: decode errors propagate
    unchanged (nothing printed, nonzero exit class). -/
theorem dijkstraShellFwd_malformed (bytes : List (BitVec 8))
    (e : Panic) (h : shellParseInts bytes = .error e) :
    dijkstraShellFwd bytes = .error e := by
  simp [dijkstraShellFwd, h]

/-- Step 5.5 sliced agreement (the milestone-S trust rule over
    the split-Dijkstra program): on decode-valid input the
    byte shell equals `.ok d` whenever the stubbed kernel-cone
    contracts hold — `hker`, the kernel entry equation at the
    shell's fixed fuel, and `hdst`, its answer-word
    characterization (`dist[dst]`). The kernel forwards are
    hypotheses of this theorem, never re-proved and never
    axioms (spike D3); the sliced translation lists the kernel
    cone by name in its file header (`Circe.Emit.Slice`,
    asserted by `GoldenSlice5`), and admission of the shell
    cone over the merged module goes through
    `Lower.lowerSliceOf` with the kernel cone as signature
    stubs. Discharging `hker`/`hdst` on clean inputs is the
    kernel contract's job (`dijkstraShellRun_agree`'s
    entry-decomposition hypotheses), exactly as the INI slice
    discharges its stub equations via `iniLookupFwdEq`. -/
theorem dijkstraShellSliced_agree (bytes : List (BitVec 8))
    (ws : List Nat) (n src dst : Nat)
    (hparse : shellParseInts bytes = .ok (n :: (ws ++ [src, dst])))
    (hn1 : 1 ≤ n) (hn64 : n ≤ 64) (hwslen : ws.length = n * n)
    (hwsbound : ∀ w ∈ ws, w ≤ 99) (hsrc : src < n) (hdstlt : dst < n)
    (c : BitVec 64) (dist prev done path : List (BitVec 32))
    (d : BitVec 32)
    (hker : dijkstraEntryFwd SHELL_FUEL (ws.map (BitVec.ofNat 32))
      (List.replicate n 0) (List.replicate n 0) (List.replicate n 0)
      (List.replicate n 0) (BitVec.ofNat 64 n) (BitVec.ofNat 64 src)
      (BitVec.ofNat 64 dst) = .ok (c, dist, prev, done, path))
    (hdst : dist[dst]? = some d) :
    dijkstraShellFwd bytes = .ok d := by
  rw [dijkstraShellFwd_eq_run bytes ws n src dst hparse hn1 hn64 hwslen
    hwsbound hsrc hdstlt]
  unfold dijkstraShellRun
  rw [hker]
  simp [hdst]

end DijkstraShell

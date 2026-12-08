module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutageArming
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.EngineReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OutageWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedAssembly
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage protection on the native dynasty run

`native_outage_protected`: under the Goldilocks contract's outage premise and the
consumption-time pair budget, the confirmed read of a source ready at `T` is an ancestor of the
confirmed read of every reader ready at a time `t ∈ [b₁ + recovery·ΔAC, horizon]`, both read on
the native projected history at the end-of-time cuts. The shifted committee participation is
taken on the run's actual vote-role selection. -/

namespace Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape Compose.Growing

variable {V : Type} [Fintype V] [DecidableEq V]
  (S : Setup) (A : ContractAssumptions S) (P : ∀ n, PolicyConfig n)
  (run : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
  (hn : 1 ≤ Fintype.card V) (hv : run.2.ExecutionValid)
  (hcol : ¬ run.2.HashCollision)

include hv hcol

/-- **Native outage protection**: the source's confirmed read at its end-of-time cut of `T` is an
honest ancestor of every ready reader's confirmed read at its end-of-time cut of `t`, for
`b₁ + recovery·ΔAC ≤ t ≤ horizon`. -/
theorem native_outage_protected
    {X : External (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).toSystem}
    {T b₀ b₁ : Time}
    (hout : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Outage X
      (goldilocksContract A (contract_coefficients S A)) T b₀ b₁ run)
    (hb : Valset.PairBudget _ (AsChainShape.interface S P)
      ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).aheadDur
        (goldilocksContract A (contract_coefficients S A)) run) run)
    (hsl : ∀ δ : Time, 0 ≤ δ →
      δ ≤ ((goldilocksContract A (contract_coefficients S A)).params.η : Time) * run.1.ΔAC →
      run.2.point.CommitteeSleepyOn
        (fun t => (run.2.sel (S.vote.voteRole ((S.params (Model.pubOf run.1) hn).slot
          (max 0 (t - δ))))).map run.2.key.toEmbedding)
        (goldilocksContract A (contract_coefficients S A)).params.θ
        (((goldilocksContract A (contract_coefficients S A)).params.η : Time) * run.1.ΔAC)
        (max ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).cDur
            (goldilocksContract A (contract_coefficients S A)) run)
          (((goldilocksContract A (contract_coefficients S A)).params.η : Time) * run.1.ΔAC - 1))
        ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).committeeAheadDur
          (goldilocksContract A (contract_coefficients S A)) run) 0 run.2.horizon)
    {v w : V} {t : Time}
    (hvT : run.2.point.Ready ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) run) v T)
    (hrec : (WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).recoveryAt
      (goldilocksContract A (contract_coefficients S A)) b₁ run ≤ t)
    (hth : t ≤ run.2.horizon)
    (hwt : run.2.point.Ready ((WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).cDur
      (goldilocksContract A (contract_coefficients S A)) run) w t) :
    Anc ((projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn).HonestBlocksAt
        (fun u => {x | run.2.key x ∉ run.2.faultyAt u}))
      (Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) (run.2.ownKey v)
        (Simulation.nativeCutMap S (fun n => (P n).toFGPolicy) run.2 hn
          ((chainTrace run.2).endCut T)) T)
      (Regimes.readAfter (projectedTrace S (fun n => (P n).toFGPolicy) run.2 hn) (run.2.ownKey w)
        (Simulation.nativeCutMap S (fun n => (P n).toFGPolicy) run.2 hn
          ((chainTrace run.2).endCut t)) t) := by
  classical
  let policy := fun n => (P n).toFGPolicy
  let sys := WSys (AsChainShape.goldilocks S policy) V
  let K := goldilocksContract A (contract_coefficients S A)
  let sp := S.params (Model.pubOf run.1) hn
  let tr := projectedTrace S policy run.2 hn
  let H : Time → Set (Fin (Fintype.card V)) := fun u => {x | run.2.key x ∉ run.2.faultyAt u}
  have hΔ : (1 : Time) ≤ run.1.ΔAC := run.1.ΔAC_pos
  have hΔs : sp.Δ = run.1.ΔAC := rfl
  have hcD : sys.cDur K run = 19 * run.1.ΔAC := by
    change ((contract_catchUp S A : Nat) : Time) * run.1.ΔAC = 19 * run.1.ΔAC
    rw [show (contract_catchUp S A : Nat) = 19 from rfl]
    norm_num
  have hahead : sys.aheadDur K run = 5 * run.1.ΔAC := by
    change ((5 : Nat) : Time) * run.1.ΔAC = 5 * run.1.ΔAC
    norm_num
  have hcahead : sys.committeeAheadDur K run = 5 * run.1.ΔAC := by
    change ((5 : Nat) : Time) * run.1.ΔAC = 5 * run.1.ΔAC
    norm_num
  have hrecov : sys.recoveryAt K b₁ run = b₁ + 9 * run.1.ΔAC := by
    change b₁ + ((9 : Nat) : Time) * run.1.ΔAC = b₁ + 9 * run.1.ΔAC
    norm_num
  have hθ : K.params.θ = 1 / 2 := rfl
  obtain ⟨hT0, hlag, hnum, hr, ha0, haj, hzj, hz0, hz, hη, haη, hac, hwin, hc8⟩ :=
    native_outage_window S A policy run.2 hn hv hout
  have hTb₀ : T ≤ b₀ := by
    have : (0 : Time) ≤ (4 * sp.k + 6) * sp.Δ := by positivity
    linarith
  have hb₀₁ : b₀ ≤ b₁ := hnum.2.2.2.1
  rw [hrecov] at hrec
  have hTt : T ≤ t := by linarith
  have hTh : T ≤ run.2.horizon := hTt.trans hth
  have hsh : b₀ ≤ run.2.horizon := by linarith
  have ht0 : 0 ≤ t := hT0.trans hTt
  have hcD0 : 0 ≤ sys.cDur K run := by rw [hcD]; linarith
  -- the source's honest read point
  obtain ⟨hcutT, -, -, -⟩ :=
    native_ready_endCut_read_point S policy run.2 hn hv hcD0 hT0 hTh hvT
  have hR : Generic.HonestReadPoint tr H run.2.horizon (run.2.ownKey v)
      (Simulation.nativeCutMap S policy run.2 hn ((chainTrace run.2).endCut T)) T :=
    ⟨by
      change run.2.key (run.2.key.symm v) ∉ run.2.faultyAt T
      rw [Equiv.apply_symm_apply]
      exact hvT.1, ⟨hcutT.1, hcutT.2.le⟩, hT0, hTh⟩
  -- the native lock package from the outage premise
  have hnet : run.2.log.OutageNet run.2.point b₀ b₁ :=
    ⟨(Model.sysOf_delivers_iff run.2 _ _ _).mp hout.net.1,
      (Model.sysOf_delivers_iff run.2 _ _ _).mp hout.net.2⟩
  have hθ12 : 1 / 2 ≤ K.params.θ := hθ.ge
  have hθ1 : K.params.θ ≤ 1 := by rw [hθ]; norm_num
  have hL : 5 * sp.Δ ≤ sys.committeeAheadDur K run := by rw [hcahead]
  have hL' : 5 * sp.Δ ≤ sys.aheadDur K run := by rw [hahead]
  have hahead0 : 0 ≤ sys.aheadDur K run := by rw [hahead]; linarith
  let D := native_outageLockPremises S P run hn hv hcol _ hahead0 hb hT0 hTh hsh hlag hnet
    hθ12 hθ1 hc8 hL hc8 hL' hout.etaSleepy hη hsl hnum hr ha0 haj hzj hz0 hz haη hac hwin hR
  obtain ⟨hDb₁, hDK, hDP⟩ := native_outageLockPremises_spec S P run hn hv hcol _ hahead0 hb hT0
    hTh hsh hlag hnet hθ12 hθ1 hc8 hL hc8 hL' hout.etaSleepy hη hsl hnum hr ha0 haj hzj hz0
    hz haη hac hwin hR
  -- the reader's ready read point
  obtain ⟨hcutt, -, -, -⟩ :=
    native_ready_endCut_read_point S policy run.2 hn hv hcD0 ht0 hth hwt
  have hRw : Generic.ReadyReadPoint tr H run.2.horizon (sys.cDur K run) (run.2.ownKey w)
      (Simulation.nativeCutMap S policy run.2 hn ((chainTrace run.2).endCut t)) t := by
    refine ⟨⟨?_, ⟨hcutt.1, hcutt.2.le⟩, ht0, hth⟩, fun u hu hut => ?_⟩
    · change run.2.key (run.2.key.symm w) ∉ run.2.faultyAt t
      rw [Equiv.apply_symm_apply]
      exact hwt.1
    · apply (projectedTrace_awake S policy run.2 hn _ u).mpr
      apply (Simulation.nativeTrace_awake_iff S policy run.2 hn _ u).mpr
      rw [show run.2.key (run.2.ownKey w) = w from run.2.key.apply_symm_apply w]
      exact ⟨hwt.2 u hu hut, (le_max_left _ _).trans hu, hut.trans hth⟩
  -- post-stop service and the committee counts through the read
  have hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC := by
    rw [hDb₁]
    exact (native_outage_services S policy run.2 hn hv hcol hnet).2
  have hσ : (0 : Time) ≤ sp.ts 0 + sp.Δ := by
    simp only [AC.ACParams.ts, mul_zero]
    linarith
  have hsl0 := outage_committee_lag_zero (p := run.2.point)
    (Sel := fun u => (run.2.sel (S.vote.voteRole (sp.slot u))).map run.2.key.toEmbedding)
    hη.le hsl
  have hBK : ∀ d ≤ t, CommitteeBoundsFrom tr H D.K 0 d := fun d hd => by
    rw [hDK]
    exact native_committee_bounds S policy run.2 hn hv hcol hθ12 hc8 hL (hd.trans hth)
      (fun u hu hud => hsl0 u hu (hud.trans (hd.trans hth))) hσ (le_max_right _ _)
  have hcu : Regimes.catchUp sp ≤ sys.cDur K run := by
    rw [hcD]
    change 18 * run.1.ΔAC ≤ 19 * run.1.ΔAC
    linarith
  have h := outage_lock_protected_from_service_with D hS hDP hcu
    (by rw [hDb₁]; linarith) hRw hcutt.2 hth hBK
  exact h

end Consensus.Goldilocks.Dynasty
end

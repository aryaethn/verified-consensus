module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPostDrain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectionPool
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalUpdateLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeUpdater
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeConfirmationHistory
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native update selection of a post-drain unanimous slot

At an honest update of a drained unanimous slot `u`, the actual proposal `B` of slot `u` is held
in the update's frame once the frame's finality is below `B`: the designated proposer's own
acceptance at `t_u` reaches every honest call from `t_{u+1}` on before the freeze. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
/-- The own proposal is accepted by its proposer at the next cut, at `t_u`, and is held. -/
private theorem own_proposal_accepted (Q : HealthyQueryAt S A V cfg M cap) {u : Nat}
    {B : AsChainShape.Blk Q.params} {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u)) :
    Q.trace.projAC.AcceptAt z (k + 1) B ∧ Q.trace.time (k + 1) = Q.trace.time k ∧
      Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (k + 1)) ∧
      B ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  obtain ⟨-, -, -, -, -, hkc, -⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨hacc, htk1⟩ := projected_accept_ac_next S policy Q.run.2 Q.hn hkc
  have hzk : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (k + 1)) := by
    rw [htk1, hta]; exact hz
  have hk0 := hac.localRun.time_nonneg (k + 1)
  have hrk := (hac.upTo hk0).localRun
  have hacc' := ACTrace.upTo_acceptAt.mpr ⟨le_rfl, hacc⟩
  obtain ⟨ℓa, hca, -⟩ := id hacc'
  exact ⟨hacc, htk1, hzk,
    (AC.frameIn_of_callAt hrk hzk hca).2 ((AC.accept_newU _ hrk.toU hzk hacc').1 ℓa hca)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The own proposal is held at a later honest call.** For the own proposal `B` of slot `u`
after GST by a proposer honest at `t_u`, every honest call from `t_{u+1}` up to the deadline
whose frame's finality is below `B` holds `B` in its frame. -/
theorem final_own_proposal_held_at_call (Q : HealthyQueryAt S A V cfg M cap) {u : Nat}
    (hgu : AC.gbar Q.gst ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hcall : Q.trace.projAC.CallAt y j ell)
    (hti : Q.params.ts (u + 1 : Nat) ≤ Q.trace.time j) (hjd : Q.trace.time j ≤ Q.deadline)
    (hFB : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      ell.frame.F B) :
    B ∈ ell.frame.tree := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨-, hnet, hboot, -, -, -, hnr, -⟩ := final_native_regime Q hjd
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hnext := AC.ts_succ u (sp := Q.params)
  have hhor : Q.params.ts u + 2 * Q.params.Δ ≤ Q.run.2.horizon :=
    le_trans (by linarith) (hjd.trans Q.deadline_bounded)
  have hsn := Simulation.nativeACTrace_syncACAt S policy Q.run.2 Q.hn Q.valid Q.noCollision hnet
  rw [← projectedTrace_projAC] at hsn
  have hsync : SyncACAt (goldilocksNode Q.params)
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})
      (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      Q.gst (Q.params.ts u + 2 * Q.params.Δ) Q.trace.projAC := by
    constructor
    · intro x i m hx hi hgi hit y j lr hy hj ht
      exact hsn.1 x i m hx hi hgi (hit.trans hhor) y j lr hy hj ht
    · intro x i C hx hi hgi hit y j lr hy hj ht hF
      exact hsn.2 x i C hx hi hgi (hit.trans hhor) y j lr hy hj ht hF
  obtain ⟨hacc, htk1, hzk, hBU⟩ := own_proposal_accepted Q ho hta hz
  exact (Healing.Growing.UnanimousStep.relay_before_freeze_atWith hac hsync
    (fun _ _ _ hw hacc ht y i ell hy hc hti hF =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid Q.noCollision
        hnet hboot hw hacc ht hy hc hti hF)
    hgu hy hcall hti
    (fun r hrj hr => (hnr y r (hac.localRun.antitone (hac.localRun.time_mono hrj) hy) hr
      (hac.localRun.time_mono hrj)).trans hgu)
    hBU (Or.inr ⟨z, k + 1, hzk, hacc, by rw [htk1, hta]; linarith⟩) hFB).1

set_option backward.isDefEq.respectTransparency false in
/-- **Post-drain update selection from the update's compatible finality.** For the own
proposal `B` of a drained slot `u` by its designated proposer honest through `t_u + Δ`, after
GST (`gbar + 4Δ ≤ t_u`) with the update tick `t_u + 6Δ` before the deadline, inside the deep
quarantine or under the high-source cover, every honest update of slot `u` whose store's
finality is compatible with `B` holds `B` and selects it: the raw confirmation and the fast
selection return `B`, no live lock conflicts with it, and the update writes its confirmation. -/
theorem final_post_drain_update_selection_of (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell)
    (hFC : Compatible (Q.trace.HonestBlocksAt
      (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t})) (Q.trace.state y j).fg.F B) :
    B ∈ ell.frame.tree ∧
      AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y j).locks ell.frame
        (Q.trace.time j) B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B ∧
      Q.trace.projAC.post j =
        AC.updateConfirmation Q.params (Q.trace.projAC.state y j) ell.frame (Q.trace.time j) u ∧
      (Q.trace.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed Q.params (Q.trace.projAC.state y j) ell.frame
          B).latestConfirmed := by
  let policy := fun n => (cfg.policies M n).toFGPolicy
  have hΔ := Q.params.toParams.hΔ
  obtain ⟨hbh, hnet, hboot, hawake, hf, hcs, hnr, -⟩ := final_native_regime Q le_rfl
  have hgr := Simulation.projectedTrace_goldilocksRun S policy Q.run.2 Q.hn Q.valid Q.noCollision
  have hac := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have ht : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hjd : Q.trace.time j ≤ Q.deadline := ht ▸ hTb
  have hnext := AC.ts_succ u (sp := Q.params)
  have hzu : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u) :=
    fun h => hz (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) h)
  have hun := final_post_drain_unanimous Q hreset hcover le_rfl hR (by linarith) hBs ho hta
    hdes hz
  -- every honest slot-`u` vote is cast by `t_u + Δ`, so the deadline scope is no restriction
  have hunAll : ∀ x i e, Q.run.2.key x ∉ Q.run.2.faultyAt (Q.trace.time i) →
      AC.VoteAt Q.trace.projAC x i e → e.msg.slot = u → e.msg.head = B.root := by
    intro x i e hx hvote hes
    have hrj := (hac.upTo (hac.localRun.time_nonneg i)).localRun
    obtain ⟨ellx, hcx, hex⟩ := hvote
    have hcx' : AC.CastAt (Q.trace.projAC.upTo (Q.trace.time i)) x i ellx e :=
      ⟨(Trace.upTo_callAt _).mpr ⟨le_rfl, hcx⟩, hex⟩
    have hvt := AC.vote_time_leU hrj.toU hx ⟨ellx, hcx'⟩
    have hsl := (AC.castAt_specU hrj.toU hx hcx').2.1
    change Q.trace.time i ≤ Q.params.ts (Q.params.slot (Q.trace.time i)) + Q.params.Δ at hvt
    change e.msg.slot = Q.params.slot (Q.trace.time i) at hsl
    rw [← hsl, hes] at hvt
    exact hun x i e hx ⟨ellx, hcx, hex⟩ hes (by linarith)
  have hFB : Anc (Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}))
      ell.frame.F B := by
    rw [Compose.Growing.SleepyKernel.frame_of_projAC_at hgr hy hup.1]
    exact native_updater_F_anc_of_compatible S policy Q.run Q.hn Q.valid Q.noCollision hBs hy hup
      hFC
  have hPt := final_own_proposal_held_at_call Q (by linarith) ho hta hzu hy hup.1
    (by rw [ht, hnext]; linarith) hjd hFB
  have hj0 := hac.localRun.time_nonneg j
  have hrj := hac.upTo hj0
  have hBU : B ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    (AC.frameIn_of_callAt hrj.localRun hy ((Trace.upTo_callAt _).mpr ⟨le_rfl, hup.1⟩)).2 hPt
  have hza : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time k) := hta ▸ hzu
  have hslot : Q.params.slot (Q.params.ts u + Q.params.Δ) = u :=
    AC.slot_of_mem Q.params u (by linarith) (by rw [hnext]; linarith)
  obtain ⟨hconf, hfast⟩ := Simulation.projectedTrace_update_selection_of_unanimous_votes S policy
    Q.run.2 Q.hn Q.valid Q.noCollision hnet hbh hboot hawake hf hcs (u := u) (by linarith) hnr
    (fun x hx i hi hit => by
      have h := hnr x i (hac.localRun.antitone hit hx) hi (hit.trans (by linarith))
      change Q.trace.time i ≤
        Q.params.ts ((Q.params.slot (Q.params.ts u + Q.params.Δ) : Int) - 1)
      rw [hslot]
      have hprev : Q.params.ts ((u : Int) - 1) + 4 * Q.params.Δ = Q.params.ts u := by
        simp only [AC.ACParams.ts]; ring
      linarith)
    hBs ho hza hta hunAll hy hup hjd hPt
  have hlocks := final_update_live_locks_compatible Q hreset hcover hR hBU hBs
    (fun x i e hx hv _ hs => hunAll x i e hx hv hs) hgu hTb hy hup
  have hnv := Healing.Growing.not_conflictsWithLock_of_compatible_core_at hrj subset_rfl
    hac.localRun.coherent hy hup.1 hPt hlocks
  exact ⟨hPt, hconf, hnv, hfast, Healing.Growing.update_selection_of_confirmation_core_at hrj
    (fun _ hk => hac.localRun.time_mono hk.le) hy hup hconf hnv⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Post-drain update selection.** For the own proposal `B` of a drained slot `u` by its
designated proposer honest through `t_u + Δ`, after GST (`gbar + 4Δ ≤ t_u`) with the update tick
`t_u + 6Δ` before the deadline, inside the deep quarantine or under the high-source cover,
every honest update of slot `u` holds `B` and selects it: the raw confirmation and the fast
selection return `B`, no live lock conflicts with it, and the update writes its confirmation.
The update's finality compares with `B` by `final_finalized_compatible_before_update`. -/
theorem final_post_drain_update_selection (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (hreset : Healing.Growing.IsReset Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst a)
    (hcover : Healing.Growing.ResetPremisesUpTo.InQuarantine Q.params Q.gst Q.deadline ∨
      Healing.Growing.HighSourceCover Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
        Q.gst a Q.deadline)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    (hTb : Q.params.ts u + 6 * Q.params.Δ ≤ Q.deadline)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {y : Fin (Fintype.card V)} {j : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time j))
    {ell : ACLabel (goldilocksNode Q.params)} (hup : AC.UpdateAt Q.trace.projAC y j u ell) :
    B ∈ ell.frame.tree ∧
      AC.getConfirmation Q.params (Q.trace.projAC.state y j) ell.frame u = some B ∧
      ¬ AC.conflictsWithLock Q.params (Q.trace.projAC.state y j).locks ell.frame
        (Q.trace.time j) B ∧
      AC.fastSelect Q.params (Q.trace.projAC.state y j) ell.frame u B = some B ∧
      Q.trace.projAC.post j =
        AC.updateConfirmation Q.params (Q.trace.projAC.state y j) ell.frame (Q.trace.time j) u ∧
      (Q.trace.projAC.post j).latestConfirmed =
        (AC.updateLatestConfirmed Q.params (Q.trace.projAC.state y j) ell.frame
          B).latestConfirmed := by
  have hΔ := Q.params.toParams.hΔ
  have ht : Q.trace.time j = Q.params.ts u + 6 * Q.params.Δ := hup.2.2.1
  have hzu : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u) :=
    fun h => hz (Q.run.2.faultyAt_mono (le_add_of_nonneg_right hΔ.le) h)
  obtain ⟨-, -, -, hBU⟩ := own_proposal_accepted Q ho hta hzu
  have hun := final_post_drain_unanimous Q hreset hcover le_rfl hR (by linarith) hBs ho hta
    hdes hz
  have hu1 : Q.params.ts u ≤ Q.params.ts (u + 1 : Nat) := by
    rw [AC.ts_succ]; linarith
  have hu0 : 0 < u := by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff Q.params).1 hR
    push_cast at this
    omega
  have hai : a < Q.params.ts u := by
    by_cases ha0 : 0 ≤ a
    · exact (Healing.lt_drainTime (sp := Q.params) ha0).trans_le hR
    · have : (0 : Time) ≤ Q.params.ts u := by
        simp only [AC.ACParams.ts]; positivity
      linarith
  exact final_post_drain_update_selection_of Q hreset hcover hR hgu hTb hBs ho hta hdes hz hy
    hup (final_finalized_compatible_before_update Q hreset hcover hBU hBs hu0
      (fun x i e hx hv hib hs => hun x i e hx hv hs hib) hgu (hR.trans hu1) hTb hy
      (by linarith) ht.le)

end Consensus.Goldilocks.Dynasty.FinalProgress

end

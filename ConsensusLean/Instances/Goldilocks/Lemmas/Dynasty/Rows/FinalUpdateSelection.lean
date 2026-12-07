module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalPostDrain
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.DrivenProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalRegime
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACSync
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeProposalService
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Native update selection of a post-drain unanimous slot

At an honest update of a drained unanimous slot `u`, the actual proposal `B` of slot `u` is held
in the update's frame once the frame's finality is below `B`: the designated proposer's own
acceptance at `t_u` reaches every honest call from `t_{u+1}` on before the freeze. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- **The own proposal is held at a later honest call.** For the own proposal `B` of slot `u`
after GST by a proposer honest at `t_u`, every honest call from `t_{u+1}` up to the deadline
whose frame's finality is below `B` holds `B` in its frame. -/
theorem final_own_proposal_held_at_call (Q : FinalQueryAt S A V cfg M) {u : Nat}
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
  obtain ⟨-, -, -, -, -, hkc, htqk, -⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  obtain ⟨hacc, htk1⟩ := projected_accept_ac_next S policy Q.run.2 Q.hn hkc
  have hzk : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.trace.time (k + 1)) := by
    rw [htk1, hta]; exact hz
  have hk0 := hac.localRun.time_nonneg (k + 1)
  have hrk := (hac.upTo hk0).localRun
  have hacc' := ACTrace.upTo_acceptAt.mpr ⟨le_rfl, hacc⟩
  obtain ⟨ℓa, hca, -⟩ := id hacc'
  have hBU : B ∈ Q.trace.HonestBlocksAt (fun t => {x | Q.run.2.key x ∉ Q.run.2.faultyAt t}) :=
    (AC.frameIn_of_callAt hrk hzk hca).2 ((AC.accept_newU _ hrk.toU hzk hacc').1 ℓa hca)
  exact (Healing.Growing.UnanimousStep.relay_before_freeze_atWith hac hsync
    (fun _ _ _ hw hacc ht y i ell hy hc hti hF =>
      Simulation.projectedTrace_historical_ac_catch S policy Q.run.2 Q.hn Q.valid Q.noCollision
        hnet hboot hw hacc ht hy hc hti hF)
    hgu hy hcall hti
    (fun r hrj hr => (hnr y r (hac.localRun.antitone (hac.localRun.time_mono hrj) hy) hr
      (hac.localRun.time_mono hrj)).trans hgu)
    hBU (Or.inr ⟨z, k + 1, hzk, hacc, by rw [htk1, hta]; linarith⟩) hFB).1

end Consensus.Goldilocks.Dynasty.FinalProgress

end

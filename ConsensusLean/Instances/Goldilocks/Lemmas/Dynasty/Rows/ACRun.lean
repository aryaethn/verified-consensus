module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Results.Spec.NodeCanonicalTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Assemble the projected AC run from its independent native suppliers.
Pool provenance is derived, not a second honest-object assumption. -/
theorem projectedTrace_acRun (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))}
    (hH : H = fun t => {y | rho.key y ∉ rho.faultyAt t})
    (hcol : ¬ rho.HashCollision) :
    AC.Growing.ACRun (NodeAsChainShape.CanonicalTrace.runProposer rho hn)
      (projectedTrace S epochOf rho hn).projAC H
      (RunTrace.HonestBlocksAt (projectedTrace S epochOf rho hn) H)
      (Simulation.nativeACTrace S epochOf rho hn).init := by
  rw [projectedTrace_projAC]
  have ha : Antitone H := by
    rw [hH]
    intro t u htu y hy hf
    exact hy (rho.faultyAt_mono htu hf)
  have hhon : ∀ t y, y ∈ H t → rho.key y ∉ rho.faultyAt t := by
    intro t y hy
    rw [hH] at hy
    exact hy
  have hco : Coherent (RunTrace.HonestBlocksAt (projectedTrace S epochOf rho hn) H) := by
    rw [hH]
    exact Simulation.projectedTrace_honest_blocks_coherent S epochOf rho hn hv hcol
  have hr := Simulation.nativeACTrace_localRun_honestBlocksAt S epochOf rho hn hv
    (projectedTrace S epochOf rho hn) (funext (projectedTrace_time S epochOf rho hn))
    (fun y k => by rw [projectedTrace_state, Simulation.project_eq])
    H ha hco (fun y t hy => hhon t y hy)
    (fun _ _ _ _ hc b hb =>
      Simulation.nativeACTrace_block_payload_valid S epochOf rho hn hv hc b hb)
  have hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i) →
      (Simulation.nativeACTrace S epochOf rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S epochOf rho hn).time i) →
      ∃ j < i, ∃ e,
        AC.VoteAt (Simulation.nativeACTrace S epochOf rho hn) v.val j e ∧ e.msg = v := by
    intro y i l v _ hc hm hh
    exact nativeACTrace_message_vote S epochOf rho hn hv y i l v hc hm (hhon _ _ hh)
  have hprop : ∀ B, AC.HonestFrameBlockAt (Simulation.nativeACTrace S epochOf rho hn) H B →
      B.root ≠ (S.params (Model.pubOf E) hn).genesisRoot →
      B.proposer = NodeAsChainShape.CanonicalTrace.runProposer rho hn B.slot := by
    intro B hb hg
    rw [hH] at hb
    have hm := Simulation.nativeACTrace_frame_proposer_credential S epochOf rho hn hv hb hg
    have hcard := hv.selValid (.proposer B.slot)
    change (rho.sel (.proposer B.slot)).card = min 1 (Fintype.card V) at hcard
    rw [min_eq_left hn] at hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    rw [hp, Finset.mem_singleton] at hm
    rw [NodeAsChainShape.CanonicalTrace.runProposer_eq, hp]
    simpa using hm
  refine ⟨hr, ⟨nativeACTrace_pool_vote S epochOf rho hn hv hr.antitone hr.time_mono hmsg,
    hmsg, hprop, ?_⟩, nativeACTrace_voteStart S epochOf rho hn⟩
  intro y i l B y' i' l' B' hy hc hb hy' hc' hb' hh hp hs
  exact Simulation.nativeACTrace_frame_one_block S epochOf rho hn hv hcol
    (hhon _ _ hy) hc hb (hhon _ _ hy') hc' hb' (hhon _ _ hh) hp hs

end Consensus.Goldilocks.Dynasty
end

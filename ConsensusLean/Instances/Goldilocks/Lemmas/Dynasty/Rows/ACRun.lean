module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Assemble the projected AC run from its independent native suppliers.
Pool provenance is derived, not a second honest-object assumption. -/
theorem projectedTrace_acRun (hv : rho.ExecutionValid)
    {H : Time → Set (Fin (Fintype.card V))}
    {proposer : Nat → Fin (Fintype.card V)}
    (hH : H = fun t => {y | rho.key y ∉ rho.faultyAt t})
    (hcol : ¬ rho.HashCollision)
    (hvalid : ∀ y k l, y ∈ H ((Simulation.nativeACTrace S P rho hn).time k) →
      (Simulation.nativeACTrace S P rho hn).CallAt y k l →
      ∀ b, l.call = .block b → (goldilocksNode (S.params (Model.pubOf E) hn)).validPayload b)
    (hprop : ∀ B, AC.HonestFrameBlockAt (Simulation.nativeACTrace S P rho hn) H B →
      B.root ≠ (S.params (Model.pubOf E) hn).genesisRoot → B.proposer = proposer B.slot)
    (hone : ∀ y i l B y' i' l' B',
      y ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      (Simulation.nativeACTrace S P rho hn).CallAt y i l → B ∈ l.frame.tree →
      y' ∈ H ((Simulation.nativeACTrace S P rho hn).time i') →
      (Simulation.nativeACTrace S P rho hn).CallAt y' i' l' → B' ∈ l'.frame.tree →
      B.proposer ∈ H (max ((Simulation.nativeACTrace S P rho hn).time i)
        ((Simulation.nativeACTrace S P rho hn).time i')) →
      B.proposer = B'.proposer → B.slot = B'.slot → B = B') :
    AC.Growing.ACRun proposer (projectedTrace S P rho hn).projAC H
      (RunTrace.HonestBlocksAt (projectedTrace S P rho hn) H)
      (Simulation.nativeACTrace S P rho hn).init := by
  rw [projectedTrace_projAC]
  have ha : Antitone H := by
    rw [hH]
    intro t u htu y hy hf
    exact hy (rho.faultyAt_mono htu hf)
  have hhon : ∀ t y, y ∈ H t → rho.key y ∉ rho.faultyAt t := by
    intro t y hy
    rw [hH] at hy
    exact hy
  have hco : Coherent (RunTrace.HonestBlocksAt (projectedTrace S P rho hn) H) := by
    rw [hH]
    exact Simulation.projectedTrace_honest_blocks_coherent S P rho hn hv hcol
  have hr := Simulation.nativeACTrace_localRun_honestBlocksAt S P rho hn hv
    (projectedTrace S P rho hn) (funext (projectedTrace_time S P rho hn))
    (fun y k => by rw [projectedTrace_state, Simulation.project_eq])
    H ha hco (fun y t hy => hhon t y hy) hvalid
  have hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      (Simulation.nativeACTrace S P rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v := by
    intro y i l v _ hc hm hh
    exact nativeACTrace_message_vote S P rho hn hv y i l v hc hm (hhon _ _ hh)
  exact ⟨hr, ⟨nativeACTrace_pool_vote S P rho hn hv hr.antitone hr.time_mono hmsg,
    hmsg, hprop, hone⟩, nativeACTrace_voteStart S P rho hn⟩

end Consensus.Goldilocks.Dynasty
end

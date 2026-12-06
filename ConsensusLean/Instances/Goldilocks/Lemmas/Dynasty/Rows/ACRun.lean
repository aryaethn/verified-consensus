module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.VoteProvenance
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises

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
    {H : Time → Set (Fin (Fintype.card V))} {U}
    {proposer : Nat → Fin (Fintype.card V)}
    (hr : Growing.ACLocalRun (goldilocksNode (S.params (Model.pubOf E) hn)) H U
      (Simulation.nativeACTrace S P rho hn) (Simulation.nativeACTrace S P rho hn).init)
    (hmsg : ∀ y i l v, y ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      (Simulation.nativeACTrace S P rho hn).CallAt y i l → l.call = .message v →
      v.val ∈ H ((Simulation.nativeACTrace S P rho hn).time i) →
      ∃ j < i, ∃ e, AC.VoteAt (Simulation.nativeACTrace S P rho hn) v.val j e ∧ e.msg = v)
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
    AC.Growing.ACRun proposer (projectedTrace S P rho hn).projAC H U
      (Simulation.nativeACTrace S P rho hn).init := by
  rw [projectedTrace_projAC]
  exact ⟨hr, ⟨nativeACTrace_pool_vote S P rho hn hv hr.antitone hr.time_mono hmsg,
    hmsg, hprop, hone⟩, nativeACTrace_voteStart S P rho hn⟩

end Consensus.Goldilocks.Dynasty
end

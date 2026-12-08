module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ChainAuth
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Caches

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Both engine outputs are parent walks of actual held tips. -/
theorem read_held_tip (v : V) (i : Nat)
    (g : Out) :
    ∃ B ∈ (stateAt S epochOf rho hn v i).fg.tree,
      (chainTrace rho).read g v i =
        chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B := by
  have hr := engine_reachable S epochOf rho hn v i
  have hF := (Store.cache_invariants hr).1
  have hframe := Store.frame_ok hr
  rw [read_eq_out S epochOf rho hn]
  cases g with
  | finalized => exact ⟨_, hF, rfl⟩
  | confirmed =>
    exact ⟨_, (AC.acConfirmed_lower hframe (stateAt S epochOf rho hn v i).envelope.node.ac
      (stateAt S epochOf rho hn v i).envelope.now).1.1, rfl⟩

include hn in
/-- Engine reads inherit the authentication of their held parent walk. -/
theorem read_chain_auth (v : V) (i : Nat)
    (g : Out) :
    Chain.Linked rho.hash ((chainTrace rho).read g v i) ∧
      Chain.PosIncreasing ((chainTrace rho).read g v i) ∧
      Chain.Provenant (rho.ViewIdx v i) ProposalRole ((chainTrace rho).read g v i) := by
  obtain ⟨B, hB, he⟩ := read_held_tip S epochOf rho hn v i g
  rw [he]
  exact held_chain_auth S epochOf rho hn v i hB

end Consensus.Goldilocks.Dynasty.Simulation

end

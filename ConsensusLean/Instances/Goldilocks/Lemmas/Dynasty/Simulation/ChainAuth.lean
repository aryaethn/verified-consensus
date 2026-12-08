module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Outputs

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Native admission authenticates every held non-genesis parent reference. -/
theorem held_parentRef_auth (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot) :
    parentRef (S.params (pubOf E) hn).genesisRoot (some B.root) =
      .digest (rho.hash (headerOf (S.params (pubOf E) hn) B)) := by
  have hr := (held_root_auth S epochOf rho hn v i hB hg).1
  simp only [parentRef_eq, hr, Goldilocks.Simulation.rawRoot_taggedRoot,
    Goldilocks.Simulation.taggedRoot_ne, ite_false]

/-- Every held tip's parent walk is authenticated and published in the actual reader view. -/
theorem held_chain_auth (v : V) (i : Nat)
    {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree) :
    Chain.Linked rho.hash
        (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) ∧
      Chain.PosIncreasing
        (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) ∧
      Chain.Provenant (rho.ViewIdx v i) ProposalRole
        (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) := by
  have hg := genesis_held (engine_reachable S epochOf rho hn v i)
  have hr := engine_reachable S epochOf rho hn v i
  have hc := (Store.tree_coherent hr).2.1
  have ha := fun B (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree) => Store.genesis_anc hr hB
  have hs := chainTo_append_valid hc hg ha rho.hash
    (fun X hX hnX => held_parentRef_auth S epochOf rho hn v i hX hnX)
    hB (Nat.lt_succ_self _) [] trivial trivial
  simp only [List.append_nil] at hs
  refine ⟨hs.1, hs.2, ?_⟩
  intro h hh
  obtain ⟨X, hX, hnX, rfl⟩ := mem_chainTo ha hB hh
  exact ⟨X.proposer, .proposer X.slot, _, rfl, held_in_view_at S epochOf rho hn v i hX hnX⟩

end Consensus.Goldilocks.Dynasty.Simulation

end

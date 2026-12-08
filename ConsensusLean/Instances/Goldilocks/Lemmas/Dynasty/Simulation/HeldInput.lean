module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Lemmas.Shape.Payload

public section

/-! # Held block inputs are their proposer's mempool

A non-genesis block held in an honest node's native FG store, whose proposer is honest at the
read, carries in its input exactly the encoded mempool of that proposer at its release: the held
block's object was released by its signer (`nativeTrace_held_proposer_released`), and a released
signed item carries its releaser's mempool (`Shape.released_item_payload`). -/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)
  (hn : 1 ≤ Fintype.card V)

/-- **A held block's input is its honest proposer's mempool at a release.** -/
theorem nativeTrace_held_input (hv : rho.ExecutionValid)
    (y : Fin (Fintype.card V)) (k : Nat) (t : Time)
    (ht : ∀ j < k, (nativeTrace S P rho hn).time j ≤ t)
    {B : Blk (S.params (pubOf E) hn)}
    (hb : B ∈ ((nativeTrace S P rho hn).state y k).fg.tree)
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hh : rho.key B.proposer ∉ rho.faultyAt t) :
    ∃ τ, B.input = Blocks.encodeTxs (Model.mempool rho.inbox (rho.key B.proposer) τ) := by
  obtain ⟨i, u, hs, ho⟩ := nativeTrace_held_proposer_released S P rho hn hv y k t ht hb hg hh
  rw [blockObj_eq] at ho
  exact ⟨u, released_item_payload hv ⟨i, hs, ho⟩⟩

end Consensus.Goldilocks.Dynasty.Simulation

end

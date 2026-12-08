module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
import ConsensusLean.Lemmas.Model.Protection

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Acceptance from a still-honest proposer identifies an actual publication
at the block's slot time, not merely an object held at the accepting cut. -/
theorem accepted_proposal_released (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat} {B : Blk (S.params (pubOf E) hn)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.block B true)))
    (hh : rho.key B.proposer ∉ rho.faultyAt ((nativeTrace S epochOf rho hn).time k)) :
    rho.releases (rho.key B.proposer) (blockObj (S.params (pubOf E) hn) B)
      ((S.params (pubOf E) hn).ts B.slot) := by
  obtain ⟨v, i, hi, ht, ho⟩ := nativeTrace_block_in_view S epochOf rho hn hv hc
  have hs : rho.signerOf (blockObj (S.params (pubOf E) hn) B) =
      some (rho.key B.proposer) := by
    simp only [Model.Run.signerOf, blockObj_eq, Model.Obj.signer?, Model.Obj.auth,
      Option.map_some]
  obtain ⟨j, _, t, hj, hpub⟩ := rho.signed_seen_released hv hi (rho.viewIdx_closure ho)
    (ht.symm ▸ hh) hs
  obtain ⟨_, _, htime, _⟩ := released_proposal_tick S epochOf rho hn hv hj hpub
    (by rw [blockObj_eq]; rfl) (by rw [blockObj_eq]; rfl)
  exact ⟨j, htime ▸ hj, hpub⟩

end Consensus.Goldilocks.Dynasty.Simulation

end

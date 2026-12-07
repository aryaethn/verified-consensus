module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/WeakBase.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

theorem updateFinality_hj_le {P : Goldilocks.Params} {ACP : Type}
    (st : Store P ACP) (σ : FG.ChainState P.n) : st.hj ≤ (st.updateFinality σ).hj := by
  rcases (Store.updateFinality_spec st σ).2.2.2.2.1 with h | ⟨_, he, _, hlex⟩
  · exact le_of_eq h.2.symm
  · rw [he]
    rcases hlex with h | h
    · exact h.le
    · exact le_of_eq h.1

end Consensus.ProtocolBlocks

end

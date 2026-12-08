module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.StoreCache
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Store
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.FrameLag

public section

/-! # The key lag between two reachable stores

The maximum-height carrier forces a tie unless the receiver is already ahead. On a tie,
the source's top-frame carrier relays along with its justification, so `JMax` rules out a lower
receiver justification height. -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {A : NodeAC P}

open Classical in
/-- **The key lag of a relay**, for the milestone key `2·h_max + [h_max = h_j + 1]`
(`Generic.frameKey`): only the maximum-height and `J` carriers are needed. -/
theorem key_le_of_relay {acp₀ : A.Payload} {stx stz : Store P A.Payload}
    (hRx : stx.Reachable acp₀) (hRz : stz.Reachable acp₀)
    {U : Set (NodeBlock P A.Payload)} (hU : Coherent U)
    (hsubx : stx.tree ⊆ U) (hsubz : stz.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    (hsafe : ∀ a b, (∃ Y ∈ stz.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ stx.tree, b ∈ Y.fgPayload) → a.val ∈ V → ¬ FG.slashable a b)
    (hancz : ∀ A C, Anc U A C → C ∈ stz.tree → stz.Anc A C)
    (hheld : ∀ B ∈ stx.tree, stz.hmax ≤ (stx.σ B.root).h → B ∈ stz.tree) :
    2 * stx.hmax + (if stx.hmax = stx.hj + 1 then 1 else 0) ≤
      2 * stz.hmax + (if stz.hmax = stz.hj + 1 then 1 else 0) := by
  exact Consensus.ProtocolBlocks.key_le_of_relay hRx hRz hU hsubx hsubz hV hsafe hancz hheld

end Consensus.Goldilocks.Healing

end

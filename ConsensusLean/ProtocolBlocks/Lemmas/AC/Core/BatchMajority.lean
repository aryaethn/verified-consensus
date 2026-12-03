module
public import Mathlib.Data.Finset.Card
public import ConsensusLean.Init

/-! # Batch majority from the committee fault bounds -/

public section

namespace Consensus.ProtocolBlocks.AC

/-- Every nonfaulty seat may be counted towards a strict majority of participants and
towards stock optimism. The two thresholds can use different positive signer sets. -/
theorem batch_majority {Key : Type*} [DecidableEq Key]
    {seats faults participants support actual : Finset Key}
    (hParticipants : participants ⊆ seats)
    (hSupport : seats \ faults ⊆ support) (hActual : seats \ faults ⊆ actual) :
    (3 * (seats ∩ faults).card < seats.card → participants.card < 2 * support.card) ∧
    (4 * (seats ∩ faults).card < seats.card → 3 * seats.card ≤ 4 * actual.card) := by
  have h := Finset.card_sdiff_add_card_inter seats faults
  have hp := Finset.card_le_card hParticipants
  have hs := Finset.card_le_card hSupport
  have ha := Finset.card_le_card hActual
  exact ⟨by omega, by omega⟩

end Consensus.ProtocolBlocks.AC

end

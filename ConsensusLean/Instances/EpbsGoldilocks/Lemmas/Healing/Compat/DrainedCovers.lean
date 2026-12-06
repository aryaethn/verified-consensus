module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.FirstTransfer
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # The voter covers in a drained run, with the committee bound discharged

`laterSlot_voterCover`, `statusFirstCountFast_of_writers` and `firstTransferLocks_of_writers`
take `CommitteeHonestHalf r σ` with `g ≤ ts σ`; in a drained run Healthy gives it
(`committeeHonestHalf_of_healthy_gst`), so these forms drop it. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`StatusFirstCountFast` from the writers in a drained run** (`statusFirstCountFast_of_writers`
with the committee bound from Healthy). -/
theorem statusFirstCountFast_of_writers_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {σ : Nat} (hgσ : g ≤ 4 * r.1.ΔAC * σ)
    {Q : Lock → Nat → Prop} (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q) :
    StatusFirstCountFast r Q z := by
  refine statusFirstCountFast_iff.mpr (statusFirstCount_iff.mpr ?_)
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  have : Nonempty V := ⟨r.2.key c.signer⟩
  exact statusFirstCount_iff.mp (statusFirstCountFast_iff.mp
    (statusFirstCountFast_of_writers hv hnc hD (committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ)
      hgσ hσ hQn hW)) L n hL hst c j hc hjz h1 hab q hq hqe hBf

end Consensus.EpbsGoldilocks

end

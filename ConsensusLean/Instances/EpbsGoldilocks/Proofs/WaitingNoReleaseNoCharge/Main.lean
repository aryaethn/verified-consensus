module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ReleaseCounts

public section

/-! # Waiting builder: eventual signatures below payment -/

namespace Consensus.EpbsGoldilocks

open Classical in
/-- Key erasure and timely ingress put the honest part of every eventual certificate in
the builder's cutoff view. Once that view is below release, even all cutoff faults cannot
take the eventual certificate to payment. -/
theorem eventual_keys_below_payment {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {B : Beacon (Fintype.card V)}
    {v : V} {deadline cutoff : Time}
    (herase : HeadKeysErased ep r B.slot deadline)
    (hingress : TimelyIngress ep r B v deadline cutoff) :
    let seats := r.2.sel (.c1 B.slot)
    let f := (seats.map r.2.key.toEmbedding ∩ r.2.faultyAt deadline).card
    5 * f < seats.card → (heldHeads ep r v cutoff B).card < releaseCount seats.card →
    (eventualKeys ep r B).card ≤ releaseCount seats.card - 1 + f ∧
      releaseCount seats.card - 1 + f < paymentCount seats.card := by
  intro seats f hf hbelow
  let keys := eventualKeys ep r B
  let honest := fun k => r.2.point.HonestAt (r.2.key k) deadline
  have hhonest : (keys.filter honest).card ≤ (heldHeads ep r v cutoff B).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hhon⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, a, hslot, hroot, rfl, hdisclosed⟩ := Finset.mem_filter.mp hk
    obtain ⟨o, τ, htime, hrelease, hbacked⟩ := herase a hslot hhon hdisclosed
    exact hingress a hslot hroot hhon o τ htime hrelease hbacked
  have hfaulty : (keys.filter fun k => ¬ honest k).card ≤ f := by
    rw [← Finset.card_map r.2.key.toEmbedding]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hk, hbad⟩ := Finset.mem_filter.mp hk
    have hseat : k ∈ seats := (Finset.mem_filter.mp hk).1
    have hbad' : r.2.key k ∈ r.2.faultyAt deadline := by
      simpa only [honest, EnvPoint.HonestAt, Model.Run.point, not_not] using hbad
    exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hseat, hbad'⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := keys) honest
  change keys.card ≤ releaseCount seats.card - 1 + f ∧ _
  exact ⟨by omega, (release_payment_margins hf).2.2.2⟩

end Consensus.EpbsGoldilocks

end

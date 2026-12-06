module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex

/-! # The emitting entry of an honest HEAD cast

The logged AC entry whose tally delta holds an honest HEAD's tally starts joined
(`cast_entry_joined`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The emitting entry starts joined.** A voter tally of the entry is read on a state with the
entry's restart time, and a voter tally is only written when joined. -/
theorem cast_entry_joined (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))}
    (he : (eventLog r y i)[p]? = some e) (hc : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y i) (hδ : q ∈ tallyDelta e)
    {v : HeadVote (Fintype.card V)} (hqv : q.emittedHead = some v) :
    AC.joined (Family.params (Reads.atCut r y i)) e.acPre (evtTime r i) := by
  have hem := List.mem_of_getElem? he
  obtain ⟨self, hr⟩ := eventLog_ac_step r hv hem hc
  have hnr : ℓ.call ≠ .restart := by
    intro h
    rw [h] at hr
    have ht : e.acPost.tallies = e.acPre.tallies := (congrArg (fun z => z.1.tallies) hr).symm
    rw [tallyDelta_eq, ht, Nat.sub_self, List.take_zero] at hδ
    cases hδ
  obtain ⟨_, hk, _, _, _⟩ := walkInput_of_head_cast r hv hq hqv
  obtain ⟨qs, hqs, hV⟩ := AC.voter_step e.acPre ℓ.frame (evtTime r i) self ℓ.call hnr
  rw [congrArg Prod.fst hr] at hqs hV
  have hq' := hδ
  rw [tallyDelta_eq, hqs, List.length_append, Nat.add_sub_cancel, List.take_left] at hq'
  obtain ⟨_, ht, W, hW, hrestart, -⟩ := hV q hq' hk
  have hj := (AC.voterTally_iff.mp hW).2.2
  unfold AC.joined at hj ⊢
  rwa [hrestart, ht] at hj

end Consensus.EpbsGoldilocks.Correct

end

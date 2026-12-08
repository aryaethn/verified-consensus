module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.ProposerHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress

/-! # The admission service field

On a Healthy run, the HEAD row of the network service (`netService_message_of_valid`) relays
every HEAD admitted by a then-honest node before the freeze to the next proposer's call, so
its proposer tally satisfies admission synchrony (`admissionSync_of_headRelayAt`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The admission field of `RegimeService`** holds of every Healthy run: the ready next
proposer's call is served by the HEAD row from GST, and it did not restart after GST. -/
theorem admissionService : AdmissionService (V := V) ep := by
  intro r g s _ _ hv _ hh hg i B hB hs _ hready q hq hqk _
  have hit : evtTime r i = 4 * r.1.ΔAC * ((s + 1 : Nat) : Time) := by
    have he := hB.1
    rw [hs] at he
    exact Family.evtTime_of he
  have hy : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := hit ▸ hready.2.2.1
  have hc := proposal_isCall hB (by omega)
  have hz : evtTime r i ≤ r.2.horizon := hit ▸ hready.2.1
  have hrelay : HeadRelayAt r g (r.2.key B.proposer) i := by
    refine headRelayAt_iff.mpr fun x k a hx ha _ hd => headRelayed_iff.mpr ?_
    obtain ⟨k', hk', hcall | hheld, ht⟩ :=
      netService_message_of_valid hv hh le_rfl x k (.head a) hx ha _ i hy hc hz hd
    · exact ⟨k', hk', Or.inl hcall, ht⟩
    · obtain ⟨u, hu⟩ : ∃ u, (a, u) ∈ (Reads.atCut r (r.2.key B.proposer) k').node.ac.heads :=
        hheld
      exact ⟨k', hk', Or.inr ⟨k', Nat.le_succ _, u, hu⟩, ht⟩
  refine admissionSync_of_headRelayAt hv hB hs hrelay hg (fun k _ hR => ?_) hq hqk
  obtain ⟨w, hw⟩ := restart_event hv hR
  rw [Family.evtTime_of hw]
  have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * s := by have := r.1.ΔAC_pos; positivity
  exact (restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? hw)).trans (max_le hg h0)

end Consensus.EpbsGoldilocks

end

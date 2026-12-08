module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Valset
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Stamps
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Valset.HandoffLive
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.OnChainFresh
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.HealthySeed
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeJustifiedWindow
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.NativeReportAcquisition

public section
namespace Consensus.Goldilocks.Dynasty

theorem handoff_live : HandoffLiveAt := by
  intro S A V _ _ cfg C K H M hM
  refine handoff_live_of_fresh_final _ _ (FinalProgress.on_chain_fresh_final_of_windows C K
    fun _ _ _ Q => FinalProgress.final_window_facts Q
      (fun Q => FinalProgress.final_report_cover_post_drain_native Q)
      (fun Q => FinalProgress.final_seeded_of_start Q)) ?_ H M hM
  intro idx
  have hL : contract_latency S A .final idx.1 = 4 * ((idx.1 : Nat) + 3 * A.finalSlots) + 1 := rfl
  change 4 * ((idx.1 : Nat) + 3 * A.finalSlots) + (2 * contract_latency S A .final idx.1 + 8) ≤
    4 * (contract_latency S A .final idx.1 + 1)
  rw [hL]
  have := idx.1.pos
  omega

theorem adoption : AdoptionAt := by
  sorry

theorem stamps : Stamps := by
  intro S A V _ _ cfg C K H M hM gst
  dsimp only
  intro r hv _
  by_cases hc : (Shape.WSys (AsChainShape.goldilocks S
      (fun n => (cfg.policies M n).toFGPolicy)) V).Excuse r
  · exact Or.inr hc
  · exact Or.inl (Binding.faithful_stamps S A cfg C K H M hM r hv hc)

end Consensus.Goldilocks.Dynasty
end

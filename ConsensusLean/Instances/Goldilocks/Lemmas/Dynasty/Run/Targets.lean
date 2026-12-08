module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Run.Coverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind

public section
namespace Consensus.Goldilocks.Dynasty

theorem run_coverage : RunCoverage := by
  intro S V _ _ cfg
  dsimp only
  intro r hv hcol v i hi hh
  have bind := Binding.bind_clean S cfg r hv hcol v i hi hh
  exact ⟨fun s hs => (bind.2.1 s hs).1,
    fun a b hab => ⟨(bind.2.2.1 a b hab).1, (bind.2.2.1 a b hab).2.1⟩,
    fun g s hs => read_bounds_clean S V cfg r hv hcol v i hi hh g s hs,
    Binding.pair_schedule_clean S cfg r hv hcol⟩

end Consensus.Goldilocks.Dynasty
end

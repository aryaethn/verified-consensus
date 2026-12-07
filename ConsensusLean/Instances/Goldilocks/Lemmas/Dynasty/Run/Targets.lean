module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Run.Coverage
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Metadata

public section
namespace Consensus.Goldilocks.Dynasty

theorem run_coverage : RunCoverage := by
  intro S A V _ _ cfg C K hC M hM
  dsimp only
  intro r hv hcol v i hi hh
  obtain ⟨binding⟩ := K.serviceBinding V C hC M hM
  refine ⟨?_, tests_coverage_clean S A V cfg C K hC M hM r hv hcol v i,
    read_bounds_clean S A V cfg C K hC M hM r hv hcol v i hi hh⟩
  intro s hs
  refine ⟨governing_bounds_clean S A V cfg C K hC M hM r hv hcol v i hi hh s hs, ?_⟩
  have exactLogs := Binding.governing_logs_clean_all S (cfg.policies M) r hv hcol
  rw [cfg.policy_eq M] at exactLogs
  have logs := exactLogs (C.serves M hM) K.service binding v i
  have member := Set.mem_image_of_mem (fun s => s.log) hs
  rw [logs] at member
  change s.log ∈ M.installed
    ((AsChainShape.interface S (cfg.policies M)).commitLog r s.chain)
  rw [Binding.governing_chain S (cfg.policies M) r v i s hs]
  exact member

end Consensus.Goldilocks.Dynasty
end

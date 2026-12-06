module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadExtension

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- Assemble event safety and directional read extension for a Sleepy run. -/
theorem sleepyInvariant_of_readHeadCover (sleepy : SleepyRun r)
    (service : ACServiceBefore r r.2.horizon) (frames : AnchoredFrames r)
    (cover : ReadHeadCover r) : SleepyInvariant r :=
  let safe := sleepy_eventSafety sleepy service frames
  ⟨safe, read_extension_of_headCover sleepy.1 safe cover⟩

end Consensus.EpbsGoldilocks

end

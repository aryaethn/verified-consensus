module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Read

/-! # Sleepy safety on the restricted system -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

set_option backward.isDefEq.respectTransparency false in
theorem sleepySafe_of_readPoint (service : RegimeService ep V) (sleepy : SleepyLayer1 ep V)
    (prefix_of_extends : ConfirmedLedgerPrefix ep V)
    (agree : ∀ (r : (epbsSystem ep V).Run), SleepyRun r →
      AnchoredFrames r → (∀ i x y, i ≤ r.2.events.length →
        EventWithin r i x → EventWithin r i y → CompatibleNodes r x y) →
      ∀ v w j k, ReadyCut r v j → ReadyCut r w k →
      CompatibleNodes r (confirmedReadAtCut r v j) (confirmedReadAtCut r w k)) :
    SleepySafe ep V := by
  intro cap out hcap hout r hv hs
  by_cases hc : (epbsSystem ep V).Excuse r
  · exact Or.inr hc
  left
  have ho : out = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hout).symm
  subst out
  have run : SleepyRun r := ⟨⟨hv.1, hc⟩, hv.2, hs⟩
  have frames := sleepy.frames r run
  have sync := service.sleepy r hv.1 hc hv.2 hs
  constructor
  · intro v w j k hj hk hv' hw'
    exact (agree r run frames (sleepy.EventSafety r run sync frames) v w j k
      ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩).imp
      (prefix_of_extends.prefix r hv.1 hc v w j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩)
      (prefix_of_extends.prefix r hv.1 hc w v k j ⟨hk.1, hw'.1⟩ ⟨hj.1, hv'.1⟩)
  · intro v j k hj hjk hk hv' hw'
    exact prefix_of_extends.prefix r hv.1 hc v v j k ⟨hj.1, hv'.1⟩ ⟨hk.1, hw'.1⟩
      (sleepy.Extension r run sync frames v j k hjk ⟨hj.1, hv'⟩ ⟨hk.1, hw'⟩)

end Consensus.EpbsGoldilocks.Correct

end

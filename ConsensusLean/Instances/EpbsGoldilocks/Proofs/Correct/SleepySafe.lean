module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Safe
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadReceipt

/-! # Sleepy ready-reader safety

Ready readers' confirmed tips are comparable and a reader's tips only extend
(`SleepyLayer1.Extension`); run ancestry of confirmed tips is a ledger prefix. Stock
`sleepy_safety_reduction` (`Goldilocks/Lemmas/Generic/ClaimReductionEdges.lean:98`) needs a
stored read context and a chain-shape map; the direct ePBS reads need neither. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **Sleepy safety** (`sleepySafe`), from the inputs of the other lanes. -/
theorem sleepySafe_of (h : SleepyRowInputs ep V) : SleepySafe ep V := by
  intro cap g hcap hg r hvalid hsl
  have hv := hvalid
  have hadm := relayed_of_valid hvalid
  by_cases hexc : (epbsSystem ep V).Excuse r
  · exact Or.inr hexc
  refine Or.inl ?_
  have hgc : g = .confirmed := by
    rcases hcap with rfl | rfl <;> exact (Option.some.inj hg).symm
  subst hgc
  have hrun : SleepyRun r := ⟨⟨hv, hexc⟩, ⟨_, hadm⟩, hsl⟩
  have hsvc := h.service r hv hexc ⟨_, hadm⟩ hsl
  have hfr := h.frames r hrun
  have honest {u : V} {i : Nat} (hi : i ≤ r.2.events.length)
      (hu : r.2.point.Ready ((epbsSystem ep V).cDur (epbsContract ep) r) u (r.2.cutTime i)) :
      HonestCut r u i := ⟨hi, hu.1⟩
  have prefix_of {u w : V} {i k : Nat} (hi : HonestCut r u i) (hk : HonestCut r w k)
      (he : RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r w k)) :
      Family.out (Reads.atCut r u i) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed :=
    confirmed_prefix_of_runExtends hrun.1 hi hk he
  refine ⟨?_, ?_⟩
  · intro u w i k hi hk hu hw
    rcases ready_confirmed_compatible h hrun hsvc hfr (honest hi.1 hu) (honest hk.1 hw) with
      he | he
    · exact Or.inl (prefix_of (honest hi.1 hu) (honest hk.1 hw) he)
    · exact Or.inr (prefix_of (honest hk.1 hw) (honest hi.1 hu) he)
  · intro u i k hi hik hk hu hu'
    exact prefix_of (honest hi.1 hu) (honest hk.1 hu')
      (h.Extension r hrun hsvc hfr u i k hik ⟨hi.1, hu⟩ ⟨hk.1, hu'⟩)

end Consensus.EpbsGoldilocks.Correct

end

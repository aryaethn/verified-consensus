module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint

/-! # Bridges from the refined read contracts to L0 ledger reads -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- Representation obligation shared by all three confirmed-prefix rows. It needs
the retained headers and binding FULL envelopes, not just comparable tip roots. -/
structure ConfirmedLedgerPrefix (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] :
    Prop where
  «prefix» : ∀ (r : (epbsSystem ep V).Run),
    (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r →
    ∀ v w j k, HonestCut r v j → HonestCut r w k →
    RunExtends r (confirmedReadAtCut r v j) (confirmedReadAtCut r w k) →
    Family.out (Reads.atCut r v j) .confirmed <+: Family.out (Reads.atCut r w k) .confirmed

theorem proposed_time {r : (epbsSystem ep V).Run} {i : Nat} {B : Beacon (Fintype.card V)}
    (h : Proposed ep r i B) : evtTime r i = 4 * r.1.ΔAC * B.slot := by
  simp only [evtTime, Run.cutTime, h.1, Event.time]

/-- A read at the end of time is honest at its actual cut, even if the last
event happened earlier than the requested time. -/
theorem ReadyRead.honestEndCut {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    (h : ReadyRead ep r v t) : HonestCut r v ((epbsSystem ep V).trace r |>.endCut t) := by
  let k := ((epbsSystem ep V).trace r).endCut t
  change k ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime k)
  refine ⟨Nat.findGreatest_le _, fun hf => h.2.2.1 (r.2.point.faultyAt_mono ?_ hf)⟩
  exact Nat.findGreatest_spec (P := fun i => r.2.cutTime i ≤ t)
    (Nat.zero_le r.2.events.length) h.1

theorem tx_mem_readAt_of_onChain {r : (epbsSystem ep V).Run} {out : Output} {v : V} {t : Time}
    {B : Beacon (Fintype.card V)} {status : Status} {x : Tx}
    (hB : 0 < B.slot) (hchain : OnChain ep r out v t B status) (hx : x ∈ Blocks.decodeTxs B.input) :
    x ∈ ((epbsSystem ep V).trace r).readAt out v t := by
  classical
  change x ∈ Family.out (localAt ep r v t) out
  rw [Family.out, List.mem_eraseDups]
  apply List.mem_flatMap.mpr
  refine ⟨(B, status), hchain, ?_⟩
  simp only [Nat.ne_of_gt hB, ite_false]
  exact List.mem_append_left _ hx

end Consensus.EpbsGoldilocks

end

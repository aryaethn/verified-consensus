module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # No slot confirmation before an honest proposal -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- No honest confirmation of the proposal's slot predates the proposal event. A regular
confirmation is too late, and an optimistic confirmation needs an honest HEAD whose cast frame
already contains a block from that slot. -/
theorem no_early_optimistic (hrun : SleepyRun r) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot) {v : V} {j' p : Nat} {x : Node}
    (hx : SlottedConfirmation r v j' p Q.slot x)
    (hv : r.2.point.HonestAt v (evtTime r j')) (hj' : j' < i) : False := by
  have hvalid := hrun.1.1
  have hi := (List.getElem?_eq_some_iff.mp hQ.1.1).1
  have ht := (Family.evtTime_le_evtTime hvalid hj'.le hi).trans_eq hQ.1.evtTime_eq
  have hΔ := r.1.ΔAC_pos
  obtain ⟨e, he, ℓ, hℓ, h | h⟩ := slottedConfirmation_iff.mp hx
  · obtain ⟨q, hq, hk, hs, -⟩ := h
    have htime := logged_regular_time hvalid he hℓ hq hk
    rw [hs] at htime
    push_cast at htime
    linarith
  · obtain ⟨hs, U, hu, hsel⟩ := h
    obtain ⟨-, k, -, a, -, ha, hkj, has, -⟩ := optimistic_selection_supporter_emitted hvalid
      (sleepy_optimistic_committee_budget hrun) hv he hℓ hu hs hsel
    obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.mp ha
    obtain ⟨ev, hev, heq⟩ := cast_event r hvalid hq hqa
    have hqtime : evtTime r k = q.time := (Family.evtTime_of hev).trans heq
    have hkt := (Family.evtTime_le_evtTime hvalid hkj hx.event_lt_length).trans ht
    have has' : 0 < a.slot := has.symm ▸ hpos
    have hslot := (cast_times hvalid hq hqa has').1
    have hearly : let sp := Family.params (Reads.atCut r (r.2.key a.signer) k)
        q.time < sp.ts (sp.slot q.time) + sp.Δ := by
      intro sp
      rw [hslot, has, ← hqtime]
      change evtTime r k < 4 * r.1.ΔAC * Q.slot + r.1.ΔAC
      linarith
    obtain ⟨B, hB, -, hBs⟩ :=
      earlyCastSlot_iff.mp (earlyCastSlot_of_valid hvalid) _ _ _ _ hq hqa hearly
    have hhon : ∀ l < k + 1, ∀ O τ,
        r.2.events[l]? = some (.deliver (r.2.key a.signer) O τ) →
        r.2.key Q.proposer ∉ r.2.faultyAt τ := by
      intro l hl O τ hdel hf
      have hle := Family.evtTime_le_evtTime hvalid (Nat.le_of_lt_succ hl)
        ((List.getElem?_eq_some_iff.mp hev).1)
      have hτ := ((Family.evtTime_of hdel).symm.trans_le hle).trans hkt
      exact hQ.2 (r.2.faultyAt_mono (hτ.trans (Int.le_add_of_nonneg_right hΔ.le)) hf)
    obtain ⟨u, hheld | hheld⟩ := cast_frame_blocks r hvalid hq hqa B hB
    all_goals
      have hbefore := (held_eq_proposal r hvalid hQ.1 hheld (hBs.trans has) hpos hhon).2
      omega

end Consensus.EpbsGoldilocks

end

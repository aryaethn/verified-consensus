module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.SeedCandidacy

/-! # Healthy suppliers of the deadline replay inputs

Parts of `DeadlineCastInputsSubset` from a healthy, served run: the proposal is in every honest
deadline cast frame of its slot, by its proposer's own acceptance at the slot start
(`proposal_own_accept`) and block service, given a floor below the proposal at the cast. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The proposal is in an honest deadline cast frame of its slot**, in a healthy run served
through the cast, when the cast event's floors are below it. -/
theorem proposal_mem_cast_frame {g z : Time} (hh : HealthyRun r g) (hnet : NetService r g z)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs0 : 0 < B.slot)
    (hg : max g 0 ≤ slotStart r B.slot) {y : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh' : q.emittedHead = some h) (ht : q.time = slotStart r B.slot + r.1.ΔAC)
    (hy : r.2.point.HonestAt y q.time) (hz : q.time ≤ z)
    (hfloor : ∀ p < (eventLog r y j).length,
      Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F B) :
    B ∈ q.frame.tree := by
  have hv := hh.1.1
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨p, e, ℓ, hpe, -, -, hf⟩ := cast_call_store hv hq hh'
  have hp := (List.getElem?_eq_some_iff.mp hpe).1
  obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
  have hjt : evtTime r j = q.time := (Family.evtTime_of hev).trans het
  have hjy : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  obtain ⟨hacc, -⟩ := proposal_own_accept hv hh.1.2 hB hs0
  have hit : evtTime r i = slotStart r B.slot := Proposed.evtTime_eq_slotStart hB.1
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i) := fun hf' =>
    hB.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf')
  have hdl : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r j := by
    have h := Family.deadline_le (r := r) (y := y) (k := j) (τ := max (evtTime r i) g)
      (δ := r.1.ΔAC) (S := max g 0) (fun j' _ hj' => by
        obtain ⟨t, ht'⟩ := Family.restart_event hv hj'
        rw [Family.evtTime_of ht']
        exact restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? ht'))
    have hm : max (max (evtTime r i) g) (max g 0) = slotStart r B.slot := by
      rw [hit, max_assoc, max_eq_right (le_max_left g 0), max_eq_left hg]
    rw [hm] at h
    rw [hjt, ht]
    exact h
  obtain ⟨hsub0, hF0⟩ := fgBeforeCall_mono (r := r) y j (Nat.zero_le p)
  have hsubH := fgBeforeCall_honestBlocks hv (p := p) (isCall_of_log_index hp).1 hjy
  have hfl0 : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F B :=
    (Goldilocks.Anc.mono hsubH hF0).trans (hfloor p hp)
  have hBst := held_at_close_of_served_block hnet hx (Or.inl hacc) hjy hp (hjt ▸ hz) hdl hfl0
  have hreach := reachable_fgBeforeCall (r := r) y j p
  have hcoh := honestBlocks_coherent hh.1
  have hBF : (fgBeforeCall r y j p).Anc (fgBeforeCall r y j p).F B :=
    ProtocolBlocks.anc_of_anc_universe hreach hcoh hsubH (hfloor p hp) hBst
  have hErase : eraseBlock B = B := by
    have hpost := (fgBeforeCall_tree_bounds (r := r) y j p).2 hBst
    have hst := Family.store_header_retained r y (j + 1) B
    have hc := (Family.covered_atCut r y (j + 1)).erase
    obtain ⟨⟨B', u⟩, hBu, hB'⟩ := List.mem_map.mp (hst.mp hpost)
    change B' = B at hB'
    subst hB'
    have hm : ((eraseState (Reads.atCut r y (j + 1)).node.ac).blocks).map Prod.fst =
        (Reads.atCut r y (j + 1)).node.ac.blocks.map Prod.fst := by rw [hc]
    change ((Reads.atCut r y (j + 1)).node.ac.blocks.map (Prod.map eraseBlock id)).map
      Prod.fst = _ at hm
    rw [List.map_map] at hm
    exact (List.map_eq_map_iff.mp hm) _ hBu
  rw [hf]
  exact ⟨B, ⟨hBst, hBF⟩, hErase⟩

end Consensus.EpbsGoldilocks

end

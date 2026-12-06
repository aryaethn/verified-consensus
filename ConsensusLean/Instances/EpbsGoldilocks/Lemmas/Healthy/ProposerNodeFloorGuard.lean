module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallFloorWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order

/-! # The proposer's node floor in a frame window

`ProposerNodeFloorPrev` at an honest proposal whose read and previous-slot casts lie in a frame
window: the proposer's finalized block `F` and each previous-slot honest HEAD target block `T` are
comparable (`callFloor_head_comparable_of_window`). If `F ⪯ T`, `⟨F, PENDING⟩` is below the target.
If `T ≺ F`, a PENDING target is below `⟨F, PENDING⟩`; a FULL or EMPTY target has a viable witness
`W` on its status line in the cast store (`emitted_resolved_cast_witness`, which uses the present
guard for a presented EMPTY), `F ⪯ W` (`floor_anc_of_frameWindow`), so `F` lies past the child of
`T` binding that status, and the target is below `⟨F, PENDING⟩`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Goldilocks in
/-- **The proposer's node floor in a frame window.** For an honest proposal `Q` at event `i` of a
run healthy from `g`, in a frame window `[lo, hi]` holding the proposal (`ts(Q.slot) ≤ hi`) and the
previous slot's casts (`lo ≤ ts(Q.slot - 1)`), the proposer's finalized node `⟨F, PENDING⟩` is
comparable with every horizon-honest HEAD target of slot `Q.slot - 1`. -/
theorem proposerNodeFloorPrev_of_window {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {i : Nat} {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hlo : lo ≤ slotStart r (Q.slot - 1)) (hhi : slotStart r Q.slot ≤ hi) :
    ProposerNodeFloorPrev r i Q := by
  rw [proposerNodeFloorPrev_iff]
  intro a j ha has hah
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ := r.1.ΔAC_pos
  have hcb := honestChildBinds hv hnc
  have hcoh := honestBlocks_coherent hh.1
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    (heldBlocks_coherent hv hnc).1.mono honestBlocks_subset_held
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  have laws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  set w := r.2.key Q.proposer with hwdef
  -- the proposer's read: its first call store, in the window
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hQ.1 hpos
  have hpp := (List.getElem?_eq_some_iff.mp he).1
  have h0 : 0 < (eventLog r w i).length := lt_of_le_of_lt (Nat.zero_le _) hpp
  have hil : i < r.2.events.length := (isCall_of_log_index hpp).1
  have hit : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
  have hwi : r.2.point.HonestAt w (evtTime r i) := fun hf =>
    hQ.2 (r.2.point.faultyAt_mono (by rw [hit]; linarith only [hΔ]) hf)
  have hwc : r.2.point.HonestAt w (r.2.cutTime i) := fun hf =>
    hwi (r.2.point.faultyAt_mono (laws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)
  have hsQ : slotStart r Q.slot = slotStart r (Q.slot - 1) + 4 * r.1.ΔAC := by
    have : Q.slot = (Q.slot - 1) + 1 := by omega
    conv_lhs => rw [this]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hilo : lo ≤ evtTime r i := by rw [hit]; linarith only [hlo, hsQ, hΔ]
  have hihi : evtTime r i ≤ hi := hit ▸ hhi
  set F := (Reads.atCut r w i).node.fg.F with hFdef
  have hF0 : (fgBeforeCall r w i 0).F = F := rfl
  have hFH : F ∈ HonestBlocks r :=
    store_subset_honestBlocks hv hil.le hwc (Goldilocks.Store.cache_invariants _ _ _ _
      (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w i)).1).1
  -- the cast, in the window
  obtain ⟨q, hq, hqa, hqh⟩ := emittedAt_iff.mp ha
  have hjl := emittedAt_lt_length hv ha
  have hcut : r.2.cutTime (j + 1) = evtTime r j := by
    simp only [Model.Run.cutTime, evtTime, List.getElem?_eq_getElem hjl]
  obtain ⟨hat1, hat2⟩ := emittedAt_time hv ha
  rw [hcut] at hat1 hat2
  have hsa : slotStart r (Q.slot - 1) = 4 * r.1.ΔAC * a.slot := by
    rw [show Q.slot - 1 = a.slot by omega]; rfl
  have hjlo : lo ≤ evtTime r j := by linarith only [hlo, hsa, hat1]
  have hjhi : evtTime r j ≤ hi := by linarith only [hhi, hsQ, hsa, hat2, hΔ]
  have hjH : evtTime r j ≤ r.2.horizon := by
    have h := (hv.in_horizon _ (List.getElem_mem hjl)).2
    simpa only [evtTime, Model.Run.cutTime, List.getElem?_eq_getElem hjl] using h
  have hy : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := fun hf =>
    hah (r.2.point.faultyAt_mono hjH hf)
  have hyc : r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (j + 1)) := hcut ▸ hy
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH : T ∈ HonestBlocks r := store_subset_honestBlocks hv hjl hyc hT
  have htgt : a.target = ⟨T.root, a.target.status⟩ := by rw [hTr]
  have left (h : Goldilocks.Anc (HonestBlocks r) F T) :
      RunExtends r ⟨F.root, .pending⟩ a.target := by
    rw [htgt]; exact runExtends_pending_of_anc hcb hFH h _
  rcases callFloor_head_comparable_of_window hW hh.1 hmargin h0 hwi hilo hihi ha hy hjlo hjhi
    hTH hTr with hFT | hTF
  · exact Or.inl (left hFT)
  by_cases hTFe : T = F
  · exact Or.inl (left (hTFe ▸ .refl))
  by_cases hst : a.target.status = .pending
  · right
    rw [htgt, hst]
    exact runExtends_pending_of_anc hcb hTH hTF .pending
  -- a resolved target: its viable witness is above the proposer's floor
  obtain ⟨p, hp, W, hWt, hWV, hWl⟩ := emitted_resolved_cast_witness hh.1 ha hst hq hqa
  have hWH : W ∈ HonestBlocks r := fgBeforeCall_honestBlocks hv hjl hy hWt
  have hFW : Goldilocks.Anc (HonestBlocks r) F W :=
    floor_anc_of_frameWindow hW hh.1 hp h0 hy hwi hjlo hjhi hilo hihi hWt hWV hmargin
  rcases hWl with hWr | hext
  · obtain rfl : W = T := hinj hWH hTH (hWr.trans hTr.symm)
    exact Or.inl (left hFW)
  have hWT : W.root ≠ T.root := by
    intro hr
    obtain rfl : W = T := hinj hWH hTH hr
    exact hTFe (Goldilocks.Anc.antisymm hcoh hTF hFW)
  obtain ⟨B0, -, hE⟩ := runExtends_iff.mp hext
  rw [htgt] at hE
  obtain ⟨st, C, hC, hbind, hs, hCW⟩ := extends_child hinj hTH hE hWT
  have hbind' : ChildBinds T C a.target.status := by
    rcases hs with hp' | hs'
    · exact absurd hp' hst
    · rw [hs']; exact hbind
  have hstep : RunExtends r a.target ⟨C.root, .pending⟩ := by
    rw [htgt]
    exact runExtends_iff.mpr ⟨T, hTH, .single ⟨T, hTH, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind'⟩⟩⟩
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B0, ∅⟩) hinj hC hCW
  obtain rfl : D = W := hinj hD hWH hDr
  have hCW' : Goldilocks.Anc (HonestBlocks r) C D := hCD
  rcases Goldilocks.Anc.total hcoh hCW' hFW with hCF | hFC
  · exact Or.inr (runExtends_trans hstep (runExtends_pending_of_anc hcb hC hCF .pending))
  · rcases hFC.cases_tail with hFCe | ⟨P, hFP, hPC⟩
    · exact Or.inr (runExtends_trans hstep (hFCe ▸ runExtends_pending_of_anc hcb hC .refl _))
    · obtain ⟨hP, -, hpar⟩ := hPC
      obtain rfl : P = T := hinj hP hTH (Option.some.inj (hpar.symm.trans hbind.1))
      exact absurd (Goldilocks.Anc.antisymm hcoh hTF hFP) hTFe

end Consensus.EpbsGoldilocks

end

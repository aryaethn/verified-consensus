module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RefinedAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Output
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  {r : (epbsSystem ep V).Run}

/-- A ready final-window duty with a full delay left in the horizon supplies an actual
honest proposal at its slot, not just a selected proposer. -/
theorem final_anchor_proposal (hv : (epbsSystem ep V).Valid r) {s : Nat} (hs : 0 < s)
    (hh : slotStart r s + r.1.ΔAC ≤ r.2.horizon)
    (hd : Blocks.HonestReadyIn r.2.point r.2.key (fun u => r.2.sel (.proposer u))
      s ((epbsSystem ep V).cDur (epbsContract ep) r) (slotStart r s) r.1.ΔAC) :
    ∃ i B, HonestProposal r i B ∧ B.slot = s ∧ B.root ≠ ep.genesisRoot ∧
      ReadyRead ep r (r.2.key B.proposer) (slotStart r s) := by
  obtain ⟨⟨k, hk⟩, h⟩ := hd
  obtain ⟨hr, hhon⟩ := h k hk
  have h0 : 0 ≤ slotStart r s := by
    change (0 : Int) ≤ 4 * (r.1.ΔAC : Int) * (s : Int)
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) r.1.ΔAC_pos.le) (Int.natCast_nonneg _)
  have hready : ReadyRead ep r (r.2.key k) (slotStart r s) :=
    ⟨h0, (le_add_of_nonneg_right r.1.ΔAC_pos.le).trans hh, hr⟩
  obtain ⟨i, B, hp, hkB, hsB⟩ := exists_proposed_of_ready hs hk hv hready
  have hroot : B.root ≠ ep.genesisRoot := by
    obtain ⟨_, o, _, item, _, _, hB⟩ := hp
    rw [hB]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split_ifs <;> omega
  change r.2.point.HonestAt (r.2.key k) (min (slotStart r s + r.1.ΔAC) r.2.horizon) at hhon
  rw [min_eq_left hh] at hhon
  exact ⟨i, B, ⟨hp, by simpa only [hkB, hsB] using hhon⟩, hsB, hroot, hkB.symm ▸ hready⟩

/-- An ancestor in the reader's full FG store is on the finalized output path.
The pruned AC frame would omit precisely the ancestors this read needs. -/
theorem finalized_onChain_of_store_anc {y : V} {t : Time} {B : Beacon (Fintype.card V)}
    (h : let fg := (localAt ep r y t).node.fg; fg.Anc B fg.F) :
    ∃ status, OnChain ep r .finalized y t (eraseBlock B) status := by
  let j := ((epbsSystem ep V).trace r).endCut t
  let L := Reads.atCut r y j
  let Φ : Frame (Fintype.card V) := ⟨L.node.fg.tree, L.node.fg.F, ∅⟩
  have hAnc : Φ.Anc B Φ.F := h
  obtain ⟨hr, hBound, _, _⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hF : Φ.F ∈ Φ.tree := (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have mem_of_anc {C} (ha : Φ.Anc B C) (hC : C ∈ Φ.tree) : B ∈ Φ.tree := by
    induction ha with
    | refl => exact hC
    | tail _ hp ih => exact ih hp.1
  have hB := mem_of_anc hAnc hF
  have he := extends_pending_of_anc (Φ := eraseFrame Φ)
    (fun hp => by
      obtain ⟨s, hs⟩ := boundTree_iff.mp (boundTree_erase hBound) _ hp.2.1 _ hp.1 hp.2.2
      refine ⟨hs.2.1, ?_⟩
      cases s with
      | pending => exact hs.2.2.elim
      | full => exact Or.inr hs.2.2
      | empty => exact Or.inl hs.2.2) (anc_erase hAnc)
  obtain ⟨status, _, hm⟩ := mem_refinedPath_of_extends (Φ := eraseFrame Φ)
    (fun _ ⟨C, hC, hEq⟩ => hEq ▸ eraseBlock_mem_retained r y j hC)
    (Family.retained_headers r y j).2 ⟨B, hB, rfl⟩ he
  exact ⟨status, hm⟩

end Consensus.EpbsGoldilocks

end

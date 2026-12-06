module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteInputs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ViableLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

/-! # The current-slot block of an optimistic write is viable in the write's call frames

`WriteBlockViable` (part (b) of `WriteLineViable`): a current-slot honest block `C` above the
selected node `x`, held by the writer from the write's entry on, is a viable head of every later
erased call frame of the event, and `x` is rooted there. The drained line viability at the cut
after the event (`honestTargetsOnLine_of_drained`) holds in every reachable sub-store of that
cut's store (`viableHead_of_line`); the call stores are such sub-stores, and their finalized block
is below the cut's (`fgBeforeCall_F_anc`), hence below `x`'s block when the cut's is. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A stored block is of a slot at most the slot of every event from the cut's last one on
(as `store_slot_le`). -/
private theorem store_slot_le' (hv : (epbsSystem ep V).Valid r) (y : V) {k m : Nat}
    (hm : m < r.2.events.length) (hkm : k ≤ m + 1) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r y k).node.fg.tree) :
    B.slot ≤ (Family.params (Reads.atCut r y k)).slot (evtTime r m) := by
  obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y k)).1 B hB
  have hs := blockSlots_iff.mp (blockSlots_atCut r y k) _ hu
  have hu' := Family.blocks_stamp_le hv y k _ hu m hkm hm
  change B.slot ≤ _ at hs
  refine hs.trans ?_
  by_cases h0 : 0 ≤ u
  · exact ProtocolBlocks.slot_mono _ h0 hu'
  · have h' : (Family.params (Reads.atCut r y k)).slot u = 0 := by
      change Nat.findGreatest
        (fun x => (Family.params (Reads.atCut r y k)).toParams.slotTime x ≤ u) u.toNat = 0
      rw [Int.toNat_eq_zero.mpr (le_of_lt (not_le.mp h0))]; rfl
    rw [h']
    exact Nat.zero_le _

/-- A refined path to a beacon's node starts at a block below it (as `anc_of_extends_to`). -/
private theorem anc_of_extends_to' {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {C : Beacon n} (hC : C ∈ Φ.tree)
    {x : Node} {i : Status} (h : Extends Φ x ⟨C.root, i⟩) :
    ∃ L ∈ Φ.tree, L.root = x.root ∧ Φ.Anc L C := by
  rcases Relation.ReflTransGen.cases_head h with hx | ⟨y, hxy, hy⟩
  · exact ⟨C, hC, by rw [hx], .refl⟩
  · obtain ⟨A, hA, hAr, -⟩ := hxy
    have hx : x = ⟨A.root, x.status⟩ := by cases x; simp only at hAr ⊢; rw [hAr]
    rw [hx] at h
    obtain ⟨D, hD, hDr, hAD⟩ := anc_of_extends hRoot hA h
    obtain rfl : D = C := hRoot hD hC hDr
    exact ⟨A, hA, hAr, hAD⟩

set_option backward.isDefEq.respectTransparency false in
/-- **`WriteBlockViable` from the honest targets on `C`'s line.** For the writer `v` honest at its
event `a`, `x` below `⟨C, PENDING⟩` in the run with `C` an honest block of the event's slot held
from the write's entry `p` on, `x`'s block above the finalized block of `v`'s store at the cut
after the event, `C`'s height there above the reset height, and every honest attestation released
before that cut above the reset height naming a block on `C`'s line
(`HonestTargetsOnLineBefore`): `C` is in the viable tree of every later erased call frame of the
event, and `x` is rooted there. -/
theorem writeBlockViable_of_lineTargets (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (hxC : RunExtends r x ⟨C.root, .pending⟩) (hCH : C ∈ HonestBlocks r)
    (hCs : C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hTL : HonestTargetsOnLineBefore r (resetHeight r g) C (a + 1))
    (hCp : C ∈ (fgBeforeCall r v a p).tree)
    (hHC : resetHeight r g + 1 ≤ ((Reads.atCut r v (a + 1)).node.fg.σ C.root).h)
    (hFX : ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc (Reads.atCut r v (a + 1)).node.fg.F X) :
    WriteBlockViable r v a p x C := by
  rw [writeBlockViable_iff]
  intro p' e' ℓ' hpp he hc _ _ _ _
  have hcoh := heldBlocks_coherent hv hnc
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  let K := (Reads.atCut r v (a + 1)).node.fg
  let st := fgBeforeCall r v a p'
  have hr := reachable_fgBeforeCall (r := r) v a p'
  have hKH : K.tree ⊆ HonestBlocks r := store_subset_honestBlocks hv (k := a + 1) ha hon
  have hstK : st.tree ⊆ K.tree := (fgBeforeCall_tree_bounds (r := r) v a p').2
  have hheld : ∀ B ∈ st.tree, B ∈ FGProjection.RunCuts.HeldBlocks r :=
    fun B hB => honestBlocks_subset_held (hKH (hstK hB))
  have toSt {X Y : Beacon (Fintype.card V)} (h : Goldilocks.Anc (HonestBlocks r) X Y)
      (hY : Y ∈ st.tree) : st.Anc X Y :=
    storeAnc_of_held_anc hcoh hr hheld (Goldilocks.Anc.mono honestBlocks_subset_held h) hY
  have hCst : C ∈ st.tree := (fgBeforeCall_mono (r := r) v a hpp).1 hCp
  -- `x`'s block below `C`
  obtain ⟨X, hXK, hXr, hFXK⟩ := hFX
  obtain ⟨G0, -, hext⟩ := runExtends_iff.mp hxC
  obtain ⟨L, hL, hLr, hLC⟩ := anc_of_extends_to' (Φ := ⟨HonestBlocks r, G0, ∅⟩) hinj hCH hext
  obtain rfl : L = X := hinj hL (hKH hXK) (hLr.trans hXr.symm)
  have hXC : st.Anc L C := toSt hLC hCst
  have hXst : L ∈ st.tree := anc_mem_left hXC hCst
  -- the call store's finalized block is below the cut's, hence below `x`'s block
  have hFF : K.Anc st.F K.F := (fgBeforeCall_F_anc (r := r) v p' (Nat.lt_succ_self a)).2
  have hFXst : st.Anc st.F L := by
    have hK' : K.Anc st.F L := hFF.trans hFXK
    exact toSt (Goldilocks.Anc.mono hKH hK') hXst
  have hFC : st.Anc st.F C := hFXst.trans hXC
  -- `C` is a viable head of the call store's erased frame
  have hslot : ∀ Y ∈ K.tree, Y.slot ≤ C.slot + 1 := by
    intro Y hY
    have h := store_slot_le' hv v (m := a) ha le_rfl hY
    have he : (Family.params (Reads.atCut r v (a + 1))).slot (evtTime r a) =
        (Family.params (Reads.atCut r v a)).slot (evtTime r a) := rfl
    omega
  obtain ⟨-, -, -, hvh⟩ := viableHead_of_line hv hD (k := a + 1) (Nat.succ_le_of_lt ha) hTL
    (hstK hCst) hHC hslot (Reads.atCut r v a) st hr hstK ⟨C, hCst, rfl, hFC⟩
  have frame_anc : ∀ {Y : Beacon (Fintype.card V)}, st.Anc st.F Y →
      st.toFrame.Anc st.toFrame.F Y := by
    intro Y h
    induction h with
    | refl => exact .refl
    | @tail Y C' hFY hYC ih =>
      exact ih.tail ⟨⟨hYC.1, hFY⟩, ⟨hYC.2.1, hFY.tail hYC⟩, hYC.2.2⟩
  have hΦ := acCall_frame_eq_replay he hc
  rw [hΦ]
  have hCt : eraseBlock C ∈ (eraseFrame st.toFrame).tree := ⟨C, ⟨hCst, hFC⟩, rfl⟩
  exact ⟨⟨eraseBlock C, ⟨hCt, anc_erase (frame_anc hFC), eraseBlock C, hCt, hvh, .refl⟩, rfl⟩,
    eraseBlock L, ⟨L, ⟨hXst, hFXst⟩, rfl⟩, hXr⟩

/-- **`WriteBlockViable` in a drained run** (`writeBlockViable_of_lineTargets`, with the honest
targets from `C`'s line voted and kept by `z ≥` the event's time,
`honestTargetsOnLine_of_drained`). -/
theorem writeBlockViable_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z)
    (hF : CommitteeHonestHalf r ((g / (4 * r.1.ΔAC)).toNat + 3))
    (hK : JointCarryStep r (resetHeight r g) ((g / (4 * r.1.ΔAC)).toNat + 3) g)
    {v : V} {a p : Nat} {x : Node} {C : Beacon (Fintype.card V)}
    (ha : a < r.2.events.length) (hon : r.2.point.HonestAt v (evtTime r a))
    (hxC : RunExtends r x ⟨C.root, .pending⟩) (hCH : C ∈ HonestBlocks r)
    (hCs : C.slot = (Family.params (Reads.atCut r v a)).slot (evtTime r a))
    (hVoted : LineVotedBy r C z) (hLine : LineKeptBy r C z) (haz : evtTime r a ≤ z)
    (hCp : C ∈ (fgBeforeCall r v a p).tree)
    (hHC : resetHeight r g + 1 ≤ ((Reads.atCut r v (a + 1)).node.fg.σ C.root).h)
    (hFX : ∃ X ∈ (Reads.atCut r v (a + 1)).node.fg.tree, X.root = x.root ∧
      (Reads.atCut r v (a + 1)).node.fg.Anc (Reads.atCut r v (a + 1)).node.fg.F X) :
    WriteBlockViable r v a p x C :=
  writeBlockViable_of_lineTargets hv hnc hD ha hon hxC hCH hCs
    (honestTargetsOnLine_of_drained hv hnc hD hCH hF hK hVoted hLine (k := a + 1)
      (Nat.succ_le_of_lt ha) haz) hCp hHC hFX

end Consensus.EpbsGoldilocks

end

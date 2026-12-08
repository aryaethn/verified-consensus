module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Inputs
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare

/-! # Sleepy inclusion with the proposer honest through its hold

This is `SleepyLayer1.ProposalCoverage`: a proposer ready at its slot start and honest one
delay later has its proposal in every confirmed read six delays on. A later regular update
of the reader adopts it into the record or finalized root (`slot_update_adopts`); that cover
persists to the read, since every later confirmation is compatible with the honest event above
the proposal (`recordOrF_mono_of_compat`). At the read the finalized block is comparable with
the proposal (anchored frames), so the proposal lies in the frame between the finalized root
and the record (`recordCover_frame`); the reader's head walk takes its branch
(`walkSteps_at_read`, from the honest slot-`(m + 1)` majority), so it is below the output head
(`headCover_of_walk`) and hence below the confirmed read. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A node of the read cut's frame between its finalized root and both its record and its
output head is below the confirmed read (`read_extends_of_cover` without the cover wrapper). -/
private theorem read_extends_of_frame (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hj : HonestCut r y j) {x : Node}
    (hFx : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
      ⟨(Goldilocks.Node.frame (Reads.atCut r y j).node).F.root, .pending⟩ x)
    (hxr : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) x
      (Reads.atCut r y j).node.ac.latestConfirmed)
    (hxh : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) x
      (headReadAtCut r y j)) :
    RunExtends r x (confirmedReadAtCut r y j) := by
  let L := Reads.atCut r y j
  let Φ := Goldilocks.Node.frame L.node
  let f : Node := ⟨Φ.F.root, .pending⟩
  let good := fun z => Extends Φ f z ∧ Extends Φ z L.node.ac.latestConfirmed ∧
    Extends Φ z (headReadAtCut r y j)
  have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)).1
  have ht := Goldilocks.Store.accepted_tree _ _ _ _ hr
  have hTree : Φ.tree.Finite := ht.1.subset fun _ hb => hb.1
  have hRoot : Set.InjOn Goldilocks.Block.root Φ.tree :=
    fun _ hB _ hC hEq => ht.2.1.1 hB.1 hC.1 hEq
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hx : good x := ⟨hFx, hxr, hxh⟩
  change RunExtends r x ((Confirmation.deepest Φ good).getD f)
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
    (fun _ hz => root_of_extends ⟨Φ.F, hF, rfl⟩ hz.1)
  rw [hm]
  exact ⟨Φ.F, honestBlocks_of_cut hv hj hF.1, extends_mono (Ψ := ⟨HonestBlocks r, Φ.F, ∅⟩)
    (fun X (hX : X ∈ Φ.tree) => honestBlocks_of_cut hv hj hX.1)
    (Confirmation.extends_deepest hTree hRoot hm hx
      (extends_total hRoot hx.2.1 (Confirmation.deepest_spec hm).1.2.1))⟩

/-- **Sleepy inclusion under hold.** -/
theorem heldProposalCoverage
    (hsafe : ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y) (hr : SleepyReadInputs ep V)
    (r : (epbsSystem ep V).Run)
    (hrun : SleepyRun r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : Proposed ep r i B)
    (hready : ReadyRead ep r (r.2.key B.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {u : Time} (hu : evtTime r i + 6 * r.1.ΔAC ≤ u) (hy : ReadyRead ep r y u) :
    RunExtends r ⟨B.root, .pending⟩ (confirmedRead r y u) := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  obtain ⟨k, hk, hcov⟩ :=
    adoptCover_iff.mp (slot_update_adopts hsafe hr r hrun hsvc hfr hB hready hhold hu hy)
  have hj := honestCut_endCut hv hy.1 hy.2.2.1
  have hF := F_le_confirmedRead hv hy.1 hy.2.2.1
  rcases hcov with ⟨hrec, ⟨z, hz, hbz⟩, hwalk⟩ | hfin
  · have hze : EventWithin r (((epbsSystem ep V).trace r).endCut u) z := by
      obtain ⟨y', i', p', hi', hy', hz'⟩ := hz
      exact ⟨y', i', p', lt_of_lt_of_le hi' hk, hy', hz'⟩
    have hsafe := hsafe r hrun hsvc hfr
    have hcmp : ∀ k', k ≤ k' → k' < ((epbsSystem ep V).trace r).endCut u → ∀ p x,
        ConfirmedEvent r y k' p x → NodesComparable r ⟨B.root, .pending⟩ x := by
      intro k' _ hk'j p x hx
      have hxe : EventWithin r (((epbsSystem ep V).trace r).endCut u) x :=
        ⟨y, k', p, hk'j, (honestCut_of_le hv hk'j hj).2, hx⟩
      rcases hsafe _ z x hj.1 hze hxe with hzx | hxz
      · exact nodesComparable_iff.mpr (Or.inl (runExtends_trans hbz hzx))
      · exact nodesComparable_of_common hv hnc hbz hxz
    rcases recordOrF_mono_of_compat hv hnc hk hj (Or.inl hrec) hcmp with hrecj | hfinj
    · have hHeld := record_held_atCut hv y (((epbsSystem ep V).trace r).endCut u)
      -- the finalized block is comparable with the proposal: both are below an honest event,
      -- or the finalized block is genesis
      have hFj : NodesComparable r ⟨B.root, .pending⟩
          ⟨(Reads.atCut r y (((epbsSystem ep V).trace r).endCut u)).node.fg.F.root, .pending⟩ := by
        rcases (hfr y _ hj).1 with hgen | ⟨x, hx, hFx⟩
        · obtain ⟨B0, hB0, hB0r⟩ :=
            root_of_extends_left hHeld (extends_store_of_run_valid hv hnc hj hrecj hHeld)
          have hg := genesis_le_store hv hj hB0
          rw [hB0r] at hg
          exact nodesComparable_iff.mpr (Or.inr (hgen ▸ hg))
        · rcases hsafe _ z x hj.1 hze hx with hzx | hxz
          · exact nodesComparable_of_common hv hnc (runExtends_trans hbz hzx) hFx
          · exact nodesComparable_of_common hv hnc hbz (runExtends_trans hFx hxz)
      rcases recordCover_frame hv hnc hj (Or.inr hrecj) hFj hHeld with hbF | ⟨hFb, hbrec⟩
      · exact runExtends_trans hbF hF
      · have hR := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y
          (((epbsSystem ep V).trace r).endCut u))).1
        have hFm : (Goldilocks.Node.frame (Reads.atCut r y
            (((epbsSystem ep V).trace r).endCut u)).node).F ∈
            (Goldilocks.Node.frame (Reads.atCut r y
              (((epbsSystem ep V).trace r).endCut u)).node).tree :=
          ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hR).1, .refl⟩
        have hbΦ := root_of_extends ⟨_, hFm, rfl⟩ hFb
        obtain ⟨hst, hwin⟩ := walkSteps_iff.mp (hwalk hbΦ)
        rcases headCover_of_walk r hrun hsvc hfr hsafe hj le_rfl hj.1 rfl hze hbz
            (Or.inr hbΦ) hst hwin with hbF | ⟨-, hbH⟩
        · exact runExtends_trans hbF hF
        · exact read_extends_of_frame hv hj hFb hbrec hbH
    · exact runExtends_trans hfinj hF
  · exact runExtends_trans (runExtends_trans hfin (finalized_pending_runExtends hv hnc hk hj)) hF

end Consensus.EpbsGoldilocks

end

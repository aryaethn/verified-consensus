module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SelectionStableProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation

/-! # Output and source provenance of the Sleepy layer

`SleepyLayer1Rest`'s provenance fields, in every clean run.

* **Output** (`outputProvenance`): the refined tip of an honest read is held by the reader's FG
  store, and it is the reader's PENDING floor or below its latest confirmation, which an earlier
  honest confirmation event of the reader wrote, or genesis (`latestConfirmed_writer`).
* **Source** (`sourceProvenance`): an AC-to-FG report returns the beacon of a domain node below a
  live fast lock; the beacon is the frame's finalized block, or a frame block whose PENDING node
  is below the lock, whose stored target traces to an earlier confirmation of the reporter
  (`entry_lock_origin`, `lockOrigin_slotted_atCut`). -/

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Output provenance at an honest cut.** -/
theorem outputProvenance (clean : CleanRun r) (y : V) (i : Nat) (hi : HonestCut r y i) :
    let c := confirmedReadAtCut r y i
    let L := Reads.atCut r y i
    (∃ B ∈ L.node.fg.tree, B.root = c.root) ∧
      (Anchored r i c ∨ RunExtends r c ⟨L.node.fg.F.root, .pending⟩) := by
  intro c L
  have hv := clean.1
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hFs := (Goldilocks.Store.cache_invariants _ _ _ _ hreach).1
  have hFt : (Goldilocks.Node.frame L.node).F ∈ (Goldilocks.Node.frame L.node).tree :=
    ⟨hFs, .refl⟩
  obtain ⟨hF, hfl | hrec⟩ := confirmedReadAtCut_record_or_floor r y i
  · obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨_, hFt, rfl⟩ hF
    refine ⟨⟨B, hB.1, hBr⟩, Or.inr ?_⟩
    change c = _ at hfl
    rw [hfl]
    exact runExtends_iff.mpr ⟨_, store_subset_honestBlocks hv hi.1 hi.2 hFs, .refl⟩
  obtain ⟨B, hB, hBr⟩ := root_of_extends ⟨_, hFt, rfl⟩ hF
  refine ⟨⟨B, hB.1, hBr⟩, Or.inl ?_⟩
  rcases Compat.latestConfirmed_writer r hv y i with hgen | ⟨a, ha, p, e, he, ℓ, hc, hw⟩
  · -- the record is genesis, which has no refined ancestor but itself
    left
    rw [hgen] at hrec
    rcases hrec.cases_tail with h | ⟨b, -, hb⟩
    · exact h.symm
    obtain ⟨P, -, -, (⟨-, -, hst⟩ | ⟨-, C, hC, hCr, hbind⟩)⟩ := hb
    · exact (hst rfl).elim
    have hstore := Goldilocks.Store.accepted_tree _ _ _ _ hreach
    have heq : C = (Family.params L).toParams.genesisBlock
        (epbsAC (Family.params L)).genesisPayload := hstore.2.1.1 hC.1 hstore.2.2.1 hCr
    have hp : C.parent = none := by rw [heq]; rfl
    have h1 := hbind.1
    rw [hp] at h1
    cases h1
  · right
    have ht : evtTime r a ≤ r.2.cutTime i := cutTime_le hv (by omega) hi.1
    have hon : r.2.point.HonestAt y (evtTime r a) :=
      fun hf => hi.2 (r.2.point.faultyAt_mono ht hf)
    have hev : ConfirmedEvent r y a p L.node.ac.latestConfirmed := by
      refine ⟨e, he, ℓ, hc, ?_⟩
      rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
      · exact Or.inr ⟨U, hU, hsel⟩
      · exact Or.inl ⟨q, hq, hk, hsel⟩
    exact ⟨_, ⟨y, a, p, ha, hon, hev⟩, runExtends_of_honestCut hv hi hrec⟩

/-- **Source provenance at a report entry.** -/
theorem sourceProvenance (clean : CleanRun r) (y : V) (i p : Nat) (Φ : Frame (Fintype.card V))
    (B : Beacon (Fintype.card V)) (hy : r.2.point.HonestAt y (evtTime r i))
    (hrep : ReportEntry r y i p Φ B) :
    ∃ R ∈ Φ.tree, eraseBlock R = B ∧ (R.root = ep.genesisRoot ∨ Φ.Anc R Φ.F ∨
      ∃ j q x, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧ ConfirmedEvent r y j q x ∧
        RunExtends r ⟨R.root, .pending⟩ x) := by
  classical
  have hv := clean.1
  have hnc := clean.2
  obtain ⟨e, he, ℓ, hc, hcall, rfl, hB⟩ := hrep
  have hil : i < r.2.events.length := by
    by_contra hn
    have : eventLog r y i = [] := by
      simp [eventLog, List.getElem?_eq_none_iff.mpr (show r.2.events.length ≤ i by omega)]
    rw [this] at he; cases he
  have hh : HonestCut r y (i + 1) := ⟨hil, hy⟩
  have hΦ : ℓ.frame = (fgBeforeCall r y i p).toFrame := acCall_frame_eq_replay he hc
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hsubH : ℓ.frame.tree ⊆ HonestBlocks r := by
    rw [hΦ]; exact fun _ h => fgBeforeCall_honestBlocks hv hil hy h.1
  have hFt : ℓ.frame.F ∈ ℓ.frame.tree := by
    rw [hΦ]; exact ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  have hne : (HonestBlocks r).Nonempty := ⟨_, hsubH hFt⟩
  -- the report is the beacon of a domain node below a live fast lock
  let sp := Family.params (Reads.atCut r y i)
  have hB' : (if AC.joined sp (eraseState e.acPre) (evtTime r i) then
      (Confirmation.deepest (eraseFrame ℓ.frame) fun x =>
        AC.domain sp (eraseState e.acPre) (eraseFrame ℓ.frame) (eraseFrame ℓ.frame).tree x ∧
        ∃ l ∈ AC.live sp (eraseState e.acPre) (eraseFrame ℓ.frame) (evtTime r i), l.fast ∧
          sp.slot (evtTime r i) ≤ l.slot + 2 ∧ Extends (eraseFrame ℓ.frame) x l.target).map
        (AC.beacon sp (eraseFrame ℓ.frame)) else none) = some B := hB
  split at hB'
  swap
  · cases hB'
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hB'
  obtain ⟨-, l, hl, -, -, hxl⟩ := (Confirmation.deepest_spec hx).1
  obtain ⟨m, hm, -, -, -, -, -, -, hlm⟩ := AC.mem_live hl
  have hxm : RunExtends r x m.target := runExtends_of_erase hsubH hne (hxl.trans hlm)
  -- the stored lock traces to an earlier confirmation of the reporter
  have origin : ∃ j q w, Earlier j q i p ∧ r.2.point.HonestAt y (evtTime r j) ∧
      ConfirmedEvent r y j q w ∧ RunExtends r m.target w := by
    rcases entry_lock_origin hv hh he hm with ⟨k, hk, hmk⟩ | ⟨q, hq, w, hw, hmw⟩
    · have hiC : HonestCut r y i := ⟨hil.le, fun hf => hy (r.2.point.faultyAt_mono
        (cutTime_le hv (Nat.le_succ i) hil) hf)⟩
      obtain ⟨i', hi', q, w, hw, hkw⟩ := lockOrigin_slotted_atCut hv i hiC k hk
      refine ⟨i', q, w, Or.inl hi', fun hf => hy (r.2.point.faultyAt_mono
        (cutTime_le hv (by omega) hil) hf), confirmedEvent_iff_exists_slot.mpr ⟨_, hw⟩,
        runExtends_trans hmk hkw⟩
    · exact ⟨i, q, w, Or.inr ⟨rfl, hq⟩, hy, hw, hmw⟩
  obtain ⟨j, q, w, hE, hyj, hw, hmw⟩ := origin
  by_cases hroot : ∃ C ∈ (eraseFrame ℓ.frame).tree, C.root = x.root
  · obtain ⟨hbt, hbr⟩ := AC.beacon_spec (sp := sp) (Φ := eraseFrame ℓ.frame) hroot
    obtain ⟨R, hR, hRe⟩ := hbt
    refine ⟨R, hR, hRe, Or.inr (Or.inr ⟨j, q, w, hE, hyj, hw, ?_⟩)⟩
    have hRr : R.root = x.root := by rw [← hbr, ← hRe]; rfl
    have hpx : RunExtends r ⟨R.root, .pending⟩ x := by
      refine runExtends_iff.mpr ⟨R, hsubH hR, ?_⟩
      obtain ⟨xr, xs⟩ := x
      change R.root = xr at hRr
      subst hRr
      cases xs with
      | pending => exact .refl
      | full => exact .single ⟨R, hsubH hR, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
      | empty => exact .single ⟨R, hsubH hR, rfl, Or.inl ⟨rfl, rfl, by simp⟩⟩
    exact runExtends_trans hpx (runExtends_trans hxm hmw)
  · have hbF : AC.beacon sp (eraseFrame ℓ.frame) x = (eraseFrame ℓ.frame).F := by
      unfold AC.beacon
      exact dite_eq_right_iff.mpr fun h => (hroot h).elim
    exact ⟨ℓ.frame.F, hFt, hbF.symm, Or.inr (Or.inl .refl)⟩

end Consensus.EpbsGoldilocks

end

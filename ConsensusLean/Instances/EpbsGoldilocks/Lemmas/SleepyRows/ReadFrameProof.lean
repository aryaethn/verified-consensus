module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SameSlotCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # `ReadFrameAt` on the Sleepy path

The earlier read `x` is rooted in the read frame (its walk domain, `readDomainAt_of_sleepy`).
A resolved split `⟨C, st⟩` at or below `x` is older than the read clock's slot: if it leaves
through a child `D` of the read frame, `C.slot < D.slot`, and every block of the read frame was
stamped at an event of the reader, so its slot is at most the clock's slot (`BlockSlots`,
`block_entry_inserted`, `clock_ge_of_event`); otherwise it is `x` itself, which is strictly
below the record (handled as before) or is the resolved record, whose block is older than the
selection's slot (`Confirmation.Candidate`), at most the clock's slot. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- A block of the read frame has slot at most the reader's clock slot. -/
theorem frame_block_slot_le_clock (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {D : Beacon (Fintype.card V)}
    (hD : D ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    D.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (Family.frame_header_retained r y k D hD)
  have hBS := blockSlots_iff.mp (blockSlots_atCut r y k) e he
  obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hk
  change 0 ≤ (Reads.atCut r y k).time at h0
  have hstamp : 0 ≤ e.2 ∧ e.2 ≤ (Reads.atCut r y k).time := by
    rcases block_entry_inserted r hv y k e he with he0 | ⟨j, hj, hjt, D', -, hacc⟩
    · change e ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at he0
      rw [List.mem_singleton.mp he0]
      exact ⟨le_rfl, h0⟩
    · obtain ⟨-, e', he', -⟩ := hacc
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he'
      obtain ⟨ev, hev, hn⟩ := eventLog_node hp
      have hle := clock_ge_of_event hv hev hn hj
      rw [← Family.evtTime_of hev] at hle
      rw [hjt]
      exact ⟨evtTime_nonneg hv j, hle⟩
  exact hBS.trans (ProtocolBlocks.slot_mono _ hstamp.1 hstamp.2)

/-- A resolved node of the read frame with an outgoing frame edge is older than the read
clock's slot. -/
private theorem resolved_split_slot_lt (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {C : Beacon (Fintype.card V)}
    (hC : C ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) {st : Status}
    (hst : st ≠ .pending) {w : Node}
    (hcw : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) ⟨C.root, st⟩ w)
    (hne : (⟨C.root, st⟩ : Node) ≠ w) :
    C.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  obtain ⟨-, hR, -, -⟩ := rawFrame_wellFormed r y k
  rcases Relation.ReflTransGen.cases_head hcw with h | ⟨u, hu, -⟩
  · exact absurd h hne
  obtain ⟨B, hB, hBr, ⟨hp, -, -⟩ | ⟨-, D, hD, -, hbind⟩⟩ := hu
  · exact absurd hp hst
  obtain rfl : B = C := hR hB hC hBr
  exact lt_of_lt_of_le hbind.2.1 (frame_block_slot_le_clock hv hk hD)

/-- A resolved record's honest block is older than its selection's slot. -/
private theorem record_resolved_slot_lt (hclean : CleanRun r) {y : V} {j₀ q s : Nat}
    {c : Node} (hy : HonestCut r y (j₀ + 1)) (hS : SlottedConfirmation r y j₀ q s c)
    (hres : c.status ≠ .pending) {C : Beacon (Fintype.card V)} (hC : C ∈ HonestBlocks r)
    (hCr : C.root = c.root) : C.slot < s := by
  have hv := hclean.1
  have hinj := honestBlocks_root_inj hclean
  have hjl : j₀ < r.2.events.length := hS.event_lt_length
  obtain ⟨e, he, ℓ, hc, h⟩ := slottedConfirmation_iff.mp hS
  -- the candidate's block, an erasure of an honest block
  obtain ⟨B, hBerase, hBr, hBs⟩ : ∃ B : Beacon (Fintype.card V), (∃ B₀ ∈ HonestBlocks r,
      B = eraseBlock B₀) ∧ B.root = c.root ∧ B.slot < s := by
    rcases h with ⟨q', hq', -, hqs, hsel⟩ | ⟨hs, U, -, hsel⟩
    · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
      have hqT : q' ∈ Reads.talliesAt r y j₀ :=
        (mem_talliesAt_iff hv).mpr ⟨q, e, he, by rw [tallyDelta_eq]; exact hq'⟩
      obtain ⟨B₀, hB₀, rfl⟩ := (tally_frame_retained r.2 hv y j₀ hjl q' hqT).2 hB
      exact ⟨_, ⟨B₀, store_subset_honestBlocks hv hy.1 hy.2 hB₀, rfl⟩, hBr,
        hqs ▸ hst.resolve_left hres⟩
    · unfold Confirmation.optimisticSelect at hsel
      dsimp only at hsel
      split at hsel
      · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
        rw [acCall_frame_eq_replay he hc] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        exact ⟨_, ⟨B₀, store_subset_honestBlocks hv hy.1 hy.2
          ((fgBeforeCall_tree_bounds y j₀ q).2 hB₀.1), rfl⟩, hBr, hs ▸ hst.resolve_left hres⟩
      · cases hsel
  obtain ⟨B₀, hB₀, rfl⟩ := hBerase
  obtain rfl : B₀ = C := hinj hB₀ hC (hBr.trans hCr.symm)
  exact hBs

/-- **`ReadFrameAt` on the Sleepy path.** -/
theorem readFrameAt_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y) : ReadFrameAt r := by
  rw [readFrameAt_iff]
  intro y i k hik hi hk j₀ q s hj₀ hS x Φ hF
  have hclean := hrun.1
  have hv := hclean.1
  have hnc := hclean.2
  have hci : HonestCut r y i := ⟨hi.1, hi.2.1⟩
  have hck : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hFk : ¬ RunExtends r x ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ := hF
  -- the read is rooted in the read frame
  obtain ⟨B, hB, hBr, -⟩ := readDomainAt_iff.mp (readDomainAt_of_sleepy hrun hfr hsafe)
    y i k hik hi hk hF
  have hxΦ : ∃ X ∈ Φ.tree, X.root = x.root := ⟨B, Goldilocks.Frame.viableTree_subset hB, hBr⟩
  refine ⟨hxΦ, fun C hC st hst hcx => ?_⟩
  by_cases heq : (⟨C.root, st⟩ : Node) = x
  swap
  · exact resolved_split_slot_lt hv hk.1 hC hst hcx heq
  -- the split is the read itself; the read is below the record
  have hFiHB := store_subset_honestBlocks hv hci.1 hci.2
    ((blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.2.2)
  obtain ⟨hfx, htip | hxc⟩ := confirmedReadAtCut_record_or_floor r y i
  · exact (hFk (floor_coverage_mono hclean hik hck (htip ▸ ⟨_, hFiHB, .refl⟩))).elim
  have hxcR : RunExtends r x (Reads.atCut r y i).node.ac.latestConfirmed :=
    runExtends_of_honestCut hv hci hxc
  by_cases hxc' : x = (Reads.atCut r y i).node.ac.latestConfirmed
  · -- the resolved record: its block is older than the selection's slot
    have hj1 : HonestCut r y (j₀ + 1) := honestCut_of_le hv (Nat.succ_le_of_lt hj₀) hci
    have hres : (Reads.atCut r y i).node.ac.latestConfirmed.status ≠ .pending := by
      rw [← hxc', ← heq]; exact hst
    have hCs := record_resolved_slot_lt hclean hj1 hS hres
      (store_subset_honestBlocks hv hck.1 hck.2 hC.1)
      (by rw [← hxc', ← heq])
    -- the selection's slot is at most the read clock's slot
    obtain ⟨e, he, -⟩ := slottedConfirmation_iff.mp hS
    obtain ⟨ev, hev, hn⟩ := eventLog_node he
    have hle := clock_ge_of_event hv hev hn (lt_of_lt_of_le hj₀ hik)
    rw [← Family.evtTime_of hev] at hle
    have hts := (slottedConfirmation_time hv hS).1
    obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hk.1
    change 0 ≤ (Reads.atCut r y k).time at h0
    have hsk := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0
      (s : Int)).mp (by change 4 * r.1.ΔAC * (s : Int) ≤ _; linarith)
    omega
  -- strictly below the record: the record's path leaves the read through a child
  have hcS : ∃ Y ∈ (Reads.atCut r y k).node.fg.tree,
      Y.root = (Reads.atCut r y i).node.ac.latestConfirmed.root := by
    have hxΦi : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y i).node).tree,
        X.root = x.root := root_of_extends ⟨_, (rawFrame_wellFormed r y i).2.2.1, rfl⟩ hfx
    obtain ⟨Y, hY, hYr⟩ := root_of_extends hxΦi hxc
    exact ⟨Y, Family.fg_blocks_mono hv y hik hY.1, hYr⟩
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hsubk : (Reads.atCut r y k).node.fg.tree ⊆ HonestBlocks r :=
    fun _ h => store_subset_honestBlocks hv hck.1 hck.2 h
  have hext : Extends Φ x (Reads.atCut r y i).node.ac.latestConfirmed :=
    extends_raw_of_erase (runExtends_to_frame_of_held hv hnc hreach hsubk hxΦ hcS hxcR)
  exact resolved_split_slot_lt hv hk.1 hC hst (heq ▸ hext) (by rw [heq]; exact hxc')

end Consensus.EpbsGoldilocks

end

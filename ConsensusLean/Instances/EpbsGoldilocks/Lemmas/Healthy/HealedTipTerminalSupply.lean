module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.HealedTipTerminal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordWriter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadProtection
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The terminal evidence of an earlier healed read tip

`HealedTipTerminal r B z` in every clean run, for every `B` and `z`. Let `x` be a reader's
non-floor confirmed tip at a ready cut `j`, and `X` a block of its store at a later ready cut `k`
with `x`'s root.

* `X` is not from a future slot: it was stamped into the reader's AC log at one of its events
  (`BlockSlots`, `block_entry_inserted`, `clock_ge_of_event`).
* A FULL or EMPTY `x` is strictly older than the read slot. Below the record, `x` leaves through
  a stored child of `X`, of a later slot and not from a future slot. At the record, the record's
  selection resolved `X` before its own slot (`Confirmation.Candidate`, as in
  `ReadFrameProof`), at most the read slot.
* A FULL `x` has `X`'s payload ready at `k`, so held in particular. Below the output head, `x`
  leaves through a stored child binding `X` FULL (`full_parent_ready`). At the output head, the
  head is in the walk's domain (`outputHead_full_in_domain`), whose FULL nodes are ready, and the
  pools only grow (`envelopes_persist`, `samples_mono`).

No healing hypothesis is used. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- A logged entry belongs to an event of its node. -/
private theorem eventLog_node' {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (h : (eventLog r y j)[p]? = some e) :
    ∃ ev, r.2.events[j]? = some ev ∧ ev.node = y := by
  unfold eventLog at h
  cases hev : r.2.events[j]? with
  | none => simp only [hev] at h; simp at h
  | some ev =>
    refine ⟨ev, rfl, ?_⟩
    cases ev with
    | tick v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | deliver v o t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | restart v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h

/-- **A block of a reader's store at a cut is not from a future slot at any later cut.** -/
theorem store_block_slot_le_clock (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat}
    (hjk : j ≤ k) (hk : k ≤ r.2.events.length) {E : Beacon (Fintype.card V)}
    (hE : E ∈ (Reads.atCut r y j).node.fg.tree) :
    E.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time := by
  obtain ⟨t, het⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y j)).1 E hE
  have hBS : E.slot ≤ (Family.params (Reads.atCut r y j)).slot t :=
    blockSlots_iff.mp (blockSlots_atCut r y j) _ het
  obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hk
  change 0 ≤ (Reads.atCut r y k).time at h0
  have hstamp : 0 ≤ t ∧ t ≤ (Reads.atCut r y k).time := by
    rcases block_entry_inserted r hv y j _ het with he0 | ⟨j', hj', hjt, D', -, hacc⟩
    · change (eraseBlock E, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
        (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at he0
      rw [(Prod.mk.inj (List.mem_singleton.mp he0)).2]
      exact ⟨le_rfl, h0⟩
    · obtain ⟨-, e', he', -⟩ := hacc
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he'
      obtain ⟨ev, hev, hn⟩ := eventLog_node' hp
      have hle := clock_ge_of_event hv hev hn (lt_of_lt_of_le hj' hjk)
      rw [← Family.evtTime_of hev] at hle
      change t = evtTime r j' at hjt
      rw [hjt]
      exact ⟨evtTime_nonneg hv j', hle⟩
  exact hBS.trans (ProtocolBlocks.slot_mono _ hstamp.1 hstamp.2)

/-- A FULL or EMPTY node with a further frame edge leaves through a stored child binding it. -/
private theorem terminal_child {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {C : Beacon n} (hC : C ∈ Φ.tree)
    {st : Status} (hst : st ≠ .pending) {w : Node} (h : Extends Φ ⟨C.root, st⟩ w)
    (hne : (⟨C.root, st⟩ : Node) ≠ w) : ∃ E ∈ Φ.tree, ChildBinds C E st := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨u, hu, -⟩
  · exact absurd h hne
  obtain ⟨B, hB, hBr, ⟨hp, -, -⟩ | ⟨-, E, hE, -, hbind⟩⟩ := hu
  · exact absurd hp hst
  obtain rfl : B = C := hRoot hB hC hBr
  exact ⟨E, hE, hbind⟩

/-- A resolved record's block, stored at a later cut, is older than its selection's slot. -/
private theorem record_resolved_slot_lt (hclean : CleanRun r) {y : V} {j₀ q s : Nat}
    {c : Node} (hS : SlottedConfirmation r y j₀ q s c)
    (hres : c.status ≠ .pending) {m : Nat} (hm : j₀ + 1 ≤ m)
    {C : Beacon (Fintype.card V)} (hC : C ∈ (Reads.atCut r y m).node.fg.tree)
    (hCr : C.root = c.root) : C.slot < s := by
  have hv := hclean.1
  have hrm := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y m)).1
  have hinj := (Goldilocks.Store.accepted_tree _ _ _ _ hrm).2.1.1
  have hjl : j₀ < r.2.events.length := hS.event_lt_length
  obtain ⟨e, he, ℓ, hc, h⟩ := slottedConfirmation_iff.mp hS
  obtain ⟨B, hBerase, hBr, hBs⟩ : ∃ B : Beacon (Fintype.card V),
      (∃ B₀ ∈ (Reads.atCut r y (j₀ + 1)).node.fg.tree, B = eraseBlock B₀) ∧ B.root = c.root ∧
        B.slot < s := by
    rcases h with ⟨q', hq', -, hqs, hsel⟩ | ⟨hs, U, -, hsel⟩
    · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
      have hqT : q' ∈ Reads.talliesAt r y j₀ :=
        (mem_talliesAt_iff hv).mpr ⟨q, e, he, by rw [tallyDelta_eq]; exact hq'⟩
      obtain ⟨B₀, hB₀, rfl⟩ := (tally_frame_retained r.2 hv y j₀ hjl q' hqT).2 hB
      exact ⟨_, ⟨B₀, hB₀, rfl⟩, hBr,
        hqs ▸ hst.resolve_left hres⟩
    · unfold Confirmation.optimisticSelect at hsel
      dsimp only at hsel
      split at hsel
      · obtain ⟨B, hB, -, hBr, hst⟩ := (Confirmation.deepest_spec hsel).1.1
        rw [acCall_frame_eq_replay he hc] at hB
        obtain ⟨B₀, hB₀, rfl⟩ := hB
        exact ⟨_, ⟨B₀, (fgBeforeCall_tree_bounds y j₀ q).2 hB₀.1, rfl⟩, hBr,
          hs ▸ hst.resolve_left hres⟩
      · cases hsel
  obtain ⟨B₀, hB₀, rfl⟩ := hBerase
  obtain rfl : B₀ = C := hinj (Family.fg_blocks_mono hv y hm hB₀) hC (hBr.trans hCr.symm)
  exact hBs

/-- A non-floor confirmed tip is rooted in its frame and below the output head. -/
private theorem confirmed_tip_below_head (y : V) (j : Nat)
    (hne : confirmedReadAtCut r y j ≠ ⟨(Reads.atCut r y j).node.fg.F.root, .pending⟩) :
    let Φ := Goldilocks.Node.frame (Reads.atCut r y j).node
    let c := confirmedReadAtCut r y j
    (∃ B ∈ Φ.tree, B.root = c.root) ∧ Extends Φ c (headReadAtCut r y j) := by
  intro Φ c
  obtain ⟨hr, -, -, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y j)
  have hF : Φ.F ∈ Φ.tree := ⟨(Goldilocks.Store.cache_invariants _ _ _ _ hr).1, .refl⟩
  change (∃ B ∈ Φ.tree, B.root = c.root) ∧ Extends Φ c (headReadAtCut r y j)
  change confirmedReadAtCut r y j ≠ ⟨Φ.F.root, .pending⟩ at hne
  simp only [c, confirmedReadAtCut, AC.refinedTip, Confirmation.deepest] at hne ⊢
  split
  · rename_i hex
    have h := hex.choose_spec.1
    refine ⟨?_, h.2.2⟩
    rcases h.1.cases_tail with he | ⟨_, _, B, hB, _, hs | ⟨_, C, hC, hCr, _⟩⟩
    · exact ⟨Φ.F, hF, congrArg Node.root he.symm⟩
    · exact ⟨B, hB, hs.2.1.symm⟩
    · exact ⟨C, hC, hCr⟩
  · rename_i hn
    simp only [hn] at hne
    exact (hne rfl).elim

/-- **The terminal evidence of an earlier healed read tip holds in every clean run.** -/
theorem healedTipTerminal_of_clean (hclean : CleanRun r) (B : Beacon (Fintype.card V))
    (z : Time) : HealedTipTerminal r B z := by
  rw [healedTipTerminal_iff]
  intro y j k hjk _ _ hj hk hne L sp Φ x X hX hXr
  have hv := hclean.1
  have hkl : k ≤ r.2.events.length := hk.1
  have hjH : HonestCut r y j := ⟨hj.1, hj.2.1⟩
  have hkH : HonestCut r y k := ⟨hk.1, hk.2.1⟩
  have hrk := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
  have hinjk := (Goldilocks.Store.accepted_tree _ _ _ _ hrk).2.1.1
  obtain ⟨-, hRootj, -, -⟩ := rawFrame_wellFormed r y j
  -- the tip's block at `j` is `X`
  obtain ⟨⟨X', hX'Φ, hX'r⟩, hxH⟩ := confirmed_tip_below_head (r := r) y j hne
  obtain rfl : X' = X :=
    hinjk (Family.fg_blocks_mono hv y hjk hX'Φ.1) hX (hX'r.trans hXr.symm)
  have hxe : (⟨X'.root, x.status⟩ : Node) = x := by rw [hX'r]
  refine ⟨store_block_slot_le_clock hv le_rfl hkl hX, ?_⟩
  -- a FULL tip has `X`'s payload ready at `k`
  have hready : x.status = .full →
      ReadyPayload X' L.node.ac.holds L.node.ac.sampled id := by
    intro hfull
    by_cases hH : x = headReadAtCut r y j
    · have hdom := outputHead_full_in_domain _ _ _ _ (hH ▸ hfull)
      obtain ⟨B', hB', hB'r, hst⟩ := hdom
      have hB'X : B' = X' := hRootj (Goldilocks.Frame.viableTree_subset hB') hX'Φ
        (hB'r.trans ((congrArg Node.root hH).symm.trans hX'r.symm))
      subst hB'X
      have hfH : (headReadAtCut r y j).status = .full := hH ▸ hfull
      have hRj : ReadyPayload B' (Reads.atCut r y j).node.ac.holds
          (Reads.atCut r y j).node.ac.sampled id := by
        rcases hst with hp | ⟨hf, -⟩
        · exact absurd (hp.symm.trans hfH) (by decide)
        · exact hf hfH
      exact readyPayload_mono hRj (envelopes_persist hv y hjk hkl)
        (fun o ho => samples_mono r.2 y hjk ho)
    · have hpath : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
          ⟨X'.root, .full⟩ (headReadAtCut r y j) := by
        rw [← hfull, hxe]; exact hxH
      have hne' : (⟨X'.root, .full⟩ : Node) ≠ headReadAtCut r y j := by
        rw [← hfull, hxe]; exact hH
      obtain ⟨E, hE, hbind⟩ := terminal_child hRootj hX'Φ (by decide) hpath hne'
      exact full_parent_ready hv hkl (Family.fg_blocks_mono hv y hjk hE.1) hbind.1 hX hbind.2.2
  refine ⟨fun hp => ⟨?_, fun _ hfull => ?_⟩, fun hfull _ => hready hfull⟩
  · -- a terminal tip is older than the read slot
    obtain ⟨-, htip | hxc⟩ := confirmedReadAtCut_record_or_floor r y j
    · exact (hne htip).elim
    by_cases hrec : x = (Reads.atCut r y j).node.ac.latestConfirmed
    · rcases Compat.latestConfirmed_writer r hv y j with hgen | ⟨a, ha, p, e, he, ℓ, hc, hw⟩
      · exact (hp (by rw [hrec, hgen])).elim
      have hevent : ConfirmedEvent r y a p (Reads.atCut r y j).node.ac.latestConfirmed := by
        refine ⟨e, he, ℓ, hc, ?_⟩
        rcases (Compat.recordWrite_iff.mp hw).2 with ⟨U, hU, hsel, -⟩ | ⟨q, hq, hk, -, hsel, -, -⟩
        · exact Or.inr ⟨U, hU, hsel⟩
        · exact Or.inl ⟨q, hq, hk, hsel⟩
      obtain ⟨m, hS⟩ := confirmedEvent_iff_exists_slot.mp hevent
      have hres : (Reads.atCut r y j).node.ac.latestConfirmed.status ≠ .pending := by
        rw [← hrec]; exact hp
      have hXs := record_resolved_slot_lt hclean hS hres
        (Nat.succ_le_of_lt (lt_of_lt_of_le ha hjk)) hX (by rw [hXr, hrec])
      obtain ⟨ev, hev, hn⟩ := eventLog_node' he
      have hle := clock_ge_of_event hv hev hn (lt_of_lt_of_le ha hjk)
      rw [← Family.evtTime_of hev] at hle
      have hts := (slottedConfirmation_time hv hS).1
      obtain ⟨-, h0, -, -, -⟩ := Family.key_time_queuedHeads r hv y hkl
      change 0 ≤ (Reads.atCut r y k).time at h0
      have hsk := (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y k)) h0
        (m : Int)).mp (by change 4 * r.1.ΔAC * (m : Int) ≤ _; linarith)
      change X'.slot < (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time
      omega
    · have hpath : Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
          ⟨X'.root, x.status⟩ (Reads.atCut r y j).node.ac.latestConfirmed := by
        rw [hxe]; exact hxc
      have hne' : (⟨X'.root, x.status⟩ : Node) ≠ (Reads.atCut r y j).node.ac.latestConfirmed := by
        rw [hxe]; exact hrec
      obtain ⟨E, hE, hbind⟩ := terminal_child hRootj hX'Φ hp hpath hne'
      exact lt_of_lt_of_le hbind.2.1 (store_block_slot_le_clock hv hjk hkl hE.1)
  · obtain ⟨P, hP, hb, -⟩ := hready hfull
    exact ⟨P, hP, hb⟩

end Consensus.EpbsGoldilocks

end

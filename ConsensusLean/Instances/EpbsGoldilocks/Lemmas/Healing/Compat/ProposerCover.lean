module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockSlots
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Settlement
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockWrite
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.PoolSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.RunFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ProposerWalk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Carry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Lemmas.Model.Laws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Receipts of a previous-slot read at an honest proposal

The receipts behind the proposer-walk cover of NextSlotFastCarry: a block accepted, or an envelope
admitted, by an honest node before `ts(s) + 2Δ`, after the GST, is held by the proposer of slot
`s + 1` before `ts(s) + 3Δ` and kept in the proposal's read state (`proposalRead_block_entry`,
`proposalRead_envelope`). With `optimistic_tally_receipts` this resolves an optimistic writer's
supporters in the proposer's view. -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The proposal's read state keeps the cut's AC block entries and envelope receipts**: the read
state is the slot-start tick duty on the clocked state (`dutyStep_tick_receipts`). -/
theorem proposalRead_receipts (hv : (epbsSystem ep V).Valid r) (v : V) (i : Nat) {t : Time}
    (ht : 0 ≤ t) :
    (∀ x ∈ (Reads.atCut r v i).node.ac.blocks,
        x ∈ (proposalRead ep r i v t).node.ac.blocks) ∧
      ∀ x ∈ (Reads.atCut r v i).node.ac.envelopes,
        x ∈ (proposalRead ep r i v t).node.ac.envelopes :=
  Family.dutyStep_tick_receipts r.2 ht v
    ⟨(Model.protoOf (epbsFamily ep) r.1).clock (r.2.stateBefore i v).st t
      (Model.mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩ (blocks_erased hv v i)

/-- The proposal's timing at the read: its event is the slot start of `s + 1`, after every relay
deadline `max τ g + Δ` with `τ` and `g` before `ts(s) + 2Δ`, given the proposer's restarts by
`ts(s)`. -/
private theorem proposal_deadline {i s : Nat}
    {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1) {τ g : Time}
    (hτ : max τ g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s) :
    deadline r (r.2.key C.proposer) i (max τ g) r.1.ΔAC < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
      evtTime r i = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hti : evtTime r i = 4 * r.1.ΔAC * C.slot := Proposed.evtTime_eq_slotStart hC
  have hd := deadline_le (r := r) (y := r.2.key C.proposer) (k := i) (τ := max τ g)
    (δ := r.1.ΔAC) hrs
  have hm : max (max τ g) (4 * r.1.ΔAC * s) < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hτ (by linarith)
  refine ⟨by linarith, ?_⟩
  rw [hti, hs]
  push_cast
  ring

/-- **A block accepted early by an honest node is stored by the proposer before the proposal.**
Let an honest `w` (honest at the cut `i'` after its acceptance) accept `B` at an event `e < i'`
before `ts(s) + 2Δ`, with the GST by `ts(s)`. At the proposal `C` of slot `s + 1` (event `i`, a
call of its proposer, honest then and within the service horizon, its restarts by `ts(s)`), with
`B` above the proposer's finalized block in the honest tree, the proposer accepted `B` at an event
before `i`, before `ts(s) + 3Δ`, so its store at cut `i` holds `B` (`NetService.block`). -/
theorem proposer_stores_early_block (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {w : V} {i' e : Nat} {B : Beacon (Fintype.card V)}
    (hi' : i' ≤ r.2.events.length) (hw : r.2.point.HonestAt w (r.2.cutTime i'))
    (he : e < i') (hB : AcceptAt r w e B)
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hF : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B) :
    ∃ k < i, evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ∧
      B ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hwe : r.2.point.HonestAt w (evtTime r e) :=
    fun hf => hw (r.2.point.faultyAt_mono (hmono (e + 1) i' he hi') hf)
  have hτ : max (evtTime r e) g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hearly (by linarith)
  obtain ⟨hdl, hti⟩ := proposal_deadline hC hs hτ hrs
  obtain ⟨k, hki, hk, hkt⟩ := hnet.block w e B hwe (Or.inl hB) _ i hy hcall hz
    (by rw [hti]; linarith) hF
  have hkt' : evtTime r k < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    lt_of_lt_of_le hkt ((deadline_mono hv hki _ _).trans hdl.le)
  have hki' : k < i := by
    rcases Nat.lt_or_eq_of_le hki with h | rfl
    · exact h
    · rw [hti] at hkt'; linarith
  exact ⟨k, hki', hkt', held_atCut_mono _ hki' (accepted_mem_post hk)⟩

/-- **An envelope admitted early by an honest node reaches the proposal's read state** (the
network relay, `envelope_held_before_of_max`), received before `ts(s) + 3Δ`. -/
theorem proposalRead_envelope (hv : (epbsSystem ep V).Valid r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {w : V} {e : Nat} {P : Envelope (Fintype.card V)}
    (hwe : r.2.point.HonestAt w (evtTime r e)) (hP : SendOrAdmitAt r w e (.envelope P))
    (hearly : evtTime r e < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) :
    ∃ u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC, (P, u) ∈
      (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.envelopes := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hτ : max (evtTime r e) g < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
    max_lt hearly (by linarith)
  obtain ⟨hdl, hti⟩ := proposal_deadline hC hs hτ hrs
  obtain ⟨u, hu, hP'⟩ := envelope_held_before_of_max hv hnet hwe hP hy hcall hz
    (T := 4 * r.1.ΔAC * s + 3 * r.1.ΔAC) hdl.le (by rw [hti]; linarith)
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  exact ⟨u, hu, (proposalRead_receipts hv _ i ht0).2 _ hP'⟩

private theorem atCut_zero_blocks (w y : V) :
    (Reads.atCut r w 0).node.ac.blocks = (Reads.atCut r y 0).node.ac.blocks := rfl

/-- **The proposal's read state holds a block of each early honest AC entry.** An AC block entry
of an honest `v₁` at a cut `j₁ + 1` before `ts(s) + 2Δ` names a block `D` the proposal's read
store holds above its finalized block, with an AC entry of `D`'s erasure in the read state: the
genesis entry is everyone's, and any other entry was an acceptance relayed by the network
(`proposalRead_block_entry`). -/
theorem proposalRead_entry_block (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {v₁ : V} {j₁ : Nat} (hj₁ : j₁ < r.2.events.length)
    (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    (hearly : evtTime r j₁ < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    {e : Beacon (Fintype.card V) × Time} (he : e ∈ (Reads.atCut r v₁ (j₁ + 1)).node.ac.blocks)
    (hF : ∀ D ∈ HonestBlocks r, D.root = e.1.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    ∃ D ∈ L.node.fg.tree, L.node.fg.Anc L.node.fg.F D ∧ D.root = e.1.root ∧
      D ∈ HonestBlocks r ∧ ∃ u, (eraseBlock D, u) ∈ L.node.ac.blocks := by
  intro L
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have ht0 : (0 : Time) ≤ 4 * r.1.ΔAC * C.slot := by positivity
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hsubY := store_subset_honestBlocks hv hil.le hyi
  have hcoh := heldBlocks_coherent hv hnc
  -- the block the proposer stores, from an AC entry of its own
  have fin : ∀ u, (e.1, u) ∈ (Reads.atCut r y i).node.ac.blocks → ∃ D ∈ L.node.fg.tree,
      L.node.fg.Anc L.node.fg.F D ∧ D.root = e.1.root ∧ D ∈ HonestBlocks r ∧
        ∃ u, (eraseBlock D, u) ∈ L.node.ac.blocks := by
    intro u hu
    obtain ⟨D, hD, hDe⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).2.1 _ _ hu
    have hDr : D.root = e.1.root := by rw [← hDe]; rfl
    have hDH := hsubY hD
    have hFD := store_anc_of_held_anc hcoh ((hF D hDH hDr).mono honestBlocks_subset_held) hD
    obtain ⟨u', hu'⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).1 D hD
    refine ⟨D, hfg ▸ hD, ?_, hDr, hDH, u', (proposalRead_receipts hv y i ht0).1 _ hu'⟩
    rw [hfg]; exact hFD
  rcases block_entry_inserted r hv v₁ (j₁ + 1) e he with h0 | ⟨k, hk, -, D, hDe, hacc⟩
  · -- the genesis entry is in every node's initial AC state
    rw [atCut_zero_blocks v₁ y] at h0
    exact fin e.2 (blocks_persist hv y (Nat.zero_le i) h0)
  · have hDH : D ∈ HonestBlocks r :=
      store_subset_honestBlocks hv (by omega) (fun hf => hh₁ (r.2.point.faultyAt_mono
        (hmono (k + 1) (j₁ + 1) (by omega) (by change j₁ + 1 ≤ r.2.events.length; omega)) hf))
        (accepted_mem_post hacc)
    have hDr : D.root = e.1.root := by rw [← hDe]; rfl
    have hek : evtTime r k < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      lt_of_le_of_lt (evtTime_le_evtTime hv (by omega) hj₁) hearly
    obtain ⟨-, -, -, hDi⟩ := proposer_stores_early_block hv hnet hC hs hy hcall hz hrs hg
      (by omega) hh₁ hk hacc hek (hF D hDH hDr)
    obtain ⟨u, hu⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y i)).1 D hDi
    have hFD := store_anc_of_held_anc hcoh ((hF D hDH hDr).mono honestBlocks_subset_held) hDi
    refine ⟨D, hfg ▸ hDi, ?_, hDr, hDH, u, (proposalRead_receipts hv y i ht0).1 _ hu⟩
    rw [hfg]; exact hFD

/-- **An optimistic writer's supporter resolves in the proposal's read state.** Let `q` be an
optimistic tally of slot `s` recorded by `v₁` at event `j₁`, `v₁` honest after it, and `b` a
ballot `q` supports. With the GST by `ts(s)`, at the proposal `C` of slot `s + 1` (its proposer
honest and calling at the proposal event within the service horizon, its restarts by `ts(s)`),
and every honest block of `b`'s target root above the proposer's finalized block, `b`'s stamp in
the proposer's erased read frame is finite: its target block, and for a FULL target an envelope
binding it, reached the proposer (`optimistic_tally_receipts`, `proposalRead_entry_block`,
`proposalRead_envelope`). -/
theorem supporter_resolved_at_proposal (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v₁ j₁) (hk : q.kind = .optimistic) (hqs : q.slot = s)
    (hj₁ : j₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    {b : HeadVote (Fintype.card V)} (hb : b ∈ q.heads.support)
    (hF : ∀ D ∈ HonestBlocks r, D.root = b.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    (eraseState L.node.ac).headStamp (eraseFrame (Goldilocks.Node.frame L.node)) b < ⊤ ∧
      ∃ Y ∈ (Goldilocks.Node.frame L.node).tree, Y.root = b.target.root ∧ Y.slot ≤ b.slot := by
  intro L
  classical
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  -- the read is before `ts(s) + 2Δ`
  obtain ⟨-, hlt, -⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq hk)
  have hqt : q.time = evtTime r j₁ := (tally_frame_retained r.2 hv v₁ j₁ hj₁ q hq).1
  have hearly : evtTime r j₁ < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    rw [← hqt, ← hqs]; exact hlt
  obtain ⟨⟨B₁, hB₁, hB₁r, hB₁s, hB₁p⟩, ⟨Bx, ux, hx, hBxr⟩, hfull⟩ :=
    (optReceipts_iff _ _ _).mp (optimistic_tally_receipts r hv hq) hk b hb
  -- the target block, stored by the proposer above its finalized block
  have hentry : ∃ e ∈ (Reads.atCut r v₁ (j₁ + 1)).node.ac.blocks, e.1.root = b.target.root := by
    rcases hx with hx | hx
    · exact ⟨_, hx, hBxr⟩
    · exact ⟨_, hx, hBxr⟩
  obtain ⟨e, he, her⟩ := hentry
  obtain ⟨D, hDL, hFD, hDr, hDH, u, hu⟩ := proposalRead_entry_block hv hnc hnet hC hs hy hcall hz
    hrs hg hj₁ hh₁ hearly he (fun D hD hDr => hF D hD (hDr.trans her))
  rw [her] at hDr
  -- the writer's frame block of the target is `D` up to erasure
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨X, hX, rfl⟩ := (tally_frame_retained r.2 hv v₁ j₁ hj₁ q hq).2 hB₁
  have hXD : X = D := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hX⟩)
    (honestBlocks_subset_held hDH) (hB₁r.trans hDr.symm)
  subst hXD
  have hblk : State.stamp (eraseState L.node.ac).blocks (fun B => B.root = b.target.root) < ⊤ :=
    lt_of_lt_of_le (stamp_lt_of_entry (d := u + 1) (e := (eraseBlock (eraseBlock X), u))
      (List.mem_map.mpr ⟨_, hu, rfl⟩) hDr (by linarith)) le_top
  refine ⟨?_, X, ⟨hDL, hFD⟩, hDr, hB₁s⟩
  unfold State.headStamp
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨eraseBlock X, ⟨X, ⟨hDL, hFD⟩, rfl⟩, hDr, hB₁s, hB₁p⟩)]
  unfold State.targetStamp
  dsimp only
  split
  · rename_i hfs
    obtain ⟨E, uE, hE, Bf, w, hBf, hBfr, hEB⟩ := hfull hfs
    obtain ⟨jE, hjE, hsE⟩ := envelope_admitted hv v₁ ⟨uE, hE⟩
    have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
    have hjEh : r.2.point.HonestAt v₁ (evtTime r jE) := fun hf => hh₁
      (r.2.point.faultyAt_mono (hmono (jE + 1) (j₁ + 1) (by omega)
        (by change j₁ + 1 ≤ r.2.events.length; omega)) hf)
    have hjEt : evtTime r jE < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC :=
      lt_of_le_of_lt (evtTime_le_evtTime hv (by omega) hj₁) hearly
    obtain ⟨uE', -, hE'⟩ := proposalRead_envelope hv hnet hC hs hy hcall hz hrs hg hjEh hsE hjEt
    -- `E` binds the stored block: the writer's entry is `X` up to erasure
    have hEX : E.Binds (eraseBlock (eraseBlock X)) id := by
      obtain ⟨D', hD', hD'e⟩ : ∃ D' ∈ (Reads.atCut r v₁ (j₁ + 1)).node.fg.tree,
          eraseBlock D' = eraseBlock Bf := by
        rcases hBf with hBf | hBf
        · obtain ⟨D', hD', h⟩ := (blockCorrespondence_iff.mp
            (blockCorrespondence_atCut r v₁ (j₁ + 1))).2.1 _ _ hBf
          exact ⟨D', hD', by rw [h, blocks_erased hv v₁ (j₁ + 1) _ hBf]⟩
        · obtain ⟨D', hD', h⟩ := (blockCorrespondence_iff.mp
            (blockCorrespondence_atCut r v₁ (j₁ + 1))).2.1 _ _ hBf
          exact ⟨D', hD', h⟩
      have hD'r : D'.root = X.root := by
        have := congrArg Goldilocks.Block.root hD'e
        exact this.trans (hBfr.trans hDr.symm)
      have hD'X : D' = X := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨_, _, hD'⟩)
        (honestBlocks_subset_held hDH) hD'r
      subst hD'X
      have : eraseBlock (eraseBlock D') = eraseBlock Bf := (eraseBlock_idem D').trans hD'e
      rw [this]
      exact hEB
    exact max_lt hblk (lt_of_lt_of_le (stamp_lt_of_entry (d := uE' + 1) (e := (E, uE'))
      hE' ⟨eraseBlock (eraseBlock X), u, List.mem_map.mpr ⟨_, hu, rfl⟩, hDr, hEX⟩
      (by linarith)) le_top)
  · exact hblk

/-- **The proposal's read pool lies inside the pool after its event**: the rest of the tick
keeps the HEAD pool (`tick_rest_heads`). -/
theorem proposalRead_heads_sub_next (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat}
    {t : Time} (he : r.2.events[i]? = some (.tick y t)) :
    ∀ x ∈ (proposalRead ep r i y t).node.ac.heads, x ∈ (Reads.atCut r y (i + 1)).node.ac.heads := by
  have hmem : Model.Event.tick y t ∈ r.2.events := List.mem_of_getElem? he
  have hw := hv.tick_awake _ _ hmem
  have ht : 0 ≤ t := (hv.in_horizon _ hmem).1
  intro x hx
  unfold Reads.atCut
  rw [r.2.stateBefore_succ he]
  simp only [Model.Run.step]
  rw [Function.update_self]
  exact Family.tick_rest_heads r.2 ht y _ hw x hx

/-- A pool entry of a slot is held in that slot's full view. -/
theorem mem_headView_top_held {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} {u : Time} (hu : (a, u) ∈ A.heads) (hs : a.slot = s) :
    a ∈ (A.headView Φ s ⊤).held := by
  classical
  unfold State.headView Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨(a, u), ⟨hu, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u)⟩, rfl⟩

open Classical in
/-- **An optimistic writer's quorum covers its selection in the proposer's view.** Let `q` be an
optimistic tally of slot `s`, pooled, recorded by `v₁` at event `j₁`, `v₁` honest after it,
confirming `x'`, and `x` a node below `x'` in the honest tree rooted in the proposer's read frame.
At the proposal `C` of slot `s + 1` (proposer honest and calling at the proposal event within the
service horizon, restarts by `ts(s)`, GST by `ts(s)`), with the honest blocks of every supported
target above the proposer's finalized block, the proposal's read pool inside the pool after the
event (`hnext`), honest signers emitting once and fewer than half of the slot-`s` seats faulty,
the writer's quorum `S` covers `x` in the proposer's full slot-`s` view (`views … true`): every
signer of `S` equivocates there or holds a resolved ballot at or above `x`, and fewer
participants are outside `S` or equivocating than `S` has members (`cover_count`). These are the
`hS` and `hCount` of `AC.walk_proposer_cover`. -/
theorem proposer_quorum_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hq : q ∈ Reads.talliesAt r v₁ j₁) (hk : q.kind = .optimistic) (hqs : q.slot = s)
    (hj₁ : j₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    (hp : ReadPooled r v₁ j₁ q) (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x')
    {x : Node} (hxx' : RunExtends r x x')
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame
      (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node).tree,
        X.root = x.root)
    (hF : ∀ b ∈ optimisticSupporters q x', ∀ D ∈ HonestBlocks r, D.root = b.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D)
    (hnext : ∀ e ∈ (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac.heads,
      e ∈ (Reads.atCut r (r.2.key C.proposer) (i + 1)).node.ac.heads) :
    let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
    let sp := Family.params L
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    let W : Declaration (Fintype.card V) Node := AC.views sp A Φ (4 * r.1.ΔAC * C.slot) true
    let S := (optimisticSupporters q x').image Ballot.signer
    (∀ k ∈ S, k ∈ W.participants ∧
      (1 < (W.held.filter fun (v : HeadVote (Fintype.card V)) => v.signer = k).card ∨
        ∃ a ∈ W.held, a.signer = k ∧ a ∈ W.support ∧ Extends Φ x a.target)) ∧
    (W.participants.filter fun k => k ∉ S ∨
      1 < (W.held.filter fun (v : HeadVote (Fintype.card V)) => v.signer = k).card).card <
        S.card := by
  intro L sp A Φ W S
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  -- the proposer's full view is the pool's slot-`s` read to `⊤`
  have hslot : sp.slot (4 * r.1.ΔAC * C.slot) = s + 1 := by
    rw [← hs]; exact slot_at_start r L C.slot
  have hW : W = A.headView Φ s ⊤ := by
    change AC.views sp A Φ (4 * r.1.ΔAC * C.slot) true = _
    unfold AC.views
    rw [hslot]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    try rfl
  have memHeld : ∀ a : HeadVote (Fintype.card V), a ∈ W.held ↔
      a.slot = s ∧ ∃ u, (a, u) ∈ L.node.ac.heads := by
    intro a
    rw [hW]
    constructor
    · intro h
      obtain ⟨u, hu, hsl⟩ := AC.mem_headView_held h
      exact ⟨hsl, u, hu⟩
    · rintro ⟨hsl, u, hm⟩
      exact mem_headView_top_held hm hsl
  have memSupp : ∀ a : HeadVote (Fintype.card V), a ∈ W.held → A.headStamp Φ a < ⊤ →
      a ∈ W.support := by
    intro a ha hst
    rw [hW] at ha ⊢
    obtain ⟨u, hu, hsl⟩ := AC.mem_headView_held ha
    exact mem_headView_top_support.mpr ⟨⟨u, hu, hsl⟩, hst⟩
  -- seats, quorum and faulty seats
  set seats := r.2.sel (.c1 s)
  set F := seats.filter fun k => ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon
  have hcard := hv.selValid (.c1 s)
  change seats.card = min ep.headSeats (Fintype.card V) at hcard
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  have hSseats : S ⊆ seats := by
    intro k hk'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
    have := hp.seated hv b (Finset.mem_union_right _ (hQs b hb).1)
    rw [hqs] at this
    exact this
  have hyi1 : r.2.point.HonestAt y (r.2.cutTime (i + 1)) := hy
  -- a pooled ballot of the read state is a pooled ballot after the event, seated
  have seated : ∀ a ∈ W.held, a.signer ∈ seats := by
    intro a ha
    obtain ⟨hsl, u, hu⟩ := (memHeld a).mp ha
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))).2 _ (hnext _ hu)
    rw [hsl] at this
    exact this
  -- the writer's read is early
  have hqt : q.time = evtTime r j₁ := (tally_frame_retained r.2 hv v₁ j₁ hj₁ q hq).1
  obtain ⟨-, hlt, hpool⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq hk)
  have hearly : evtTime r j₁ < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    rw [← hqt, ← hqs]; exact hlt
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hsubL : L.node.fg.tree ⊆ HonestBlocks r := by
    rw [hfg]; exact store_subset_honestBlocks hv hil.le hyi
  have hrL : L.node.fg.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  refine ⟨fun k hkS => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hkS
    obtain ⟨hbs, hbx', -⟩ := mem_optimisticSupporters.mp hb
    obtain ⟨u, hu, hbsl⟩ := hpool b hbs
    obtain ⟨e, he, hse, het⟩ := pool_head_admitted hv hu
    have hbslot : b.slot = s := hbsl.trans hqs
    have hxe : r.2.point.HonestAt v₁ (evtTime r e) := fun hf => hh₁
      (r.2.point.faultyAt_mono (hmono (e + 1) (j₁ + 1) (by omega)
        (by change j₁ + 1 ≤ r.2.events.length; omega)) hf)
    have het' : evtTime r e < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC := by
      rw [hbslot]; exact lt_of_le_of_lt (evtTime_le_evtTime hv (by omega) hj₁) hearly
    have hτ : max (evtTime r e) g < 4 * r.1.ΔAC * b.slot + 2 * r.1.ΔAC :=
      max_lt het' (by rw [hbslot]; linarith)
    rcases proposalRead_head_held hv hnet hC hy hcall hz (by rw [hbslot, hs]) (hbslot ▸ hrs) hxe
      hse hτ with ⟨u', -, hu'⟩ | ⟨a₁, a₂, h12, -, -, h1s, h2s, h1l, h2l, ⟨u₁, -, hu₁⟩, u₂, -, hu₂⟩
    · have hbH : b ∈ W.held := (memHeld b).mpr ⟨hbslot, u', hu'⟩
      obtain ⟨hstamp, Y, hY, hYr, -⟩ := supporter_resolved_at_proposal hv hnc hnet hC hs hy hcall
        hz hrs hg hq hk hqs hj₁ hh₁ hbs (hF b hb)
      refine ⟨Finset.mem_image.mpr ⟨b, hbH, rfl⟩, Or.inr ⟨b, hbH, rfl, memSupp b hbH hstamp, ?_⟩⟩
      exact runExtends_to_frame (L := L) hv hnc hrL hsubL hxΦ ⟨Y, hY, hYr⟩
        (runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hbx'))
    · have h1H : a₁ ∈ W.held := (memHeld a₁).mpr ⟨h1l.trans hbslot, u₁, hu₁⟩
      have h2H : a₂ ∈ W.held := (memHeld a₂).mpr ⟨h2l.trans hbslot, u₂, hu₂⟩
      refine ⟨Finset.mem_image.mpr ⟨a₁, h1H, h1s⟩, Or.inl ?_⟩
      exact Finset.one_lt_card.mpr ⟨a₁, Finset.mem_filter.mpr ⟨h1H, h1s⟩, a₂,
        Finset.mem_filter.mpr ⟨h2H, h2s⟩, h12⟩
  · have hPart : W.participants ⊆ seats := by
      intro k hk'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk'
      exact seated a ha
    have hQc : 3 * seats.card ≤ 4 * S.card := by rw [hcard, min_comm]; exact hQq
    have hFc : 2 * F.card < seats.card := by rw [hcard, min_comm]; exact hHalf
    have hEq : ∀ k ∈ S,
        1 < (W.held.filter fun (v : HeadVote (Fintype.card V)) => v.signer = k).card →
        k ∈ F := by
      intro k hkS hk2
      refine Finset.mem_filter.mpr ⟨hSseats hkS, fun hkh => ?_⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Finset.one_lt_card.mp hk2
      obtain ⟨h1H, h1s⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨h2H, h2s⟩ := Finset.mem_filter.mp ha₂
      obtain ⟨h1l, u₁, hu₁⟩ := (memHeld a₁).mp h1H
      obtain ⟨h2l, u₂, hu₂⟩ := (memHeld a₂).mp h2H
      have hτ : r.2.cutTime (i + 1) ≤ r.2.horizon := by
        have hv' : r.2.ExecutionValid := hv
        simp only [Model.Run.cutTime, List.getElem?_eq_getElem hil]
        exact (hv'.in_horizon _ (List.getElem_mem hil)).2
      have hon : ∀ a : HeadVote (Fintype.card V), a.signer = k →
          r.2.point.HonestAt (r.2.key a.signer) (r.2.cutTime (i + 1)) := fun a ha hf =>
        hkh (r.2.point.faultyAt_mono hτ (ha ▸ hf))
      obtain ⟨j₁', -, he₁⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil) (hnext _ hu₁)
        (hon a₁ h1s)
      obtain ⟨j₂', -, he₂⟩ := pool_ballot_emitted hv (Nat.succ_le_of_lt hil) (hnext _ hu₂)
        (hon a₂ h2s)
      exact h12 (honestEmitsOnce_iff.mp hE a₁ a₂ j₁' j₂' he₁ he₂ (h1s.trans h2s.symm)
        (h1l.trans h2l.symm))
    exact AC.cover_count (sp := sp) (V := W) seats S F hPart hSseats hQc hFc hEq

/-- Slots grow along a store ancestry. -/
private theorem store_slot_le_of_anc {sp : Goldilocks.AC.ACParams}
    {st : Goldilocks.Store sp.toParams (Header sp.n)} {acp₀ : Header sp.n}
    (hr : st.Reachable acp₀) {A Z : Beacon sp.n} (h : st.Anc A Z) : A.slot ≤ Z.slot := by
  induction h with
  | refl => exact le_rfl
  | @tail Y Y' _ hYY' ih =>
    obtain ⟨hY, hY', hp⟩ := hYY'
    have := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.2 Y hY Y' hY' hp
    omega

open Classical in
/-- **The target of a previous-slot lock is in the proposer's erased read frame**, with the slot
bounds of the proposer walk. A supporter of the lock's optimistic writer has its target block `Y`
in the proposer's frame, of slot at most `s` (`supporter_resolved_at_proposal`); the lock's
target block `R`, held by the lock's node, is an honest ancestor of `Y`, hence stored by the
proposer, and above the proposer's finalized block (`hFl`), so it is in the frame with slot at most
`s`. A refined target is named by a held block of slot below `s` (`lockSlot_atCut`, the lock held
before `ts(s + 1)`). -/
theorem lockTarget_in_proposerFrame (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length)
    (hwn : r.2.point.HonestAt w (r.2.cutTime n)) (hnt : r.2.cutTime n < 4 * r.1.ΔAC * C.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r w n).node.ac.locks)
    {v₁ : V} {j₁ : Nat} {q : Tally (Fintype.card V)} {x' : Node}
    (hq : q ∈ Reads.talliesAt r v₁ j₁) (hk : q.kind = .optimistic) (hqs : q.slot = s)
    (hj₁ : j₁ < r.2.events.length) (hh₁ : r.2.point.HonestAt v₁ (r.2.cutTime (j₁ + 1)))
    (hc : Compat.Confirms (Family.params (Reads.atCut r v₁ j₁)) q x')
    (hxx' : RunExtends r l.target x')
    (hF : ∀ (b : HeadVote (Fintype.card V)), b ∈ optimisticSupporters q x' →
      ∀ D ∈ HonestBlocks r, D.root = b.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D)
    (hFl : ∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) :
    ∃ b : Beacon (Fintype.card V), l.target = ⟨b.root, l.target.status⟩ ∧
      b ∈ (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree ∧
      b.slot < C.slot ∧ (l.target.status ≠ .pending → b.slot + 1 < C.slot) := by
  set y := r.2.key C.proposer
  set L := proposalRead ep r i y (4 * r.1.ΔAC * C.slot)
  have hil : i < r.2.events.length := hcall.1
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hcoh := heldBlocks_coherent hv hnc
  have hinjH : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r) :=
    hcoh.1.mono honestBlocks_subset_held
  -- the proposer's store
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hyi : r.2.point.HonestAt y (r.2.cutTime i) := fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)
  have hsubY := store_subset_honestBlocks hv hil.le hyi
  have hrY := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  -- a supporter of the writer's quorum and its target block in the proposer's frame
  obtain ⟨hQq, hQs⟩ := optimistic_quorum hk hc
  obtain ⟨a, ha⟩ : (optimisticSupporters q x').Nonempty :=
    Finset.image_nonempty.mp (Finset.card_pos.mp (by omega) :
      ((optimisticSupporters q x').image Ballot.signer).Nonempty)
  obtain ⟨haS, hax⟩ := hQs a ha
  obtain ⟨-, Y, hY, hYr, hYs⟩ := supporter_resolved_at_proposal hv hnc hnet hC hs hy hcall hz
    hrs hg hq hk hqs hj₁ hh₁ haS (hF a ha)
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (optimistic_event hv v₁ hq hk)
  obtain ⟨u, -, hasl⟩ := hpool a haS
  have hYst : Y ∈ (Reads.atCut r y i).node.fg.tree := hfg ▸ hY.1
  -- the lock target's block, an honest ancestor of `Y`
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w n)).2.2.1 l hl
  have hRH := store_subset_honestBlocks hv hn hwn hR
  have hlt : l.target = ⟨R.root, l.target.status⟩ := by rw [hRr]
  obtain ⟨B₀, -, hext⟩ := runExtends_trans hxx' (runExtends_of_tally hv hj₁ hh₁ hq hax)
  rw [hlt] at hext
  obtain ⟨Y', hY'H, hY'r, hRY'⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, B₀, ∅⟩) hinjH hRH hext
  obtain rfl : Y' = Y := hinjH hY'H (hsubY hYst) (hY'r.trans hYr.symm)
  have hRYs : (Reads.atCut r y i).node.fg.Anc R Y' :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held hRY') hYst
  have hRst : R ∈ (Reads.atCut r y i).node.fg.tree := anc_mem_left hRYs hYst
  have hFR : (Reads.atCut r y i).node.fg.Anc (Reads.atCut r y i).node.fg.F R :=
    store_anc_of_held_anc hcoh (Goldilocks.Anc.mono honestBlocks_subset_held (hFl R hRH hRr)) hRst
  have hRΦ : R ∈ (Goldilocks.Node.frame L.node).tree := by
    change R ∈ L.node.fg.tree ∧ L.node.fg.Anc L.node.fg.F R
    rw [hfg]; exact ⟨hRst, hFR⟩
  have hRY := store_slot_le_of_anc hrY hRYs
  refine ⟨eraseBlock R, hlt, ⟨R, hRΦ, rfl⟩, ?_, fun hp => ?_⟩
  · change R.slot < C.slot
    omega
  -- a refined target is named by a held block of slot below `s`
  have hT : ∀ j < n, ∀ e, r.2.events[j]? = some e → e.node = w → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) := by
    intro j hj e he _ _
    have hcut : r.2.cutTime (j + 1) = e.time := by simp only [Model.Run.cutTime, he]
    have h1 := hmono (j + 1) n (by omega) hn
    change r.2.cutTime (j + 1) ≤ r.2.cutTime n at h1
    rw [hcut] at h1
    rw [show ((s + 1 : Nat) : Time) = (C.slot : Time) by rw [hs]]
    exact lt_of_le_of_lt h1 hnt
  have hLS := Family.lockSlot_atCut r hv w hn s hT
  obtain ⟨X, hX, hXr, hXs⟩ := ((AC.lockSlot_iff.mp hLS).2 l hl).2 hp
  have hrW := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r w n)).1
  obtain rfl : X = R :=
    (Goldilocks.Store.accepted_tree _ _ _ _ hrW).2.1.1 hX hR (hXr.trans hRr.symm)
  change X.slot + 1 < C.slot
  omega

open Classical in
/-- **An honest proposal extends a fast lock of the previous slot** (the case
`NextSlotFastCarry` names). Let `l` be a fast lock of slot `C.slot - 1` held at an honest cut `n`
before the proposal's slot start, with target `⟨b, st⟩`. Its writing read is optimistic
(written before `ts(C.slot)`), so its three-quarter quorum covers the target in the proposer's
full view (`proposer_quorum_cover`); the proposer's walk then ends at or above the target
(`AC.walk_proposer_cover`), from an anchor on the target's line: the quorum is half of the
committee above the target and the proposer's stored locks of the batch slot are on its line
(`AC.unlock_anchor_comparable`, `proposerLocks_comparable_fast` under a committee-honest-half slot
`σ ≤ C.slot - 1`); the proposal extends the walk head (`proposed_runExtends_of_walk`).
The target's beacon is in the proposer's erased read frame with the walk's slot bounds
(`lockTarget_in_proposerFrame`). A target, or a supporter's target, at or below the proposer's
finalized block `F` is below the proposal, which extends the walk head above `F`. The remaining
inputs are named: the target's honest blocks above `F` or the target at or below `F` (`hFl`),
the target's line in the proposer's domain, the same disjunction for every supported target of
the writer's read (`hF`), the proposal an honest block, and the run conditions (service from a
GST by `ts(C.slot - 1)`, the proposer honest and calling at the proposal with restarts by then,
honest signers emitting once, fewer than half of the seats faulty, a committee-honest-half slot
`σ ≤ C.slot - 1`). -/
theorem proposal_extends_prevSlot_lock (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i))
    (hcall : IsCall r (r.2.key C.proposer) i) (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    (hCH : C ∈ HonestBlocks r)
    {w : V} {n : Nat} (hn : n ≤ r.2.events.length)
    (hwn : r.2.point.HonestAt w (r.2.cutTime n)) (hnt : r.2.cutTime n < 4 * r.1.ΔAC * C.slot)
    {l : Lock} (hl : l ∈ (Reads.atCut r w n).node.ac.locks) (hlf : l.fast = true)
    {σ : Nat} (hσF : CommitteeHonestHalf r σ) (hσ : σ ≤ s)
    (hls : l.slot = s)
    (hFl : (∀ D ∈ HonestBlocks r, D.root = l.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
      RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hDom : (∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
        (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
      ∀ x, Extends (eraseFrame (Goldilocks.Node.frame
        (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) x l.target →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame
          (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)).tree x)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) :
    NodesComparable r ⟨C.root, .pending⟩ l.target := by
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  set y := r.2.key C.proposer
  set L := proposalRead ep r i y (4 * r.1.ΔAC * C.slot)
  have hil : i < r.2.events.length := hcall.1
  have hpos : 0 < C.slot := by omega
  -- the writing read: optimistic, as it is before `ts(C.slot)`
  obtain ⟨v₁, j₁, q, x', hW, -⟩ := lock_writer_atCut hv hn hwn hl
  obtain ⟨hjn, hj₁, hh₁, hq, hqs, hp, hc, hxx'⟩ := writtenBy_iff.mp hW
  have hmono := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono
  have hk : q.kind = .optimistic := writtenBy_optimistic_of_early hv hW (by
    have := hmono (j₁ + 1) n (by omega) hn
    change r.2.cutTime (j₁ + 1) ≤ r.2.cutTime n at this
    rw [hls, ← hs]; linarith)
  -- the proposer's frame
  have hfg : L.node.fg = (Reads.atCut r y i).node.fg := by
    have h := proposalRead_fg_eq_atCut r y i s
    rw [show slotStart r (s + 1) = 4 * r.1.ΔAC * C.slot by rw [hs]; rfl] at h
    exact h
  have hrL : L.node.fg.Reachable (epbsAC (Family.params (Reads.atCut r y i))).genesisPayload := by
    rw [hfg]; exact (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).1
  have hcut : HonestCut r y i := ⟨hil.le, fun hf => hy (r.2.point.faultyAt_mono
    (hmono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hbound := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y i)).2.1
  rw [← hfg] at hbound
  -- a lock target at or below the proposer's finalized block is below the proposal
  have below : RunExtends r l.target ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩ →
      NodesComparable r ⟨C.root, .pending⟩ l.target := fun hlo => by
    have hw := AC.erase_anchored (st := L.node.fg) hbound _
      (walk_root_mem (eraseState L.node.ac) _ (4 * r.1.ΔAC * C.slot) (AC.erase_F_mem hrL) true)
    have hFC := proposed_runExtends_of_walk hv hnc hC hpos hCH hcut ⟨_, AC.erase_F_mem hrL, rfl⟩
      hw
    refine nodesComparable_iff.mpr (Or.inr (runExtends_trans hlo ?_))
    rw [← hfg]
    exact hFC
  rcases hFl with hFl | hlo
  swap
  · exact below hlo
  open Classical in
  by_cases hlow : ∃ a ∈ optimisticSupporters q x',
    RunExtends r a.target ⟨(Reads.atCut r y i).node.fg.F.root, .pending⟩
  · obtain ⟨a, ha, hlo⟩ := hlow
    obtain ⟨-, hax, -⟩ := mem_optimisticSupporters.mp ha
    exact below (runExtends_trans hxx' (runExtends_trans (runExtends_of_tally hv hj₁ hh₁ hq hax)
      hlo))
  have hFS : ∀ a ∈ optimisticSupporters q x', ∀ D ∈ HonestBlocks r, D.root = a.target.root →
      Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y i).node.fg.F D := fun a ha =>
    (hF q v₁ j₁ hq (hqs.trans hls) a (mem_optimisticSupporters.mp ha).1).resolve_right
      fun h => hlow ⟨a, ha, h⟩
  -- the target's beacon in the proposer's erased frame
  obtain ⟨b, hlt, hb, hbs, hst⟩ := lockTarget_in_proposerFrame hv hnc hnet hC hs hy hcall hz hrs
    hg hHalf hn hwn hnt hl hq hk (hqs.trans hls) hj₁ hh₁ hc hxx' hFS hFl
  replace hDom := hDom (by
    obtain ⟨R, ⟨hRL, hFRL⟩, hRe⟩ := hb
    rw [hfg] at hRL hFRL
    exact ⟨R, hRL, by rw [hlt, ← hRe]; rfl, hFRL⟩)
  generalize l.target.status = st at hlt hst
  rw [hlt] at hDom
  have hxΦ : ∃ X ∈ (Goldilocks.Node.frame L.node).tree, X.root = l.target.root := by
    obtain ⟨X, hX, rfl⟩ := hb
    exact ⟨X, hX, by rw [hlt]; rfl⟩
  obtain ⟨hS, hCount⟩ := proposer_quorum_cover hv hnc hnet hC hs hy hcall hz hrs hg hE hHalf hq hk
    (hqs.trans hls) hj₁ hh₁ hp hc hxx' hxΦ hFS
    (proposalRead_heads_sub_next hv hC.1)
  have hslot : (Family.params L).slot (4 * r.1.ΔAC * C.slot) = C.slot :=
    slot_at_start r L C.slot
  -- the anchor after the unlock is on the target's line (PSP's proposer locks)
  have hbΦ : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree, B.root = l.target.root :=
    ⟨b, hb, by rw [hlt]⟩
  have hLocks := proposerLocks_comparable_fast hv hnc hσF hC hpos hcut.2
    (honestFastLock_iff.mpr ⟨hn, w, hwn, hl, hlf, hls ▸ hσ⟩) (by omega) hnt hbΦ
  have hFb := AC.erase_anchored (st := L.node.fg) hbound l.target hbΦ
  obtain ⟨hQq, -⟩ := optimistic_quorum hk hc
  have hH : min (Fintype.card V) ep.headSeats ≤
      2 * ((optimisticSupporters q x').image Ballot.signer).card := by omega
  have hAnchor := AC.unlock_anchor_comparable (A := eraseState L.node.ac)
    (t := 4 * r.1.ΔAC * C.slot) (batch := (Family.params L).slot (4 * r.1.ΔAC * C.slot) - 1)
    (AC.erase_injOn hrL) hFb ((optimisticSupporters q x').image Ballot.signer)
    hH
    (fun k hk' => ⟨(hS k hk').1, (hS k hk').2.imp_right fun ⟨a, _, hka, has, hab⟩ =>
      ⟨a, has, hka, hab⟩⟩)
    (fun l' hl' hb' _ hr' => hLocks l' hl' hb' hr')
  rw [hlt] at hAnchor
  rw [hlt] at hS ⊢
  have hw := AC.walk_proposer_cover (A := eraseState L.node.ac) (t := 4 * r.1.ΔAC * C.slot)
    (AC.erase_finite hrL) (AC.erase_injOn hrL) (AC.erase_F_mem hrL) hb (by rw [hslot]; exact hbs)
    (fun h => by rw [hslot]; exact hst h) _ hS hCount hAnchor hDom
  exact nodesComparable_iff.mpr (Or.inr (proposed_runExtends_of_walk hv hnc hC hpos hCH hcut
    ⟨b, hb, rfl⟩ hw))

/-- **The proposal event is a call of its proposer** (its logged `.proposal` call,
`proposal_call_logged`). -/
theorem proposal_isCall {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C)
    (hpos : 0 < C.slot) : IsCall r (r.2.key C.proposer) i := by
  obtain ⟨pp, e, he, -⟩ := proposal_call_logged hC hpos
  exact isCall_of_log_index (List.getElem?_eq_some_iff.mp he).1

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover, with the domain asked only at a target held
above the proposer's finalized block.** For the honest proposal `C` of slot
`s + 1`, every lock of slot `s` held at an honest cut before `ts(s + 1)` is comparable with
`⟨C, PENDING⟩` (`proposal_extends_prevSlot_lock`). The proposer honest until `ts(C.slot) + Δ`
makes `C` an honest block (`honestProposal_mem_honestBlocks`); the HEAD committees from slot `s`
on are less than half faulty by Healthy from a GST `gH ≤ ts(s)`
(`committeeHonestHalf_of_healthy_gst`). The remaining inputs: for each such lock, its target's
honest blocks above the proposer's finalized block and the target's line in the proposer's domain
(`hlock`), or the target at or below that block; the same disjunction for the supported targets
(`hF`); and the run conditions of `proposal_extends_prevSlot_lock`. -/
theorem nextSlotFastCarry_of_frameDomain (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {gH : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gH r)
    (hgH : gH ≤ 4 * r.1.ΔAC * s)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ((∃ R ∈ (Reads.atCut r (r.2.key C.proposer) i).node.fg.tree, R.root = l.target.root ∧
          (Reads.atCut r (r.2.key C.proposer) i).node.fg.Anc
            (Reads.atCut r (r.2.key C.proposer) i).node.fg.F R) →
        ∀ x, Extends Φ x l.target → AC.domain sp A Φ Φ.tree x)) :
    NextSlotFastCarry r C := by
  refine nextSlotFastCarry_iff.mpr fun w n hn hwn hnt l hl hlf hls => ?_
  have hpos : 0 < C.slot := by omega
  obtain ⟨hFl, hD⟩ := hlock w n l hn hwn hnt hl hls
  have : Nonempty V := ⟨r.2.key C.proposer⟩
  -- the proposer is honest at the proposal, and the proposal is an honest block
  have ht : evtTime r i = slotStart r C.slot := by
    simp only [evtTime, Model.Run.cutTime, hC.1]
    rfl
  have hyi : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i) := fun hf =>
    hy (r.2.faultyAt_mono (ht ▸ le_add_of_nonneg_right r.1.ΔAC_pos.le) hf)
  have hCH := honestProposal_mem_honestBlocks hv hnc ⟨hC, hy⟩ hpos
  exact proposal_extends_prevSlot_lock hv hnc hnet hC hs hyi (proposal_isCall hC hpos) hz hrs hg
    hE hHalf hCH hn hwn hnt hl hlf (committeeHonestHalf_of_healthy_gst hv hH hgH) le_rfl
    (by omega) hFl hD hF

open Classical in
/-- **`NextSlotFastCarry` from the proposer-walk cover** with the domain of every lock target
(`nextSlotFastCarry_of_frameDomain`). -/
theorem nextSlotFastCarry_of_cover (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time}
    (hnet : NetService r g z) {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hy : r.2.point.HonestAt (r.2.key C.proposer) (slotStart r C.slot + r.1.ΔAC))
    (hz : evtTime r i ≤ z)
    (hrs : ∀ k ≤ i, RestartAt r (r.2.key C.proposer) k → evtTime r k ≤ 4 * r.1.ΔAC * s)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hE : HonestEmitsOnce r)
    (hHalf : 2 * ((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats)
    {gH : Time}
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) gH r)
    (hgH : gH ≤ 4 * r.1.ΔAC * s)
    (hF : ∀ (q : Tally (Fintype.card V)) (v₁ : V) (j₁ : Nat), q ∈ Reads.talliesAt r v₁ j₁ →
      q.slot = s → ∀ a ∈ q.heads.support, (∀ D ∈ HonestBlocks r, D.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r a.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩)
    (hlock : ∀ (w : V) (n : Nat) (l : Lock), n ≤ r.2.events.length →
      r.2.point.HonestAt w (r.2.cutTime n) → r.2.cutTime n < slotStart r C.slot →
      l ∈ (Reads.atCut r w n).node.ac.locks → l.slot + 1 = C.slot →
      let L := proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      ((∀ D ∈ HonestBlocks r, D.root = l.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F D) ∨
        RunExtends r l.target ⟨(Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root, .pending⟩) ∧
      ∀ x, Extends Φ x l.target → AC.domain sp A Φ Φ.tree x) :
    NextSlotFastCarry r C :=
  nextSlotFastCarry_of_frameDomain hv hnc hnet hC hs hy hz hrs hg hE hHalf hH hgH hF
    fun w n l hn hwn hnt hl hls =>
      let ⟨hFl, hD⟩ := hlock w n l hn hwn hnt hl hls
      ⟨hFl, fun _ => hD⟩

end Consensus.EpbsGoldilocks

end

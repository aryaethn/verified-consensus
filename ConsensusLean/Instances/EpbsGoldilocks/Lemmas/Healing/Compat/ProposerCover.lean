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
      ∃ Y ∈ (Goldilocks.Node.frame L.node).tree, Y.root = b.target.root := by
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
  refine ⟨?_, X, ⟨hDL, hFD⟩, hDr⟩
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

end Consensus.EpbsGoldilocks

end

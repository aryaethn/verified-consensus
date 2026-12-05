module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderWindowNode
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ProposalHeight
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Rise
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

public section

/-! # `report_follow` from the same-reader midpoint and the fast-lock carry

The `ACHealing.report_follow` field (Milestones/Statements/Healing.lean) for one run and one
frame window. A reader honest at the close `ts(B.slot + 1) + 2Δ` of a warm honest proposal `B`
reports a raw source `R` above `B`, holding `B`'s PENDING fast lock of slot `B.slot` at the
report (`SameReaderReport`, the same-reader midpoint; D2's `same_reader_report_of_close_inputs`
from the close inputs). A later honest proposal then extends `R`: below its frame's finalized
block it does trivially (`proposal_head_of_report_below_floor`), and otherwise by the fast-lock
carry of the report's own source lock (`followAboveFinality_of_carry`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

/-- **Named input: the same-reader midpoint.** In the window, every reader honest at the close
`ts(B.slot + 1) + 2Δ` of a warm honest proposal `B` logs, at its close tick, a report whose raw
source `R` is an honest block above `B`, with `B`'s PENDING fast lock of slot `B.slot`, unexpired
at `B.slot + 1`, in the report's pre-call state (the conclusion of D2's
`same_reader_report_of_close_inputs`). -/
def SameReaderReport (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop :=
  ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
  ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
  ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
    R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
    Anc (HonestBlocks r) B R ∧
    ∃ e expiry, (eventLog r y j)[q]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧ B.slot + 1 ≤ expiry

theorem sameReaderReport_iff {s₀ N : Nat} : SameReaderReport r s₀ N ↔
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j q Φ E R, ReportEntry r y j q Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
      Anc (HonestBlocks r) B R ∧
      ∃ e expiry, (eventLog r y j)[q]? = some e ∧
        (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPre.locks ∧
          B.slot + 1 ≤ expiry := Iff.rfl

/-- **`report_follow` for one run and window**, from the same-reader midpoint and the
frame-window fast-lock carry: the conclusion of the `ACHealing.report_follow` field. -/
theorem reportFollow_of_parts {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hsame : SameReaderReport r s₀ N)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    HealthyRun r g → NetService r g b → CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon →
    FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
    max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D := by
  intro hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN y hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  obtain ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, hjt, hBR, hlock⟩ := hsame i B hB hwarm hBN y hy
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  refine ⟨j, q, Φ, E, R, hrep, hR, hRE, hRH, ?_, le_of_eq hjt, hBR, ?_⟩
  · rw [hjt]
    unfold slotStart
    push_cast
    linarith only [hΔ]
  intro w k hw e he ℓ hc hcall d h hd hk hkN
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp he
  have hf := acCall_frame_eq_replay hp hc
  by_cases hfloor : Anc (HonestBlocks r) R ℓ.frame.F
  · exact proposal_head_of_report_below_floor hrun.1.1 hw hp hc hf hfloor hd
  · exact followAboveFinality_of_carry carry hrun hnet hcatch hb hW hg hNb i B hB hwarm hBN
      y j q Φ E R hyj hjt hrep hR hRE hRH hBR hlock w k p e ℓ hw hp hc hcall hf d h hd hk hkN
      hfloor

/-! ### The midpoint from the close inputs -/

/-- **Named input: the proposal is a viable head at the close report's store.** At every honest
`.toFG` call of the close tick of `B`, `B` is a viable head of the replayed store (from
`rooted_viable_at_close_of_signed_admission` and the proposal height). -/
def CloseViable (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j q (e : LogEntry (Family.params (Reads.atCut r y j)))
    (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
    r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    (eventLog r y j)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
    B ∈ (fgBeforeCall r y j q).toFrame.viableHeads

theorem closeViable_iff {B : Beacon (Fintype.card V)} : CloseViable r B ↔
    ∀ y j q (e : LogEntry (Family.params (Reads.atCut r y j)))
      (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y j)))),
      r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      (eventLog r y j)[q]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG →
      B ∈ (fgBeforeCall r y j q).toFrame.viableHeads := Iff.rfl

/-- **Named input: the close tick installs `B`'s regular fast lock** (the conclusion of D2's
`final_anchor_regular_lock`, whose HEAD premise is `HeadsTargetProposal r B`): the first logged
call of every honest close tick of `B` leaves `B`'s PENDING fast lock of slot `B.slot`,
unexpired at `B.slot + 1`. -/
def CloseLock (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ e expiry, (eventLog r y j)[0]? = some e ∧
      (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
      B.slot + 1 ≤ expiry

theorem closeLock_iff {B : Beacon (Fintype.card V)} : CloseLock r B ↔
    ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ e expiry, (eventLog r y j)[0]? = some e ∧
        (⟨⟨B.root, .pending⟩, B.slot, true, expiry⟩ : Lock) ∈ e.acPost.locks ∧
        B.slot + 1 ≤ expiry := Iff.rfl

/-- **The same-reader midpoint from the close inputs** (D2's
`same_reader_report_of_close_inputs`): in a warm window of a healthy run, a close lock and close
viability for every warm honest proposal give `SameReaderReport`. -/
theorem sameReaderReport_of_close {g b : Time} {s₀ N : Nat} (hh : HealthyRun r g)
    (hb : b ≤ r.2.horizon) (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hview : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseViable r B)
    (hlock : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseLock r B) :
    SameReaderReport r s₀ N := by
  intro i B hB hwarm hBN y hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hgs : max g 0 ≤ slotStart r B.slot := by
    have := hmono (show s₀ ≤ B.slot by omega)
    linarith only [hg, this, hΔ]
  have hz : slotStart r (B.slot + 1) + 2 * r.1.ΔAC ≤ r.2.horizon := by
    have := hmono hBN
    linarith only [this, hNb, hb]
  refine same_reader_report_of_close_inputs hh hgs hz hy ?_
  intro j q e₀ e ℓ hj h₀ he hc ht
  obtain ⟨e', expiry, h₀', hl, hexp⟩ := hlock i B hB hwarm hBN y j hj hy
  obtain rfl : e' = e₀ := Option.some.inj (h₀'.symm.trans h₀)
  have htime : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hslot : (Family.params (Reads.atCut r y j)).slot (evtTime r j) = B.slot + 1 := by
    refine ProtocolBlocks.slot_of_mem _ (B.slot + 1) ?_ ?_
    · change 4 * r.1.ΔAC * ((B.slot + 1 : Nat) : Int) ≤ evtTime r j
      rw [htime]; unfold slotStart; linarith only [hΔ]
    · change evtTime r j < 4 * r.1.ΔAC * ((B.slot + 1 + 1 : Nat) : Int)
      rw [htime]; unfold slotStart; push_cast; linarith only [hΔ]
  exact ⟨hview i B hB hwarm hBN y j q e ℓ hj hy he hc ht, expiry, hl, by omega, by omega⟩

/-- **Named input: the proposal's own accepted cut, with its height** (the
`ACHealing.proposal_height` field's conclusion at the proposer's event at `ts(B.slot)`, with the
AC call that follows the accepted block cut). -/
def ProposalAcceptHeight (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∃ (k q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) k))),
    evtTime r k = slotStart r B.slot ∧ (eventLog r (r.2.key B.proposer) k)[q]? = some e ∧
    e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r (r.2.key B.proposer) k).length ∧
    (fgBeforeCall r (r.2.key B.proposer) k q).hmax - 1 ≤
      ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h ∧
    (fgBeforeCall r (r.2.key B.proposer) k q).hj <
      ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h

theorem proposalAcceptHeight_iff {B : Beacon (Fintype.card V)} : ProposalAcceptHeight r B ↔
    ∃ (k q : Nat) (e : LogEntry (Family.params (Reads.atCut r (r.2.key B.proposer) k))),
      evtTime r k = slotStart r B.slot ∧ (eventLog r (r.2.key B.proposer) k)[q]? = some e ∧
      e.cut = .fg (.block B true) ∧ q + 1 < (eventLog r (r.2.key B.proposer) k).length ∧
      (fgBeforeCall r (r.2.key B.proposer) k q).hmax - 1 ≤
        ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h ∧
      (fgBeforeCall r (r.2.key B.proposer) k q).hj <
        ((fgBeforeCall r (r.2.key B.proposer) k (q + 1)).σ B.root).h := Iff.rfl

/-- **The proposal is a viable head at every call store of the close event** (D2's
`rooted_viable_at_close_of_signed_admission`), in a frame window of a healthy, served run. At
`p = 0` this roots `B` in the reader's store at the start of the close tick. -/
theorem closeViable_at_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) {y : V} {j p : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC))
    (hp : p < (eventLog r y j).length) :
    B ∈ (fgBeforeCall r y j p).toFrame.viableHeads := by
  obtain ⟨k, q, e', hkt, he', hcut, hq, hpred, hstrict⟩ := hph
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := by
    simp only [evtTime, Model.Run.cutTime, hj, Model.Event.time]
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r k) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hkt]; linarith only [hΔ]
  exact rooted_viable_at_close_of_signed_admission hW hh he' hcut hq hx hp (hjt ▸ hy)
    (by rw [hkt]; exact hsB) (by rw [hkt]; linarith only [hBN', hstep, hΔ])
    (by rw [hjt]; linarith only [hsB, hstep, hΔ]) (by rw [hjt]; linarith only [hBN'])
    hpred hstrict hnet (by rw [hjt]; linarith only [hBN', hNb])
    (by
      rw [hkt, hjt]
      have hm : max (slotStart r B.slot) (max g 0) = slotStart r B.slot :=
        max_eq_left (by linarith only [hg, hsB, hΔ])
      rw [hm]
      linarith only [hstep, hΔ])

/-- **Close viability from the proposal height** in a frame window of a healthy, served run. -/
theorem closeViable_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) : CloseViable r B :=
  fun _ _ _ _ _ hj hy he _ _ => closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph
    hj hy (List.getElem?_eq_some_iff.mp he).1

/-- **The post-tick floor is below `B` while the event-end justification is below `B`'s height**
(D2's `close_floor_anc_of_low_justification` at the event-end store, `CallReplayFull`). -/
theorem closePostFloor_of_low_justification {g : Time} (hh : HealthyRun r g) {x : V} {k q : Nat}
    {B : Beacon (Fintype.card V)} (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hB : B ∈ (fgBeforeCall r x k q).tree)
    {y : V} {i : Nat} (hi : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hlow : (Reads.atCut r y (i + 1)).node.fg.hj < ((fgBeforeCall r x k q).σ B.root).h) :
    Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B := by
  rw [← CallReplayFull (r := r) y i] at hlow ⊢
  exact close_floor_anc_of_low_justification hh hq hx hB hi hy hlow

open Goldilocks in
/-- **The post-event floor of an honest reader is below a block at the window's height.** Let
`B` be held by an honest store at height at least `M - 1`, at least `M` when the window is at
its top, and positive. Then the finalized block after an honest event of `y` inside the frame
window is an ancestor of `B`. The finality pair of that store has a horizon-honest signer, whose
pair is at most its own justified height at the signing call (`fin_le_hj_of_signAt`). That call
is in the window, or before it, and then below the signer's tick at the window's start; the
window bounds both by `M - 2` below the top and by `M - 1` at the top. No honesty of `y` after
the event is used. -/
theorem closePostFloor_of_frameWindow {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {x : V} {k q : Nat} {B : Beacon (Fintype.card V)} (hq : q < (eventLog r x k).length)
    (hx : r.2.point.HonestAt x (evtTime r k)) (hB : B ∈ (fgBeforeCall r x k q).tree)
    (hBh : M - 1 ≤ ((fgBeforeCall r x k q).σ B.root).h)
    (htop : top → M ≤ ((fgBeforeCall r x k q).σ B.root).h)
    (hpos : 0 < ((fgBeforeCall r x k q).σ B.root).h)
    {y : V} {i : Nat} (hil : i < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r i))
    (hlo : lo ≤ evtTime r i) (hhi : evtTime r i ≤ hi) (hgt : max g 0 ≤ lo) :
    Anc (HonestBlocks r) (Reads.atCut r y (i + 1)).node.fg.F B := by
  have hv : r.2.ExecutionValid := hh.1.1
  have hiz : evtTime r i ≤ r.2.horizon := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hil)]
    exact (hh.1.1.in_horizon _ (List.getElem_mem hil)).2
  rw [← CallReplayFull (r := r) y i]
  have hry := reachable_fgBeforeCall (r := r) y i (eventLog r y i).length
  obtain ⟨X, hX, hF⟩ := (Goldilocks.Store.cache_invariants _ _ _ _ hry).2.2.2.2.2.2
  refine close_floor_anc_of_low_finalized hh hq hx hB hil hy hX hF ?_
  by_cases h0 : ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF = 0
  · omega
  obtain ⟨C, hC, a, ha, hhon, hfin⟩ := close_finality_row hh hX hF (by omega)
  have hC' : C ∈ (Reads.atCut r y (i + 1)).node.fg.tree := CallReplayFull (r := r) y i ▸ hC
  obtain ⟨k', hk', hs⟩ := signAt_of_held_row hh.1.1 hC' ha hhon
  have hk'l : k' < r.2.events.length := hk'.trans_lt hil
  have hk'i := Family.evtTime_le_evtTime hh.1.1 hk' hil
  have hvk : r.2.point.HonestAt (r.2.key a.val) (evtTime r k') :=
    fun hf => hhon (r.2.point.faultyAt_mono (hk'i.trans hiz) hf)
  obtain ⟨q', hq'l, hq'⟩ := fin_le_hj_of_signAt hh.1 hh.2.2.2.1.1 hs hvk hfin
  -- The window bounds the signer's justified height at any of its calls inside it.
  have hbound : ∀ m p, p < (eventLog r (r.2.key a.val) m).length →
      r.2.point.HonestAt (r.2.key a.val) (evtTime r m) → lo ≤ evtTime r m → evtTime r m ≤ hi →
      ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF ≤
        (fgBeforeCall r (r.2.key a.val) m p).hj →
      ((fgBeforeCall r y i (eventLog r y i).length).σ X.root).hF <
        ((fgBeforeCall r x k q).σ B.root).h := by
    intro m p hp hm hml hmh hle
    obtain ⟨hmax, htopi, -⟩ := hW _ m p hp hm hml hmh
    have hlt := ProtocolBlocks.hj_lt_hmax_of_reachable
      (reachable_fgBeforeCall (r := r) (r.2.key a.val) m p)
    by_cases ht : top
    · have := htop ht
      omega
    · have hne : (fgBeforeCall r (r.2.key a.val) m p).hmax ≠
          (fgBeforeCall r (r.2.key a.val) m p).hj + 1 := fun he => ht (htopi.mp he)
      omega
  by_cases hk'lo : lo ≤ evtTime r k'
  · exact hbound k' q' hq'l hvk hk'lo (hk'i.trans hhi) hq'
  -- A signing before the window is below the signer's tick at the window's start.
  have hloz : lo ≤ r.2.horizon := hlo.trans hiz
  have hvt : r.2.point.HonestAt (r.2.key a.val) lo :=
    fun hf => hhon (r.2.point.faultyAt_mono hloz hf)
  have hawake := hh.2.2.2.1.2 (r.2.key a.val) lo hgt hloz hvt
  obtain ⟨m, hm, hme⟩ := List.getElem_of_mem
    (hv.tick_total _ lo ((le_max_right g 0).trans hgt) hloz hvt hawake)
  have hmt : evtTime r m = lo := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hm), hme]; rfl
  have hk'm : k' < m := by
    by_contra! hle
    have := Family.evtTime_le_evtTime hh.1.1 hle hk'l
    exact hk'lo (hmt ▸ this)
  have hcall := Family.tick_isCall hh.1.1 (hme ▸ List.getElem?_eq_getElem hm)
  exact hbound m 0 (List.length_pos_iff.mpr hcall.2) (hmt ▸ hvt) hmt.ge (hmt ▸ hlo.trans hhi)
    (hq'.trans (hj_le_fgBeforeCall_of_lt (r := r) (r.2.key a.val) hk'm q' 0))

/-- **The post-tick floor at the close of a proposal**, from its accepted height, in a frame
window through the close of the last slot `N`. -/
theorem closePostFloor_of_proposalHeight {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) {y : V} {j : Nat}
    (hj : r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)))
    (hy : r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) :
    Anc (HonestBlocks r) (Reads.atCut r y (j + 1)).node.fg.F B := by
  obtain ⟨k, q, e', hkt, he', hcut, hq, hpred, hstrict⟩ := hph
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := Family.evtTime_of hj
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hx : r.2.point.HonestAt (r.2.key B.proposer) (evtTime r k) := by
    refine fun hf => hB.2 (r.2.point.faultyAt_mono ?_ hf)
    rw [hkt]; linarith only [hΔ]
  obtain ⟨hmax, htopi, -⟩ := hW _ k q (by omega) hx (by rw [hkt]; exact hsB)
    (by rw [hkt]; linarith only [hBN', hstep, hΔ])
  have hB' : B ∈ (fgBeforeCall r (r.2.key B.proposer) k (q + 1)).tree := by
    obtain ⟨_, _, _, _, _, _, hblocks, _, _⟩ :=
      Goldilocks.Store.onBlock_fields (fgBeforeCall_of_accepted_block he' hcut)
    change (fgBeforeCall r (r.2.key B.proposer) k (q + 1)).blocks B.root = some B
    rw [hblocks, Function.update_self]
    rfl
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  refine closePostFloor_of_frameWindow hh hW hq hx hB' (by omega)
    (fun ht => by have := htopi.mpr ht; omega) (by omega) hjl (hjt ▸ hy)
    (by rw [hjt]; linarith only [hsB, hstep, hΔ]) (by rw [hjt]; linarith only [hBN'])
    (by linarith only [hg, hΔ])

/-- **Named input: the close reader's live locks are comparable with the proposal** (the
`hlocks` premise of `final_anchor_regular_lock_of_emitted`; D2's
`close_stored_locks_of_nodesComparable`, fed by the reader-locks conclusion at the close tick). -/
def CloseStoredLocks (r : (epbsSystem ep V).Run) (B : Beacon (Fintype.card V)) : Prop :=
  ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
    r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
      (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
      (∃ X ∈ (eraseFrame (Reads.atCut r y j).node.fg.toFrame).tree, X.root = l.target.root) →
      Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) ⟨B.root, .pending⟩ l.target ∨
        Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) l.target ⟨B.root, .pending⟩

theorem closeStoredLocks_iff {B : Beacon (Fintype.card V)} : CloseStoredLocks r B ↔
    ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∀ l ∈ (Reads.atCut r y j).node.ac.locks,
        (Family.params (Reads.atCut r y j)).slot (evtTime r j) ≤ l.expiry →
        (∃ X ∈ (eraseFrame (Reads.atCut r y j).node.fg.toFrame).tree, X.root = l.target.root) →
        Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) ⟨B.root, .pending⟩ l.target ∨
          Extends (eraseFrame (Reads.atCut r y j).node.fg.toFrame) l.target
            ⟨B.root, .pending⟩ := Iff.rfl

/-- **The close reader's live locks are comparable with the proposal**, from S4's
`readerLocks_at_tick_node` (every stored lock at the close tick is run-comparable with
`⟨B, PENDING⟩`) and D2's `close_stored_locks_of_nodesComparable`, given the proposal in the
reader's frame at the close. The inputs are S4's: the honest half of the committees from
`B.slot`, the HEAD carry of slots `B.slot` and `B.slot + 1`, and the unlock quorum of the
reader's deadline tally. -/
theorem closeStoredLocks_of_readerLocks {g : Time} (hh : HealthyRun r g)
    {B : Beacon (Fintype.card V)} (hBH : B ∈ HonestBlocks r)
    (hg : max g 0 ≤ slotStart r B.slot) (hF : CommitteeHonestHalf r B.slot)
    (hNext : ∀ a j, EmittedAt r a j → r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      a.signer ∈ r.2.sel (.c1 a.slot) → B.slot ≤ a.slot → a.slot ≤ B.slot + 1 →
      RunExtends r ⟨B.root, .pending⟩ a.target)
    (hUnl : ∀ v kD, r.2.events[kD]? = some (.tick v (slotStart r (B.slot + 1) + r.1.ΔAC)) →
      ∀ (q : Tally (Fintype.card V)) j', j' < kD + 1 → q ∈ Reads.talliesAt r v j' →
      q.kind = .voter → q.slot = B.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v (kD + 1))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (kD + 1)))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v (kD + 1)).node.fg.tree →
        B ∈ st.tree ∧ st.Anc st.F B ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v (kD + 1))).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            Extends q.frame ⟨B.root, .pending⟩ c.target)
    (hmem : ∀ y j, r.2.events[j]? = some (.tick y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC)) →
      r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      B ∈ (Reads.atCut r y j).node.fg.toFrame.tree) :
    CloseStoredLocks r B := by
  refine closeStoredLocks_iff.mpr fun y j hj hy => ?_
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := Family.evtTime_of hj
  have hjz : evtTime r j ≤ r.2.horizon := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hjl)]
    exact (hh.1.1.in_horizon _ (List.getElem_mem hjl)).2
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  let t := slotStart r (B.slot + 1) + r.1.ΔAC
  have htz : t ≤ r.2.horizon := by
    have : t ≤ evtTime r j := by rw [hjt]; simp only [t]; linarith only [hΔ]
    exact this.trans hjz
  have hgt : max g 0 ≤ t := by simp only [t]; linarith only [hg, hstep, hΔ]
  have hyt : r.2.point.HonestAt y t :=
    fun hf => hy (r.2.point.faultyAt_mono (by simp only [t]; linarith only [hΔ]) hf)
  have hv : r.2.ExecutionValid := hh.1.1
  obtain ⟨kD, hkD, hkDe⟩ := List.getElem_of_mem (hv.tick_total y t ((le_max_right g 0).trans hgt)
    htz hyt (hh.2.2.2.1.2 y t hgt htz hyt))
  have hkD' : r.2.events[kD]? = some (.tick y t) := hkDe ▸ List.getElem?_eq_getElem hkD
  have hcmp := readerLocks_at_tick_node hh.1.1 hh.1.2 hh.2.2 hBH (P := ⟨B.root, .pending⟩) rfl hF
    (by simpa only [slotStart] using hg) (v := y) (kD := kD) (jT := j)
    (by simpa only [t, slotStart] using hkD') (by simpa only [slotStart] using hj)
    (by simpa only [slotStart] using hy) hNext (hUnl y kD hkD')
  exact close_stored_locks_of_nodesComparable hh.1 hjl (hjt ▸ hy) (hmem y j hj hy)
    fun l hl _ _ => hcmp l hl

/-- **The close lock of a warm honest proposal** (D2's `final_anchor_regular_lock_of_emitted`),
in a frame window through the close of the last slot: the proposal is rooted
in the reader's store at the close (`closeViable_at_of_proposalHeight`), the post-tick floor
is below it (`closePostFloor_of_proposalHeight`), and every HEAD of its slot targets it. -/
theorem closeLock_of_proposalHeight {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : s₀ ≤ B.slot)
    (hBN : B.slot + 1 ≤ N) (hph : ProposalAcceptHeight r B) (hcasts : HeadsTargetProposal r B)
    (hlocks : CloseStoredLocks r B) : CloseLock r B := by
  intro y j hj hy
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hstep : slotStart r (B.slot + 1) = slotStart r B.slot + 4 * r.1.ΔAC := by
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have hsB := hmono hs
  have hBN' := hmono hBN
  have hjt : evtTime r j = slotStart r (B.slot + 1) + 2 * r.1.ΔAC := Family.evtTime_of hj
  have hlen : 0 < (eventLog r y j).length :=
    List.length_pos_iff.mpr (Family.tick_isCall hh.1.1 hj).2
  have hV := closeViable_at_of_proposalHeight hh hnet hW hg hNb hB hs hBN hph hj hy hlen
  have hpos : 0 < s₀ := by
    by_contra! h0
    obtain rfl : s₀ = 0 := by omega
    have : slotStart r 0 = 0 := by simp [slotStart]
    linarith only [hg, le_max_right g 0, this, hΔ]
  have hgen : B.root ≠ ep.genesisRoot := by
    obtain ⟨-, o, -, item, -, -, hBi⟩ := hB.1
    rw [hBi]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash item) ≠ _
    unfold Wire.taggedRoot
    split <;> omega
  have hprev : slotStart r B.slot = slotStart r (B.slot - 1) + 4 * r.1.ΔAC := by
    have h1 : B.slot = B.slot - 1 + 1 := by omega
    conv_lhs => rw [h1]
    simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine final_anchor_regular_lock_of_emitted hh hnet hb (by omega)
    (by linarith only [hprev, hg, hsB, le_max_left g 0])
    (by linarith only [hg, hsB, hΔ]) (by linarith only [hBN', hstep, hNb, hΔ]) hj (hjt ▸ hy) hgen
    ⟨hV.1, hV.2.1⟩
    (closePostFloor_of_proposalHeight hh hW hg hB hs hBN hph hj hy)
    (headsTargetProposal_iff.mp hcasts) (hlocks y j hj hy)

/-- **`report_follow` for one run and window from its remaining inputs**: the proposal
heights, the HEAD targets and the close readers' stored locks of the warm honest proposals,
and the frame-window fast-lock carry: the `ACHealing.report_follow` field for one run and
window. -/
theorem reportFollow_of_close_inputs {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hph : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ProposalAcceptHeight r B)
    (hcasts : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B)
    (hlocks : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseStoredLocks r B)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D := by
  have hsame := sameReaderReport_of_close hh hb hg hNb
    (fun i B hB hw hBN => closeViable_of_proposalHeight hh hnet hW hg hNb hB (by omega) hBN
      (hph i B hB hw hBN))
    (fun i B hB hw hBN => closeLock_of_proposalHeight hh hnet hb hW hg hNb hB (by omega) hBN
      (hph i B hB hw hBN) (hcasts i B hB hw hBN) (hlocks i B hB hw hBN))
  exact reportFollow_of_parts hsame carry hh hnet hcatch hb hW hg hNb

/-- **`report_follow` for one run and window from the HEAD targets, the close readers' stored
locks and the fast-lock carry**: `reportFollow_of_close_inputs`, with the proposal heights from
D2's `own_proposal_height_index_of_healthy`. -/
theorem reportFollow_of_heads_locks {g b : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g b)
    (hcatch : CatchRun r g (2 * r.1.ΔAC)) (hb : b ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hNb : slotStart r N + 2 * r.1.ΔAC ≤ b)
    (hcasts : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      HeadsTargetProposal r B)
    (hlocks : ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      CloseStoredLocks r B)
    (carry : WindowFastCarry r g b s₀ N M top J) :
    ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
    ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
    ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
      R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
      evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧ Anc (HonestBlocks r) B R ∧
      ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
      ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
        e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
      slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
      ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
        Anc (HonestBlocks r) R D :=
  reportFollow_of_close_inputs hh hnet hcatch hb hW hg hNb
    (fun i _ hB _ _ => proposalAcceptHeight_iff.mpr ⟨i, own_proposal_height_index_of_healthy hh hB⟩)
    hcasts hlocks carry

end Consensus.EpbsGoldilocks

end

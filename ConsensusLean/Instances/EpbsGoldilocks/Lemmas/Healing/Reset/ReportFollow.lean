module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FollowSource
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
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

end Consensus.EpbsGoldilocks

end

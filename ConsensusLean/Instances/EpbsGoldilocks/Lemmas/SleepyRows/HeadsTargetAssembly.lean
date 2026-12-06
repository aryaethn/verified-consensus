module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerResolved
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlinePrefixWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SharedViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.OlderFastStatusWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.FullParentReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` whose proposer read and deadline casts lie
in report_follow's frame window, from the deadline replay with the proposer's old tree included
in the caster's (`DeadlineCastInputsSubset`). The conjuncts with a supplier are discharged
here: the proposal in the cast frame (`proposal_mem_cast_frame`), the cast witness
(`castWitness_of_ready`), the guarded inclusion (`deadline_sub_cast_of_served`), root
injectivity (`deadline_frames_root_inj`) and the caster's extra old blocks late (`extraOld_late`).
The rest are named inputs, in the exact shape of the replay's conjuncts. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **An honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩`** when the deadline casts at its own
event do: an early cast targets the unique block of its slot, PENDING
(`honest_heads_target_proposal` at one event). -/
theorem emitted_target_of_deadline_at (hv : (epbsSystem ep V).Valid r) {i : Nat}
    {Q : Beacon (Fintype.card V)} (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j) (has : a.slot = Q.slot)
    (hdl : ∀ (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r (r.2.key a.signer) j → q.emittedHead = some h → h.slot = Q.slot →
      r.2.point.HonestAt (r.2.key a.signer) q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
      h.target = ⟨Q.root, .pending⟩) :
    a.target = ⟨Q.root, .pending⟩ := by
  have hearly := earlyCastSlot_of_valid hv
  have hpend := currentSlotPending_of_valid hv
  obtain ⟨q, hq, hqa, hah⟩ := emittedAt_iff.mp hE
  obtain ⟨A, -, hs, hle, -⟩ := walkInput_of_head_cast r hv hq hqa
  have hsQ : (Family.params (Reads.atCut r (r.2.key a.signer) j)).slot q.time = Q.slot :=
    hs.symm.trans has
  have hdead : (Family.params (Reads.atCut r (r.2.key a.signer) j)).ts Q.slot +
      (Family.params (Reads.atCut r (r.2.key a.signer) j)).Δ = slotStart r Q.slot + r.1.ΔAC := by
    rfl
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨T, hT, hTr, hTs⟩ := earlyCastSlot_iff.mp hearly _ j q a hq hqa hlt
    obtain ⟨s, hs1⟩ : ∃ s, Q.slot = s + 1 := ⟨Q.slot - 1, by omega⟩
    have hqt : q.time ≤ slotStart r Q.slot + r.1.ΔAC := by
      rw [hsQ, hdead] at hle
      exact hle
    have hp : r.2.point.HonestAt (r.2.key Q.proposer) q.time :=
      fun hf => hQ.2 (r.2.point.faultyAt_mono hqt hf)
    have hTQ := slot_succ_tree_unique r hv hs1 hQ.1 hq hqa hp T hT (hTs.trans (has.trans hs1))
    have hroot : T.root = Q.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hTQ
      exact h
    obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
    obtain ⟨T', hT', hT'T⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hT
    have hT'r : T'.root = T.root := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.root) hT'T
      exact h
    have hT's : T'.slot = T.slot := by
      have h := congrArg (fun X : Beacon (Fintype.card V) => X.slot) hT'T
      exact h
    have hst := currentSlotPending_iff.mp hpend a j hE T' hT' (hT'r.trans hTr) (hT's.trans hTs)
    have ht : a.target = ⟨a.target.root, a.target.status⟩ := rfl
    rw [ht, hst, ← hTr, hroot]
  · exact hdl q a hq hqa has hah (by rw [heq, hsQ, hdead])

/-- **The deadline prefix callbacks at a proposal**: at every deadline cast of `Q`'s slot, the
prefix status, child and end conditions of the replay, in the shape of the conclusion of
`deadline_prefix_of_frameWindow` (seeded) and `deadline_prefix_of_frameWindow_warm` (seedless). -/
def DeadlinePrefixCallbacks (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (k : Nat), Q.slot = k + 1 →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
  q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
  r.2.point.HonestAt y q.time →
  ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
  p.kind = .proposer →
  ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
  WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
  p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
  Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
  AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
    ((Family.params (Reads.atCut r y j)).slot q.time) Q →
  Q ∈ q.frame.viableHeads →
  (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
    ReadyPayload C A.holds (fun E => ∃ τ < q.time,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
  let sp := Family.params (Reads.atCut r y j)
  (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
    Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
    chooseStatus q.frame aq (sp.slot q.time) C q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
  (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
    Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
    let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
    (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
      q.heads.participants.card < 2 * score D) ∧
    ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
  (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
    chooseStatus q.frame aq (sp.slot q.time) C q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status)

theorem deadlinePrefixCallbacks_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    DeadlinePrefixCallbacks r i Q ↔
    ∀ (k : Nat), Q.slot = k + 1 →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt y q.time →
    ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
    p.kind = .proposer →
    ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
    WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
    p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
    Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q →
    Q ∈ q.frame.viableHeads →
    (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  Iff.rfl

/-- **The deadline prefix callbacks at a proposal's deadline casts**: `DeadlinePrefixCallbacks`
asked only at casts at the deadline `ts(Q.slot) + Δ`, the only casts its consumer
`heads_target_proposal_of_carries` reads (an early cast targets `Q` directly). -/
def DeadlinePrefixCallbacksAt (r : (epbsSystem ep V).Run) (i : Nat) (Q : Beacon (Fintype.card V)) :
    Prop :=
  ∀ (k : Nat), Q.slot = k + 1 →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
  q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
  r.2.point.HonestAt y q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
  ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
  p.kind = .proposer →
  ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
  WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
  p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
  Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
  AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
    ((Family.params (Reads.atCut r y j)).slot q.time) Q →
  Q ∈ q.frame.viableHeads →
  (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
    ReadyPayload C A.holds (fun E => ∃ τ < q.time,
      (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
  let sp := Family.params (Reads.atCut r y j)
  (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
    Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
    chooseStatus q.frame aq (sp.slot q.time) C q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
  (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
    Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
    let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
    (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
      q.heads.participants.card < 2 * score D) ∧
    ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
  (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
    chooseStatus q.frame aq (sp.slot q.time) C q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status)


theorem deadlinePrefixCallbacksAt_iff {i : Nat} {Q : Beacon (Fintype.card V)} :
    DeadlinePrefixCallbacksAt r i Q ↔
    ∀ (k : Nat), Q.slot = k + 1 →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt y q.time → q.time = slotStart r Q.slot + r.1.ΔAC →
    ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
    p.kind = .proposer →
    ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
    WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
    p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
    Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q →
    Q ∈ q.frame.viableHeads →
    (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
    let sp := Family.params (Reads.atCut r y j)
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = st) ∧
    (∀ C D st, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D st →
      Extends q.frame aq ⟨C.root, st⟩ → Extends q.frame ⟨D.root, .pending⟩ ap →
      let score (E : Beacon sp.n) := q.heads.score (Extends q.frame ⟨E.root, .pending⟩) true
      (C ∉ q.frame.viableHeads ∨ D.slot = sp.slot q.time ∨
        q.heads.participants.card < 2 * score D) ∧
      ∀ E ∈ q.frame.tree, ChildBinds C E st → E ≠ D → score E < score D) ∧
    (∀ C ∈ q.frame.tree, ap.root = C.root → ap.status ≠ .pending →
      chooseStatus q.frame aq (sp.slot q.time) C q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) :=
  Iff.rfl

/-- The callbacks at every cast give them at the deadline casts. -/
theorem deadlinePrefixCallbacksAt_of_all {i : Nat} {Q : Beacon (Fintype.card V)}
    (h : DeadlinePrefixCallbacks r i Q) : DeadlinePrefixCallbacksAt r i Q :=
  deadlinePrefixCallbacksAt_iff.mpr fun k hk y j q h' hq hqh hs hy _ =>
    deadlinePrefixCallbacks_iff.mp h k hk y j q h' hq hqh hs hy


open Classical in
/-- **Honest HEADs of a warm proposal's slot target it**, with the deadline prefix callbacks asked
only at the deadline casts (`DeadlinePrefixCallbacksAt`): the proof of
`heads_target_proposal_of_carries`, which reads the callbacks only there (an early cast targets the
unique current-slot block, `emitted_target_of_deadline_at`). -/
theorem heads_target_proposal_of_carries_at {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hSlow : OlderSlowCarryEff r Q) (hFast : FastLocksComparableEff r Q)
    (hPrefix : DeadlinePrefixCallbacksAt r i Q) (hKept : KeptDemotedLockBelow r Q)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id)) :
    HeadsTargetProposal r Q := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hk2 := ep.two_le_k
  have hpos : 0 < Q.slot := by omega
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  have hlo : slotStart r s₀ ≤ slotStart r Q.slot := hmono (by omega)
  have hhi : slotStart r Q.slot + r.1.ΔAC ≤ slotStart r N + 2 * r.1.ΔAC := by
    linarith only [hmono (show Q.slot ≤ N by omega), hΔ]
  have hzQ := hhi
  have hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot := hg.trans hlo
  have hg0 : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  -- the proposer's read is ready: the catch-up (19 delays) has elapsed since GST by ts(Q.slot)
  have hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i) := by
    have hti : evtTime r i = slotStart r Q.slot := Proposed.evtTime_eq_slotStart hQ.1
    have hH := (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
    have htH : evtTime r i ≤ r.2.horizon := hti ▸ hH
    have ht0 : (0 : Time) ≤ evtTime r i := by
      rw [hti]; exact mul_nonneg (mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
    have hyt : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := fun hf =>
      hQ.2 (r.2.point.faultyAt_mono (by rw [hti]; linarith only [hΔ]) hf)
    have h4 : slotStart r (s₀ + 4) ≤ slotStart r Q.slot := hmono (by omega)
    have hsucc (u : Nat) : slotStart r (u + 1) = slotStart r u + 4 * r.1.ΔAC := by
      simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have h4' : slotStart r (s₀ + 4) = slotStart r s₀ + 16 * r.1.ΔAC := by
      rw [show s₀ + 4 = s₀ + 1 + 1 + 1 + 1 by omega, hsucc, hsucc, hsucc, hsucc]; linarith
    have hmax : max g 0 + 19 * r.1.ΔAC + 1 ≤ evtTime r i := by
      have hΔ1 : 1 ≤ r.1.ΔAC := by simpa using Int.add_one_le_of_lt hΔ
      rw [hti]; linarith only [hg, h4, h4', hΔ1, le_max_left g 0]
    refine readyRead_of_healthy hh.2.2 ⟨ht0, htH, hyt, fun w hw hwt => ?_⟩
      (by change max g 0 + 19 * r.1.ΔAC + 1 ≤ evtTime r i; exact hmax)
    have hwt' : w = evtTime r i := le_antisymm hwt hw
    subst hwt'
    exact hh.2.2.2.1.2 _ _ (by linarith only [hmax, hΔ]) htH hyt
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hFk := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := Q.slot)
      (by change g ≤ slotStart r Q.slot; linarith only [hgQ, hΔ, le_max_left g 0])
    refine committeeHonestHalf_iff.mp hFk Q.slot le_rfl ?_
    have h2 := (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
    exact h2
  -- the replay inputs at one cast, given the earlier same-slot casts
  have parts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
      (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
      (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time),
      (∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j → a.target = ⟨Q.root, .pending⟩) →
      DeadlineCastInputsAt r i Q y j q h := by
    intro y j q h hq hh' hs ht hy hcasts
    refine deadlineCastInputsAt_of_parts hv hQ hpos hq hh' hs ?_
    have hz : q.time ≤ slotStart r N + 2 * r.1.ΔAC := ht ▸ hzQ
    have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz
      (cast_floor_below_proposal hwindow hh hQ hlo hhi y j q h hq hh' hs ht hy)
    have hWit := castWitness_of_ready hv hQ hq hh' hs ht hy hMem
      (cast_fullLine_ready hwindow hh hnet hQ hpos hg0 hlo hhi hzQ y j q h hq hh' hs ht hy)
    obtain ⟨A₀, -, hCS₀, -, -, -, -, -, -, hKeep₀, -⟩ := id hWit
    refine ⟨hMem, hWit, fun k p hk hp hpk => ?_⟩
    have hBV := proposal_cast_viableHead hwindow hh hnet hQ hpos hg0 hlo hhi hq hh' hs ht hy hz
    have hgk : g ≤ slotStart r k := by
      have : slotStart r Q.slot = slotStart r k + 4 * r.1.ΔAC := by
        simp only [slotStart, hk, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith only [hgQ, this, le_max_left g 0]
    obtain ⟨hCard, hScore⟩ := deadline_heads_agree_of_net hh hnet hQ hk hgk hgQ hready hp hpk hq hh'
      hs ht hy hz hMem hCS₀ hKeep₀
    have hImp := hrest y j q h hq hh' hs ht hy k p hk hp hpk
    have h5a := sharedViable_of_cast hh hQ hk hgQ hp hpk hq hh' ht hy
    have h5b := parentViable_of_cast_frameWindow_slot hh hwindow hQ hpos hlo hhi hq hh' ht hy
    have hSub := deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem
    have hExtra := extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy
    have hRoot := fun (_ : q.frame.F ∈ p.frame.tree) =>
      deadline_frames_root_inj hh.1 hQ hk hp hpk hq hh' hy
    have hFQ := deadline_cast_frame_ok hv hq hh'
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
    have hjc1 : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have hcut1 : r.2.cutTime (j + 1) = q.time := by
      simpa only [Model.Run.cutTime, hev] using het
    have hBound : BoundTree q.frame.tree := by
      have hKeepF := (tally_frame_retained r.2 hv y j (by omega) q hq).2
      have hBd := boundTree_erase
        (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y (j + 1))).2.1
      exact boundTree_iff.mpr fun C hC D hD => boundTree_iff.mp hBd C (hKeepF hC) D (hKeepF hD)
    obtain ⟨avail, hAdm⟩ := hh.2.1
    have hks : g ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC := by
      change g ≤ slotStart r k at hgk; change g ≤ 4 * r.1.ΔAC * k at hgk; linarith
    have hrs : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ 4 * r.1.ΔAC * k := by
      intro l _ hR
      obtain ⟨w, hw⟩ := Family.restart_event hv hR
      rw [evtTime_of_getElem hw]
      have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * k := by positivity
      exact (restart_event_le_gst_of_healthy hv hh.2.2 (List.mem_of_getElem? hw)).trans
        (max_le (by change g ≤ slotStart r k; exact hgk) h0)
    have hQh : slotStart r Q.slot ≤ r.2.horizon := (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
    have hAwake : r.2.point.AwakeOnClosed (r.2.key Q.proposer) (slotStart r k)
        (slotStart r (k + 1)) := by
      intro τ hτ hτd
      have hkQ : slotStart r (k + 1) = slotStart r Q.slot := by rw [hk]
      have hkk : slotStart r (k + 1) = slotStart r k + 4 * r.1.ΔAC := by
        simp only [slotStart, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact hh.2.2.2.1.2 _ τ (by linarith only [hgQ, hτ, hkQ, hkk])
        (le_trans hτd (hkQ ▸ hQh))
        (fun hf => hQ.2 (r.2.point.faultyAt_mono (by linarith only [hτd, hkQ, hΔ]) hf))
    exact ⟨hSub, hExtra, hRoot, h5a, h5b, hCard, hScore,
      deadline_proposer_resolved_or_empty hh hQ hk hp hpk (y := y) (j := j), hBV,
      fun A ap aq dp dq hA hCS hPL hCL hKeep hPd hQd => by
        have hOld := hImp A ap aq dp dq hA hCS hPL hCL hPd hQd
        obtain ⟨hLower, -, hslA, -, -, -, -, -, -, -, -, -, hRecA, -⟩ := castState_iff.mp hCS
        have hQuA : AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
            ((Family.params (Reads.atCut r y j)).slot q.time) Q := by
          rw [← hslA, hs]
          exact uniqueProposal_of_castReceipts (j := j + 1) hv hQ hjc1 (hcut1.symm ▸ hy)
            (hcut1.trans ht).le hRecA hMem
        obtain ⟨hSt', hCh, hEnd⟩ := deadlinePrefixCallbacksAt_iff.mp hPrefix k hk y j q h hq hh'
          hs hy ht p hp hpk A ap aq dp dq hA hCS hPd hQd hFQ hBound hQuA hBV
          (cast_fullLine_ready hwindow hh hnet hQ hpos hg0 hlo hhi hzQ y j q h hq hh' hs ht hy A
            hLower.2.2.1 hLower.2.2.2)
        obtain ⟨hFresh, hEmpty⟩ := deadline_split_callbacks hv hAdm.2.2.1 hAdm.2.2.2 hnet hQ hk hks
          (fun l hl hR => (hrs l hl hR).trans (by linarith only [hΔ])) hAwake
          hp hpk hq hh' hs ht hy hz hMem hBV hCS hPd hQd hSub hRoot h5a hScore
          (fun X hX hXs hXp hG => ⟨(hExtra X hX hXs hXp hG).1 A hA hKeep,
            (hExtra X hX hXs hXp hG).2⟩)
          (fun B C hB hC hBC hp' hCQ hd hBs hW =>
            hOld B C (hFQ.viableHeads_subset hB) hC hBC hp' hCQ hd hBs hW)
        obtain ⟨hP1, hP2⟩ := deadline_ptc_of_castState hh hnet hQ hk hq hh' hs ht hy hz hgk hCS hPL
        exact ⟨castLockLines hv hnc hQ hpos hHalf hq hh' hs ht hy hMem hA hCL
          hFast hSlow hcasts hKept,
          hSt', hCh, hEnd, hFresh, hOld, hEmpty, hP1, hP2⟩⟩
  -- strong induction over cast events: each cast sees the earlier ones target `Q`
  have hall : ∀ n, ∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < n →
      a.target = ⟨Q.root, .pending⟩ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; omega
    | succ n ih =>
      intro a ja hE has hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact ih a ja hE has hlt'
      · exact emitted_target_of_deadline_at hv hQ hpos hE has
          fun q h hq hh' hs hy ht => (deadline_cast_target_of_at hv hQ hq hh' hs ht
            (parts _ _ q h hq hh' hs ht hy ih)).1
  exact headsTargetProposal_iff.mpr fun a j hE has => hall (j + 1) a j hE has (Nat.lt_succ_self j)


open Classical in
/-- **Honest HEADs of a warm proposal's slot target it** inside a frame window, given the three lock
and prefix facts the seed used to supply: the older slow carry `hSlow` (over effective lock
targets), the recent fast locks `hFast` and the deadline prefix callbacks `hPrefix`. Supplied here:
membership, the cast witness, inclusion, the extra old blocks late, root injectivity, viable
ancestors, the older-split condition, the proposer tip's resolution, the cast floors below the
proposal (`cast_floor_below_proposal`), payload readiness for the cast witness
(`cast_fullLine_ready`), the proposal viable at the caster (`proposal_cast_viableHead`) and the cast
witness's lock lines (`castLockLines`, from `hFast` over effective lock targets, `hSlow`, the kept
demoted locks `hKept` and the earlier same-slot casts, by strong induction over cast events), the
score views (`deadline_heads_agree`), the fresh and EMPTY splits (`deadline_split_callbacks`) and
the PTC pair (`deadline_ptc_of_castState`), shared viability (5a, `sharedViable_of_cast`) and the
proposal's parent viable at the caster (5b, `parentViable_of_cast_frameWindow_slot`). The window is
report_follow's (`slotStart s₀` to `slotStart N + 2Δ`, warm margin `s₀ + 2k ≤ Q.slot`), and the
proposer's ready read is `readyRead_of_healthy` (the catch-up has elapsed by the warm margin). Per
cast, the older-split readiness is the named input `hrest` (item 10). -/
theorem heads_target_proposal_of_carries {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hSlow : OlderSlowCarryEff r Q) (hFast : FastLocksComparableEff r Q)
    (hPrefix : DeadlinePrefixCallbacks r i Q) (hKept : KeptDemotedLockBelow r Q)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id)) :
    HeadsTargetProposal r Q :=
  heads_target_proposal_of_carries_at hh hnet hwindow hg hQ hmarg hQN hSlow hFast
    (deadlinePrefixCallbacksAt_of_all hPrefix) hKept hrest

open Classical in
/-- **Honest HEADs of a warm proposal's slot target it** inside a frame window, from the early seed
`B` (an honest proposal of slot in `[s₀, s₀ + k]` whose HEADs target it):
`heads_target_proposal_of_carries` with the older slow carry `olderSlowCarry_of_window_status`,
the recent fast locks `fastLocksComparable_of_carry` (from `hBeacon`,
`olderFastStatusCarry_of_window` and `nextSlotFastCarry_of_window`) and the prefix callbacks
`deadline_prefix_of_frameWindow`. The status inputs are `statusDomainInput_writtenAny` and
`statusReadyInput_writtenAny` at the seed. Named inputs: the beacon carry `hBeacon` and, per cast,
the older-split readiness (`hrest`); both are supplied in `heads_target_proposal_of_frameWindow`. -/
theorem heads_target_proposal_of_window {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hwindow : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i' : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i' B)
    (hcastsB : HeadsTargetProposal r B) (hBs₀ : s₀ ≤ B.slot) (hBk : B.slot ≤ s₀ + ep.k)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hBeacon : OlderFastBeaconCarry r Q) (hKept : KeptDemotedLockBelow r Q)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id)) :
    HeadsTargetProposal r Q := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hk2 := ep.two_le_k
  have hBQ : B.slot + ep.k ≤ Q.slot := by omega
  have : Nonempty V := ⟨r.2.key Q.proposer⟩
  have hSD := statusDomainInput_writtenAny hh hnet hbH hwindow hg i' B hB hcastsB hBs₀ hBk
  obtain ⟨hσ1, hgσ, -, hCHB⟩ := seedFloor_of_window hh hg hBs₀
  have hSR := statusReadyInput_writtenAny hh hnet hbH hCHB hσ1 hgσ
  exact heads_target_proposal_of_carries hh hnet hwindow hg hQ hmarg hQN
    (olderSlowCarryEff_of_raw hv (olderSlowCarry_of_window_status hh hnet hbH hwindow hg
      (horizon_faults_below_intersection hh.2.2.2.1.1) hB hBs₀ hcastsB hQ (by omega) hBQ))
    (fastLocksComparableEff_of_raw hv hnc (fastLocksComparable_of_carry hv hnc hBeacon
      (olderFastStatusCarry_of_window hh hnet hbH hwindow hg hB hBs₀ hcastsB hSD hSR hQ (by omega)
        hBQ)
      (nextSlotFastCarry_of_window hh hnet hbH hwindow hg le_rfl hQ hmarg hQN
        ⟨i', B, hB, hcastsB, hBs₀, hBQ⟩)))
    (deadlinePrefixCallbacks_iff.mpr fun k hk y j q h hq hqh hhs hy p hp hpk A ap aq dp dq hA hCS
      hpd hqd hFrame hBound hQu hQV hReady =>
      deadline_prefix_of_frameWindow hh hnet hbH hwindow hg hB hBs₀ hcastsB hSD hSR hQ hk
        (by omega) hBQ hq hqh hhs hy hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hReady)
    hKept hrest

end Consensus.EpbsGoldilocks

end

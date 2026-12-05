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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` whose proposer read and deadline casts lie
in report_follow's frame window, from the deadline replay with the proposer's old tree included
in the caster's (`DeadlineCastInputsSubset`). The conjuncts with a supplier are discharged
here: the proposal in the cast frame (`proposal_mem_cast_frame`), the cast witness
(`castWitness_of_ready`), the guarded inclusion (`deadline_sub_cast_of_served`), root
injectivity (`deadline_frames_root_inj`), the caster's extra old blocks late (`extraOld_late`), the
proposer tree's viable ancestors
(`viableAncestor_mem`), and the older-split condition (`deadline_older_of_frameWindow`). The rest
are named inputs, in the exact shape of the replay's conjuncts. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **An honest HEAD of `Q`'s slot targets `⟨Q, PENDING⟩`** when the deadline casts at its own
event do: an early cast targets the unique block of its slot, PENDING
(`honest_heads_target_proposal` at one event). -/
private theorem emitted_target_of_deadline_at (hv : (epbsSystem ep V).Valid r) {i : Nat}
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

open Classical in
/-- **Honest HEADs of a warm proposal's slot target it** inside a frame window. Supplied here:
membership, the cast witness, inclusion, the extra old blocks late, root injectivity, viable
ancestors, the older-split condition, the proposer tip's resolution, the cast floors below the
proposal (`cast_floor_below_proposal`), payload readiness for the cast witness
(`cast_fullLine_ready`), the proposal viable at the caster (`proposal_cast_viableHead`) and the
cast witness's lock lines (`castLockLines`, from `hFast`, the older slow carry `hSlow` and the
earlier same-slot casts, by strong induction over cast events). Named inputs, per honest deadline
cast (`hrest`): caster-to-proposer viability on old blocks (5a), the proposal's parent viable at
the caster (5b), the score views, and the cast's prefix, split and PTC inputs (item 10; its
older split is readiness, from `NextBallotsAbove`). -/
theorem heads_target_proposal_of_window {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hwindow : FrameWindow r lo hi M top J) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot) (hlo : lo ≤ slotStart r Q.slot)
    (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi) (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (hFast : FastLocksComparable r Q)
    (hSlow : ∀ v n, n ≤ r.2.events.length → r.2.point.HonestAt v (r.2.cutTime n) →
      r.2.cutTime n < slotStart r Q.slot →
      ∀ l ∈ (Reads.atCut r v n).node.ac.locks, l.fast = false →
        Q.slot - (Family.params (Reads.atCut r v n)).k ≤ l.slot → l.slot + 2 ≤ Q.slot →
        RunExtends r l.target ⟨Q.root, .pending⟩)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, Q.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        p.heads.participants.card = q.heads.participants.card ∧
        (∀ Y ∈ p.frame.tree, Y.slot ≤ k →
          (q.frame.F ∈ p.frame.tree → p.frame.Anc q.frame.F Y) →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F Y) → ∀ s : Status,
            p.heads.score (Extends p.frame ⟨Y.root, s⟩) true =
              q.heads.score (Extends q.frame ⟨Y.root, s⟩) true) ∧
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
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
              (AC.splitCount sp A q.frame (sp.slot q.time) false C) dq A.holds id = ap.status) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot = k →
            directMajority C (AC.splitCount sp A q.frame (k + 1) false C) → dp ⟨C.root, .full⟩) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .empty →
            Extends p.frame ap ⟨C.root, .empty⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .full⟩ → C.slot < k → OlderFullWins q.frame q.heads C →
            ReadyPayload C P.holds P.sampled id) ∧
          (∀ C D, C ∈ q.frame.tree → D ∈ q.frame.tree → ChildBinds C D .full →
            Extends p.frame ap ⟨C.root, .full⟩ →
            Extends q.frame ⟨D.root, .pending⟩ ⟨Q.root, .pending⟩ →
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩) ∧
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v)) :
    HeadsTargetProposal r Q := by
  have hv := hh.1.1
  have hnc := hh.1.2
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hg0 : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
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
    have hz : q.time ≤ z := ht ▸ hzQ
    have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz
      (cast_floor_below_proposal hwindow hh hQ hlo hhi y j q h hq hh' hs ht hy)
    refine ⟨hMem, castWitness_of_ready hv hQ hq hh' hs ht hy hMem
      (cast_fullLine_ready hwindow hh hnet hQ hpos hg0 hlo hhi hzQ y j q h hq hh' hs ht hy),
      fun k p hk hp hpk => ?_⟩
    have hBV := proposal_cast_viableHead hwindow hh hnet hQ hpos hg0 hlo hhi hq hh' hs ht hy hz
    obtain ⟨h5a, h5b, hCard, hScore, hImp⟩ := hrest y j q h hq hh' hs ht hy k p hk hp hpk
    exact ⟨deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem,
      extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy,
      fun _ => deadline_frames_root_inj hh.1 hQ hk hp hpk hq hh' hy, h5a, h5b,
      viableAncestor_mem hh hQ hk hgQ hp hpk hq hh' ht hy,
      fun C hC _ _ _ hpv => Or.inl (deadline_older_of_frameWindow hh.1 hwindow hmargin hQ hk hp
        hpk hq hh' ht hy hlo hhi C hC hpv), hCard, hScore,
      deadline_proposer_resolved_or_empty hh hQ hk hp hpk (y := y) (j := j), hBV,
      fun A ap aq dp dq hA hCS hPL hCL hPd hQd =>
        ⟨castLockLines hv hnc hQ hpos hHalf hq hh' hs ht hy hMem hCL hFast hSlow hcasts,
          hImp A ap aq dp dq hA hCS hPL hCL hPd hQd⟩⟩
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

end Consensus.EpbsGoldilocks

end

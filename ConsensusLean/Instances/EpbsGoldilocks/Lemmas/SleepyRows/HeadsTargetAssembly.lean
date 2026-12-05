module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` whose proposer read and deadline casts lie
in report_follow's frame window, from the deadline replay with the proposer's old tree included
in the caster's (`DeadlineCastInputsSubset`). The conjuncts with a supplier are discharged
here: the proposal in the cast frame (`proposal_mem_cast_frame`), the cast witness
(`castWitness_of_ready`), the guarded inclusion (`deadline_sub_cast_of_served`), root
injectivity (`deadline_frames_root_inj`), the proposer tree's viable ancestors
(`viableAncestor_mem`), and the older-split condition (`deadline_older_of_frameWindow`). The rest
are named inputs, in the exact shape of the replay's conjuncts. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a warm proposal's slot target it** inside a frame window. Supplied here:
membership, the cast witness, inclusion, root injectivity, viable ancestors and the older-split
condition. Named inputs, per honest deadline cast: the cast floors below the proposal
(`hfloor`), payload readiness for the cast witness (`hReady`), and `hrest`: the caster's extra
old blocks late (lane A's `extraOld_late`), caster-to-proposer viability on old blocks (5a), the
proposal's parent viable at the caster (5b), the score views, the proposer tip's resolution,
the proposal viable at the caster, and the cast's lock, prefix, split and PTC inputs (item 10;
its older split is readiness, from `NextBallotsAbove`). -/
theorem heads_target_proposal_of_window {g z lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hnet : NetService r g z)
    (hwindow : FrameWindow r lo hi M top J) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hpos : 0 < Q.slot)
    (hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot) (hlo : lo ≤ slotStart r Q.slot)
    (hhi : slotStart r Q.slot + r.1.ΔAC ≤ hi) (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (hfloor : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length,
        Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q)
    (hReady : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let L := (Reads.atCut r y j).node.ac
      ∀ A : State (Fintype.card V), (∀ x ∈ L.envelopes, x ∈ A.envelopes) →
        (∀ x ∈ L.observations, x ∈ A.observations) →
        ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
          ReadyPayload C A.holds (fun E => ∃ τ < q.time,
            (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        (∀ X ∈ q.frame.tree, X.slot ≤ k → X ∉ p.frame.tree →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F X) →
          (∀ A, WalkInput sp q false A →
            (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
              (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
            Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (k + 1)) ≤
              A.targetStamp ⟨X.root, .pending⟩) ∧
          ∀ C ∈ q.frame.tree, C.slot = k + 1 → ¬ q.frame.Anc X C) ∧
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, Q.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        ScoreViewAgree p.heads q.heads ∧
        ((AC.walk sp (eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac) p.frame p.time true).2.1.status ≠ .pending ∨
          (∀ R ∈ p.frame.tree, ChildBinds R Q .empty → R ∈ p.frame.viableHeads ∨
            ∃ C ∈ p.frame.viableTree p.frame.tree, ChildBinds R C .empty)) ∧
        Q ∈ q.frame.viableHeads ∧
        let P := eraseState (proposalRead ep r i (r.2.key Q.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
            (∃ C ∈ q.frame.tree, C.root = l.target.root) →
            Extends q.frame l.target ⟨Q.root, .pending⟩) ∧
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
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hg0 : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  have hmargin := horizon_faults_below_intersection hh.2.2.2.1.1
  refine honest_heads_target_proposal_of_inputs hv hQ hpos
    (deadlineCastInputsSubset_of_parts hv hQ hpos fun y j q h hq hh' hs ht hy => ?_)
  have hz : q.time ≤ z := ht ▸ hzQ
  have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz
    (hfloor y j q h hq hh' hs ht hy)
  refine ⟨hMem, castWitness_of_ready hv hQ hq hh' hs ht hy hMem (hReady y j q h hq hh' hs ht hy),
    fun k p hk hp hpk => ?_⟩
  obtain ⟨hExtra, h5a, h5b, hView, hRes, hBV, hImp⟩ := hrest y j q h hq hh' hs ht hy k p hk hp hpk
  exact ⟨deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem, hExtra,
    fun _ => deadline_frames_root_inj hh.1 hQ hk hp hpk hq hh' hy, h5a, h5b,
    viableAncestor_mem hh hQ hk hgQ hp hpk hq hh' ht hy,
    fun C hC _ _ _ hpv => Or.inl (deadline_older_of_frameWindow hh.1 hwindow hmargin hQ hk hp hpk
      hq hh' ht hy hlo hhi C hC hpv), hView, hRes, hBV, hImp⟩

end Consensus.EpbsGoldilocks

end

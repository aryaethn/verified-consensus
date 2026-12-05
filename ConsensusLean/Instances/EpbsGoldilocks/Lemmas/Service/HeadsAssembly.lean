module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.HeadsDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSubset
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.HeadsTarget
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.HeadsTargetSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.DeadlineSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ExtraOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ProposerResolved
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CastProposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a post-drain honest proposal, without a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` of a slot at or after the drain slot `u`,
from the deadline replay with the proposer's old tree included in the caster's
(`DeadlineCastInputsSubset`), as in the frame-window assembly (`heads_target_proposal_of_window`)
with the window's suppliers replaced by drained ones: the cast floor (`deadlineCast_floor`),
payload readiness from it (`cast_fullLine_ready_of_floor`), and the proposal a viable head of the
cast frame (`proposal_mem_viableHeads_of_drained`). These take, at a deadline cast at event `j`,
that the earlier honest HEADs of `Q`'s slot extend `⟨Q, PENDING⟩` (`hEarlier`). The remaining
conjuncts are named inputs, in the exact shape of the replay's conjuncts. -/

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a post-drain honest proposal's slot target it**, given that at every honest
deadline cast of its slot the earlier honest HEADs of the slot extend `⟨Q, PENDING⟩`. Supplied
here: membership, the cast witness, inclusion, the extra old blocks late, root injectivity, viable
ancestors, the proposer tip's resolution, the cast floors below the proposal, payload readiness for
the cast witness and the proposal viable at the caster. Named inputs, per honest deadline cast
(`hrest`): caster-to-proposer viability on old blocks (5a), the proposal's parent viable at the
caster (5b), the older-split condition, the score views, and the cast's lock, prefix, split and
PTC inputs (item 10). -/
theorem heads_target_proposal_of_drained_earlier [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
    (hEarlier : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ c jc, jc < j → EmittedAt r c jc →
        r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 Q.slot) →
        c.slot = Q.slot → RunExtends r ⟨Q.root, .pending⟩ c.target)
    (hrest : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), Q.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key Q.proposer) i → p.kind = .proposer →
        (∀ X ∈ p.frame.tree, X.slot ≤ k → X ∈ q.frame.viableHeads → X ∈ p.frame.viableHeads) ∧
        (∀ R ∈ q.frame.tree, Q.parent = some R.root → R ∈ q.frame.viableHeads) ∧
        (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C Q →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
          ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
            q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
            q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
              q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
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
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc →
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
  have hΔ : 0 < r.1.ΔAC := r.1.ΔAC_pos
  have hL : (0 : Time) < 4 * r.1.ΔAC := by linarith
  have hk2 := ep.two_le_k
  have hgk := gstSlot_add_le_of_drained hD
  have hpos : 0 < Q.slot := by omega
  have hh : HealthyRun r g := ⟨⟨hv, hnc⟩, ⟨avail, hAdm⟩, hD.2.2.1⟩
  have hnet : NetService r g z := hD.2.2.2.1.1
  have hgQ : max g 0 + 4 * r.1.ΔAC ≤ slotStart r Q.slot := by
    have h1 := gst_le_of_drained hD
    have h2 : ((u - ep.k : Nat) : Time) + 1 ≤ (Q.slot : Time) := by
      exact_mod_cast (show u - ep.k + 1 ≤ Q.slot by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hL.le
    have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) := by positivity
    have hm : max g 0 ≤ 4 * r.1.ΔAC * ((u - ep.k : Nat) : Time) := max_le h1 h0
    change max g 0 + 4 * r.1.ΔAC ≤ 4 * r.1.ΔAC * (Q.slot : Time)
    linarith
  have hg0 : max g 0 ≤ slotStart r Q.slot := by linarith only [hgQ, hΔ]
  have floorAt : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      q.time = slotStart r Q.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      ∀ p < (eventLog r y j).length,
        Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r y j p).F Q := by
    intro y j q h hq hh' hs ht hy p _
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
    have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have hcut : r.2.cutTime (j + 1) = q.time := by
      simp only [Model.Run.cutTime, hev]; exact het
    exact (deadlineCast_floor hv hnc hD hAdm hQ hu hzQ hj (hcut ▸ hy) (hcut.trans ht).le
      (hEarlier y j q h hq hh' hs ht hy)).2 p
  refine honest_heads_target_proposal_of_inputs hv hQ hpos
    (deadlineCastInputsSubset_of_parts hv hQ hpos fun y j q h hq hh' hs ht hy => ?_)
  have hz : q.time ≤ z := ht ▸ hzQ
  have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz
    (floorAt y j q h hq hh' hs ht hy)
  refine ⟨hMem, castWitness_of_ready hv hQ hq hh' hs ht hy hMem
    (cast_fullLine_ready_of_floor hh hnet hQ hpos hg0 hzQ floorAt y j q h hq hh' hs ht hy),
    fun k p hk hp hpk => ?_⟩
  have hBV := proposal_mem_viableHeads_of_drained hv hnc hD hAdm hQ hu hq hh' ht hy hz
    (hEarlier y j q h hq hh' hs ht hy)
  obtain ⟨h5a, h5b, hOld, hCard, hScore, hImp⟩ := hrest y j q h hq hh' hs ht hy k p hk hp hpk
  exact ⟨deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem,
    extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy,
    fun _ => deadline_frames_root_inj hh.1 hQ hk hp hpk hq hh' hy, h5a, h5b,
    viableAncestor_mem hh hQ hk hgQ hp hpk hq hh' ht hy, hOld, hCard, hScore,
    deadline_proposer_resolved_or_empty hh hQ hk hp hpk (y := y) (j := j), hBV, hImp⟩

end Consensus.EpbsGoldilocks

end

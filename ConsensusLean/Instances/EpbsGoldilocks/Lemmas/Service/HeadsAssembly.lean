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
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.CastLockLines
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.ParentSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.DeadlineHeads
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.CatchUp
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalLockLines
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotDrained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a post-drain honest proposal, without a frame window

`HeadsTargetProposal r Q` for an honest proposal `Q` of a slot at or after the drain slot `u`,
from the per-cast deadline replay inputs (`DeadlineCastInputsAt`), by strong induction over cast
events as in the frame-window assembly (`heads_target_proposal_of_window`), with the window's
suppliers replaced by drained ones: the cast floor (`deadlineCast_floor`), payload readiness from
it (`cast_fullLine_ready_of_floor_at`), the proposal a viable head of the cast frame
(`proposal_mem_viableHeads_of_drained`), and the cast witness's lock lines (`castLockLines`, with
`FastLocksComparable` from `fastLocksComparable_of_drained_run`). Each takes, at a deadline cast
at event `j`, that the honest HEADs of `Q`'s slot emitted before `j` target `⟨Q, PENDING⟩`, which
the induction supplies. The remaining conjuncts are named inputs, in the exact shape of the
replay's conjuncts. -/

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

/-- **Honest HEADs of a post-drain honest proposal's slot target it.** Supplied here:
membership, the cast witness, inclusion, the extra old blocks late, root injectivity, viable
ancestors, the proposer tip's resolution, the cast floors below the proposal, payload readiness for
the cast witness, the proposal viable at the caster, the proposal's parent viable at the caster
(5b, `parentViable_of_cast_drained`) and the cast witness's lock lines; the earlier
same-slot casts by strong induction over cast events; caster-to-proposer viability on old blocks
(5a, `sharedViable_of_cast`). Named inputs: the older slow carry (`hSlow`, as in
`castLockLines`), and per honest deadline cast (`hrest`) the older-split
condition and the cast's prefix and split inputs (item 10). The score views (item 7) are
`deadline_heads_agree_of_net`, the PTC inputs `deadline_ptc_of_castState`. -/
theorem heads_target_proposal_of_drained [Nonempty V] (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR z : Time} {u : Nat}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Admissible ep r avail) {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hu : u ≤ Q.slot) (hzQ : slotStart r Q.slot + r.1.ΔAC ≤ z)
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
        (∀ C ∈ q.frame.tree, C.slot < k → q.frame.Anc C Q →
          (q.frame.F ∉ p.frame.tree → q.frame.Anc p.frame.F C) →
          ForkChoice.parentViable p.frame C → ForkChoice.parentViable q.frame C ∨
            q.heads.participants.card < 2 * q.heads.score (Extends q.frame ⟨C.root, .full⟩) true ∨
            q.heads.score (Extends q.frame ⟨C.root, .full⟩) true <
              q.heads.score (Extends q.frame ⟨C.root, .empty⟩) true) ∧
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
            dq ⟨C.root, .empty⟩ → dp ⟨C.root, .empty⟩)) :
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
  obtain ⟨s, i₀, hs1, hi₀, hDQ, hQH, hcut, hpy, hzi⟩ :=
    proposal_setup_of_drained hv hnc hD hQ hu (by linarith)
  have hFast := fastLocksComparable_of_drained_run hv hnc hDQ hAdm hQ.1 hs1 hi₀ hQH hcut hpy hzi
  classical
  have hHalf : 2 * ((r.2.sel (.c1 Q.slot)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) r.2.horizon).card < min (Fintype.card V) ep.headSeats := by
    have hFk := committeeHonestHalf_of_healthy_gst hv hh.2.2 (σ := Q.slot)
      (by change g ≤ slotStart r Q.slot; linarith only [hg0, le_max_left g 0])
    refine committeeHonestHalf_iff.mp hFk Q.slot le_rfl ?_
    exact (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
  -- the proposer is ready at the proposal
  have hready : ReadyRead ep r (r.2.key Q.proposer) (evtTime r i) := by
    have hti : evtTime r i = slotStart r Q.slot := proposed_evtTime hQ.1
    have hgs : g ≤ slotStart r s := (gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u - ep.k ≤ s by omega)) hL.le)
    have hAw := deadline_proposer_awake hh hQ hs1 hgs
    have hHor : slotStart r Q.slot ≤ r.2.horizon :=
      (hv.in_horizon _ (List.mem_of_getElem? hQ.1.1)).2
    have hQt : slotStart r Q.slot = slotStart r (s + 1) := by rw [hs1]
    refine readyRead_of_healthy hh.2.2 ⟨?_, ?_, ?_, ?_⟩ ?_
    · rw [hti]; change (0 : Time) ≤ 4 * r.1.ΔAC * (Q.slot : Time); positivity
    · rw [hti]; exact hHor
    · exact fun hf => hQ.2 (r.2.point.faultyAt_mono (by rw [hti]; linarith) hf)
    · intro w h1 h2
      refine hAw w ?_ ?_
      · have : slotStart r s ≤ slotStart r (s + 1) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.le_succ s) hL.le
        rw [hti, hQt] at h1; linarith
      · rw [hti, hQt] at h2; exact h2
    · -- the catch-up has elapsed: `ts(Q)` is many slots after `max g 0`
      have hc : (epbsSystem ep V).cDur (epbsContract ep) r = 19 * r.1.ΔAC := rfl
      rw [hc, hti]
      set m := ((max g 0) / (4 * r.1.ΔAC)).toNat
      have hm0 : 0 ≤ max g 0 / (4 * r.1.ΔAC) := Int.ediv_nonneg (le_max_right g 0) hL.le
      have hm1 : max g 0 < (max g 0 / (4 * r.1.ΔAC) + 1) * (4 * r.1.ΔAC) :=
        Int.lt_ediv_add_one_mul_self _ hL
      have hm2 : ((m : Nat) : Time) = max g 0 / (4 * r.1.ΔAC) := Int.toNat_of_nonneg hm0
      have hm3 : ((m + 12 : Nat) : Time) ≤ (Q.slot : Time) := by exact_mod_cast (by omega)
      have hm4 := mul_le_mul_of_nonneg_left hm3 hL.le
      push_cast at hm4
      rw [hm2] at hm4
      change max g 0 + 19 * r.1.ΔAC + 1 ≤ 4 * r.1.ΔAC * (Q.slot : Time)
      rw [add_mul, one_mul, mul_comm (max g 0 / (4 * r.1.ΔAC))] at hm1
      rw [mul_add] at hm4
      generalize 4 * r.1.ΔAC * (max g 0 / (4 * r.1.ΔAC)) = d at hm1 hm4
      have h1Δ : (1 : Time) ≤ r.1.ΔAC := hΔ
      have h48 : 4 * r.1.ΔAC * 12 = 48 * r.1.ΔAC := by
        rw [mul_comm 4 r.1.ΔAC, mul_assoc, mul_comm r.1.ΔAC]; rfl
      rw [h48] at hm4
      linarith
  -- the replay inputs at one cast, given the earlier same-slot casts
  classical
  have parts : ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V))
      (hq : q ∈ Reads.talliesAt r y j) (hh' : q.emittedHead = some h) (hs : h.slot = Q.slot)
      (ht : q.time = slotStart r Q.slot + r.1.ΔAC) (hy : r.2.point.HonestAt y q.time),
      (∀ a ja, EmittedAt r a ja → a.slot = Q.slot → ja < j → a.target = ⟨Q.root, .pending⟩) →
      DeadlineCastInputsAt r i Q y j q h := by
    intro y j q h hq hh' hs ht hy hcasts
    have hEarlier : ∀ c jc, jc < j → EmittedAt r c jc →
        r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.signer ∈ r.2.sel (.c1 Q.slot) →
        c.slot = Q.slot → RunExtends r ⟨Q.root, .pending⟩ c.target := fun c jc hjc hc _ _ hcs => by
      rw [hcasts c jc hc hcs hjc]
      exact ⟨Q, hQH, .refl⟩
    obtain ⟨ev, hev, het⟩ := cast_event r hv hq hh'
    have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
    have hcutj : r.2.cutTime (j + 1) = q.time := by
      simp only [Model.Run.cutTime, hev]; exact het
    have floor := (deadlineCast_floor hv hnc hD hAdm hQ hu hzQ hj (hcutj ▸ hy)
      (hcutj.trans ht).le hEarlier).2
    refine deadlineCastInputsAt_of_parts hv hQ hpos hq hh' hs ?_
    have hz : q.time ≤ z := ht ▸ hzQ
    have hMem := proposal_mem_cast_frame hh hnet hQ hpos hg0 hq hh' ht hy hz (fun p _ => floor p)
    have hW := castWitness_of_ready hv hQ hq hh' hs ht hy hMem
      (cast_fullLine_ready_of_floor_at hh hnet hQ hpos hg0 hzQ hq hh' hs ht hy
        (fun p _ => floor p))
    refine ⟨hMem, hW, fun k p hk hp hpk => ?_⟩
    obtain ⟨A0, -, hCS0, -, -, -, -, -, -, hKeep0, -⟩ := hW
    have h5b := parentViable_of_cast_drained hh hD hu hAdm (hi₀ ▸ hQ) hs1 hQH (hi₀ ▸ hcut)
      (hi₀ ▸ hpy) hzQ hcasts hq hh' hs ht hy hMem
    have hBV := proposal_mem_viableHeads_of_drained hv hnc hD hAdm hQ hu hq hh' ht hy hz hEarlier
    obtain ⟨hOld, hImp⟩ := hrest y j q h hq hh' hs ht hy k p hk hp hpk
    have hgk : g ≤ slotStart r k := (gst_le_of_drained hD).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show u - ep.k ≤ k by omega)) hL.le)
    obtain ⟨hCard, hScore⟩ := deadline_heads_agree_of_net hh hnet hQ hk hgk hgQ hready hp hpk hq
      hh' hs ht hy hz hMem hCS0 hKeep0
    exact ⟨deadline_sub_cast_of_served hh hnet hQ hk hg0 hp hpk hq hh' hs ht hy hz hMem,
      extraOld_late hh hQ hk hgQ hp hpk hq hh' ht hy,
      fun _ => deadline_frames_root_inj hh.1 hQ hk hp hpk hq hh' hy,
      sharedViable_of_cast hh hQ hk hgQ hp hpk hq hh' ht hy, h5b,
      viableAncestor_mem hh hQ hk hgQ hp hpk hq hh' ht hy, hOld, hCard, hScore,
      deadline_proposer_resolved_or_empty hh hQ hk hp hpk (y := y) (j := j), hBV,
      fun A ap aq dp dq hA hCS hPL hCL hPd hQd =>
        have hptc := deadline_ptc_of_castState hh hnet hQ hk hq hh' hs ht hy hz hgk hCS hPL
        let ⟨i2, i3, i4, i5, i6, i7⟩ := hImp A ap aq dp dq hA hCS hPL hCL hPd hQd
        ⟨castLockLines hv hnc hQ hpos hHalf hq hh' hs ht hy hMem hCL hFast hSlow hcasts,
          i2, i3, i4, i5, i6, i7, hptc.1, hptc.2⟩⟩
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

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposerCoverSleepy
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.OlderEventCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposerLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalFinalized
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.SlottedConfirmation
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Transfer.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Earlier events are compatible with a held Sleepy proposal

The pieces of the first-violation induction that makes every event before a slot's deadline casts
compatible with the slot's ready, held proposal `C` (slot `s + 1`), without the read inputs:
for an honest confirmation `x` of label at most `s` before `ts(s + 1)`, when every earlier event is
compatible with `C`,

* `olderEvent_cover_of_sleepy`: `x`'s block is an old block of the proposer's read frame, and a
  cover of the proposer's slot-`s` view outnumbers the rest (the ready honest seats for a label
  below `s`, the optimistic supporters for label `s`);
* `olderEvent_domain_of_sleepy`: every node of the proposer's frame above `x` is in its walk
  domain;

`proposerStatusCover_of_sleepy` then puts `⟨C, PENDING⟩` above `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The proposer's walk domain contains the line above an earlier confirmation.** -/
theorem olderEvent_domain_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hfirst : ∀ z, EventWithin r j z → CompatibleNodes r z ⟨C.root, .pending⟩) :
    ∀ w, Extends (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i
        (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node)) w x →
      AC.domain (Family.params (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
        (eraseState (proposalRead ep r i (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)).node.ac)
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node))
        (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
          (4 * r.1.ΔAC * C.slot)).node)).tree w := by
  sorry

/-- **Every event before a deadline cast of a held proposal's slot is compatible with it**, when
the earlier honest casts of the slot target `⟨C, PENDING⟩`: by induction on the first violation,
labels below `C`'s slot through `proposerStatusCover_of_sleepy`, labels of `C`'s slot through
their supporters. -/
theorem deadline_events_compatible (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {j : Nat} (hjl : j < r.2.events.length) (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC)
    (hc : ∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < j →
      a.target = ⟨C.root, .pending⟩) :
    ∀ x, EventWithin r j x → CompatibleNodes r x ⟨C.root, .pending⟩ := by
  have hv := hrun.1.1
  have hnc := hrun.1.2
  have hΔ := r.1.ΔAC_pos
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hpos := Proposed.slot_pos hC
  obtain ⟨s, hs⟩ : ∃ s, C.slot = s + 1 := ⟨C.slot - 1, by omega⟩
  have hHP : HonestProposal r i C := by
    refine ⟨hC, ?_⟩
    change r.2.point.HonestAt _ (4 * r.1.ΔAC * C.slot + r.1.ΔAC)
    rw [← Proposed.evtTime_eq hC]
    exact hhold
  have hil : i < r.2.events.length := (List.getElem?_eq_some_iff.mp hC.1).1
  have hPcut : HonestCut r (r.2.key C.proposer) (i + 1) :=
    ⟨hil, fun hf => hhold (r.2.faultyAt_mono
      (show evtTime r i ≤ evtTime r i + r.1.ΔAC by linarith) hf)⟩
  have hcutI : HonestCut r (r.2.key C.proposer) i :=
    ⟨hil.le, fun hf => hPcut.2 (r.2.point.faultyAt_mono
      (hlaws.cutTime_mono i (i + 1) (Nat.le_succ i) hil) hf)⟩
  have hCH := honestBlocks_of_cut hv hPcut (proposal_held_after hv hnc hHP hpos)
  have hFC := finalized_runExtends_proposal hv hnc hC hpos hCH hcutI
  have hFroot : (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node).F.root =
      (Reads.atCut r (r.2.key C.proposer) i).node.fg.F.root := by
    have h := proposalRead_fg_eq_atCut r (r.2.key C.proposer) i s
    rw [← hs] at h
    exact congrArg (fun st => st.F.root) h
  -- strong induction over the event index: the first incompatible event does not exist
  suffices H : ∀ n, n ≤ j → ∀ x, EventWithin r n x → CompatibleNodes r x ⟨C.root, .pending⟩ from
    H j le_rfl
  intro n
  induction n with
  | zero => rintro _ x ⟨_, k, _, hk, _⟩; omega
  | succ n ih =>
  intro hn x ⟨w, k, p, hk, hw, hconf⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact ih (by omega) x ⟨w, k, p, hlt, hw, hconf⟩
  have hfirst := ih (by omega)
  obtain ⟨t, hz⟩ := confirmedEvent_iff_exists_slot.mp hconf
  have hkj : evtTime r k ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC :=
    (Family.evtTime_le_evtTime hv (by omega) hjl).trans hj
  have hlab := event_label_le r hv hz
  have hCs : (C.slot : Time) = (s : Time) + 1 := by rw [hs, Nat.cast_succ]
  rcases Nat.lt_or_ge s t with hst | hts
  · -- a label of `C`'s slot: an earlier honest HEAD of the slot supports it
    have htC : t = C.slot := by
      by_contra hne
      have : ((C.slot + 1 : Nat) : Time) ≤ t := Nat.cast_le.mpr (by omega)
      push_cast at this
      nlinarith
    have hkl := hz.event_lt_length
    obtain ⟨-, n', -, c, -, hcE, hn', hcs, hzc⟩ := hz.sleepy_supporter_index hrun hsvc hw
      (hlaws.cutTime_le_horizon (k + 1) hkl)
    have h1 := hc c n' hcE (hcs.trans htC) (by omega)
    rw [h1] at hzc
    exact Or.inl hzc
  -- an older label: the confirmation is before the proposal
  have hkC : evtTime r k ≤ 4 * r.1.ΔAC * C.slot := by
    have hts' : (t : Time) ≤ s := Nat.cast_le.mpr hts
    rcases (slottedConfirmation_time hv hz).2 with h2 | h2
    · rw [hCs]; nlinarith
    · have ht1 : t + 1 ≤ s := by
        by_contra hne
        have : (s : Time) ≤ t := Nat.cast_le.mpr (by omega)
        rw [h2, hCs] at hkj
        push_cast at hkj
        nlinarith
      have : ((t + 1 : Nat) : Time) ≤ s := Nat.cast_le.mpr ht1
      rw [h2, hCs]
      nlinarith
  by_cases hxF : RunExtends r x ⟨(Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node).F.root, .pending⟩
  · rw [hFroot] at hxF
    exact Or.inl (runExtends_trans hxF hFC)
  obtain ⟨hxΦ, hcov⟩ :=
    olderEvent_cover_of_sleepy hrun hsvc hfr hC hs hready hhold hw hz hts hkC hfirst hxF
  have hxΦ' : ∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
      (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root := by
    obtain ⟨B, hB, hBr, -⟩ := hxΦ
    exact ⟨B, hB, hBr⟩
  have hLocks := proposerLocks_comparable_of_sleepy hrun hsvc hfr hC hready hhold hw hz hkC hxΦ'
  have hDom := olderEvent_domain_of_sleepy hrun hsvc hfr hC hs hready hhold hw hz hts hkC hfirst
  exact Or.inl (runExtends_of_proposerStatusCover hv hnc hC hpos hCH hcutI
    (proposerStatusCover_of_sleepy hrun hsvc hC hs hready hhold hxΦ hcov hLocks hDom))

end Consensus.EpbsGoldilocks

end

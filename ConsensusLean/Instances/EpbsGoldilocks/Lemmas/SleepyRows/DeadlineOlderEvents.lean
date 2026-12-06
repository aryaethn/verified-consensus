module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ProposerCoverSleepy

/-! # Earlier events are compatible with a held Sleepy proposal

The pieces of the first-violation induction that makes every event before a slot's deadline casts
compatible with the slot's ready, held proposal `C` (slot `s + 1`), without the read inputs:
for an honest confirmation `x` of label at most `s` before `ts(s + 1)`, when every earlier event is
compatible with `C`,

* `olderEvent_cover_of_sleepy`: `x`'s block is an old block of the proposer's read frame, and every
  honest HEAD of slot at least `s` cast by `ts(s + 1)` extends `x` (the supporters' visibility at
  the slot-`s` freeze);
* `olderEvent_domain_of_sleepy`: every node of the proposer's frame above `x` is in its walk
  domain;
* `proposerFloor_below_prevSlot_sleepy`: the proposer's finalized block is below every honest
  slot-`s` HEAD's target.

`proposerStatusCover_of_sleepy` then puts `⟨C, PENDING⟩` above `x`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **An earlier confirmation is in the proposer's frame and below the previous slot's HEADs.** -/
theorem olderEvent_cover_of_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    {y : V} {j p t : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    (hx : SlottedConfirmation r y j p t x) (ht : t ≤ s)
    (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot)
    (hfirst : ∀ z, EventWithin r j z → CompatibleNodes r z ⟨C.root, .pending⟩) :
    (∃ B ∈ (eraseFrame (Goldilocks.Node.frame (proposalRead ep r i (r.2.key C.proposer)
        (4 * r.1.ΔAC * C.slot)).node)).tree, B.root = x.root ∧ B.slot < C.slot ∧
      (x.status ≠ .pending → B.slot + 1 < C.slot)) ∧
    ∀ a k, EmittedAt r a k → s ≤ a.slot →
      r.2.cutTime (k + 1) ≤ 4 * r.1.ΔAC * C.slot → RunExtends r x a.target := by
  sorry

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

/-- **The proposer's finalized block is below the previous slot's honest HEADs.** -/
theorem proposerFloor_below_prevSlot_sleepy (hrun : SleepyRun r)
    (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hC : Proposed ep r i C) (hs : C.slot = s + 1)
    (hready : ReadyRead ep r (r.2.key C.proposer) (evtTime r i))
    (hhold : r.2.point.HonestAt (r.2.key C.proposer) (evtTime r i + r.1.ΔAC))
    (hfirst : ∀ z, EventWithin r i z → CompatibleNodes r z ⟨C.root, .pending⟩) :
    ∀ a j, EmittedAt r a j → a.slot = s →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon →
      ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r (r.2.key C.proposer) i).node.fg.F B := by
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
    {j : Nat} (hj : evtTime r j ≤ 4 * r.1.ΔAC * C.slot + r.1.ΔAC)
    (hc : ∀ a ja, EmittedAt r a ja → a.slot = C.slot → ja < j →
      a.target = ⟨C.root, .pending⟩) :
    ∀ x, EventWithin r j x → CompatibleNodes r x ⟨C.root, .pending⟩ := by
  sorry

end Consensus.EpbsGoldilocks

end

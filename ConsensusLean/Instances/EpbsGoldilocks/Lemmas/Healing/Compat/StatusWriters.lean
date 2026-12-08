module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusDrained
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CommitteeHalf

/-! # The status carry with the fast first-successor cover from the writers

`statusCarryStep_of_drained_admissible` and `statusCarry_all_of_drained_admissible`
(StatusDrained.lean) with two inputs discharged: the fast sources' first-successor cover
`StatusFirstCountFast` from a writing read of each fast source (`statusFirstCountFast_of_writers`),
and the committee fault bound `CommitteeHonestHalf` from Healthy at slots from the GST's on
(`committeeHonestHalf_of_healthy_gst`). The caller fact for both is `g ≤ ts σ`. The named inputs
left are `StatusDomainInput` and `SlowFirstRead`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The status carry step in a drained admissible run, the fast cover from the writers.** -/
theorem statusCarryStep_of_drained_writers (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q) (hQc : StatusCutSource r Q) {σ : Nat}
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H) (hDom : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    StatusCarryStep r Q z :=
  have hF := committeeHonestHalf_of_healthy_gst hv hD.2.2.1 hgσ
  statusCarryStep_of_drained_admissible hv hnc hD hAdm hC hS hQc hF hσ hA hQh hH1 hDom hSlow
    (statusFirstCountFast_of_writers hv hnc hD hF hgσ hσ hQn hW) hQg (fun L n h => (hQn L n h).2)
    hBA hFB

/-- **Every later honest ballot above a FULL or EMPTY source's beacon extends the source**, in a
drained admissible run, the fast cover from the writers (`statusCarry_all`). -/
theorem statusCarry_all_of_drained_writers (hv : (epbsSystem ep V).Valid r) [Nonempty V]
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {avail : PayloadId → Time → Prop}
    (hAdm : Relayed r avail) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hS : RefinedSameSlot r Q) (hQc : StatusCutSource r Q) {σ : Nat}
    (hgσ : g ≤ 4 * r.1.ΔAC * σ) (hσ : ∀ L n, Q L n → σ ≤ L.slot)
    {H : Nat} (hA : AttSourcedByLock r Q H)
    (hQh : ∀ l n, Q l n → HighAt r H l.target.root) (hH1 : 1 ≤ H) (hDom : StatusDomainInput r Q z)
    (hSlow : SlowFirstRead r Q z)
    (hW : ∀ L n, Q L n → L.fast = true →
      ∃ v j q x, WrittenBy r L n v j q x ∧ FastWriter r L v j q)
    (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQn : ∀ L n, Q L n → n ≤ r.2.events.length ∧ r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B) :
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → L.slot < c.slot →
      BallotAbove r L.target.root c → RunExtends r L.target c.target :=
  statusCarry_all (statusCarryStep_of_drained_writers hv hnc hD hAdm hC hS hQc hgσ hσ hA hQh hH1
    hDom hSlow hW hQg hQn hBA hFB)

end Consensus.EpbsGoldilocks

end

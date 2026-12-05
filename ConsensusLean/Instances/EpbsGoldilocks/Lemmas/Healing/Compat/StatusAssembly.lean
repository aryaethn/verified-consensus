module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RegularSource
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusAnchor

/-! # The status carry in a drained run

`StatusCarried` (Refined.lean) in a drained run, from the remaining named inputs: the anchor and
the domain of the recorded walk (`StatusAnchorInput`, `StatusDomainInput`), the cover at the first
successor (`StatusFirstCover`), the sampled line and FULL-domain retention (`StatusLineSampled`,
`StatusFullRetained`), the beacon carry of later honest ballots and the readers' finalized blocks
below the honest targets. The honest view majority is discharged (`honestViewMajority_of_drained`,
ReadMajority.lean), as is `RegularCounted` (`regularCounted_of_drained`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`RegularCounted` holds in a drained run.** -/
theorem regularCounted_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) : RegularCounted r g z :=
  regularCounted_of_majority hv hnc (honestReadMajority_of_drained hv hnc hD)

/-- **`StatusCarried` in a drained run** from the remaining named inputs. -/
theorem statusCarried_of_drained (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hFin : StatusFinalCase r Q z) (hA : StatusAnchorInput r Q z) (hDom : StatusDomainInput r Q z)
    (hFirst : StatusFirstCover r Q z) (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B)
    (hLS : StatusLineSampled r Q z) (hRet : StatusFullRetained r Q z) :
    StatusCarried r Q z :=
  have hW := statusWalkInput_of_parts hv hA hDom
  statusCarried_of_statusCast hv hnc hC hFin (statusCast_of_parts hW
    (statusCoverInput_of_views hv hnc (honestViewMajority_of_drained hv hnc hD) hFirst hQg
      hQz hBA hFB) (statusReadyInput_of_lineSampled hLS hRet))

/-- **`StatusCarried` in a drained run, the anchor from the voter's locks**: as
`statusCarried_of_drained`, with the anchor input replaced by `StatusLockNoSplit`
(`statusAnchorGood_of_locks`). -/
theorem statusCarried_of_drained_noSplit (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g aR : Time} {u : Nat} {z : Time}
    (hD : DrainedAt ep r g aR u z) {Q : Lock → Nat → Prop} (hC : RefinedCountedBefore r Q)
    (hFin : StatusFinalCase r Q z) (hP : CastLockProvenance r) (hN : StatusLockNoSplit r Q z)
    (hDom : StatusDomainInput r Q z)
    (hFirst : StatusFirstCover r Q z) (hQg : ∀ L n, Q L n → g ≤ 4 * r.1.ΔAC * L.slot)
    (hQz : ∀ L n, Q L n → r.2.cutTime n ≤ z)
    (hBA : ∀ L n, Q L n → r.2.cutTime n ≤ z → ∀ b j', EmittedAt r b j' →
      r.2.cutTime (j' + 1) ≤ z → L.slot < b.slot → BallotAbove r L.target.root b)
    (hFB : ∀ L n, Q L n → ∀ v j s, L.slot < s → r.2.point.HonestAt v (r.2.cutTime (j + 1)) →
      ∀ a j', EmittedAt r a j' → a.slot = s → ∀ B ∈ HonestBlocks r, B.root = a.target.root →
        Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j + 1)).node.fg.F B)
    (hLS : StatusLineSampled r Q z) (hRet : StatusFullRetained r Q z) :
    StatusCarried r Q z :=
  have hW := statusWalkInput_of_good (statusAnchorGood_of_locks hv hP hN) hDom
  statusCarried_of_statusCast hv hnc hC hFin (statusCast_of_parts hW
    (statusCoverInput_of_views hv hnc (honestViewMajority_of_drained hv hnc hD) hFirst hQg
      hQz hBA hFB) (statusReadyInput_of_lineSampled hLS hRet))

end Consensus.EpbsGoldilocks

end

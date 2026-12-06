module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # The ballot carry of the proposer's anchor lock

The input `hCarry` of `cast_through_of_honest_carry`: every horizon-honest ballot of the cast's
previous slot extends the target of the proposer's anchor lock `L`. It splits into the
beacon-level carry `BallotAbove r L.target.root c` (from `highCarry_of_drained` for a high fast
lock, D1's seed for a non-high fast one, SC's `ballotAbove_of_slow` for a slow one) and, for a
FULL or EMPTY target, the status carry (Refined's `statusCarry_all` conclusion). A PENDING target
needs only the beacon carry (`runExtends_pending_of_anc`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **The ballot carry from its beacon and status parts.** In a valid run without excuse, a lock
target `x` is extended by a ballot `c` above `x`'s root, when `x` is PENDING or the status carry
holds for `c`. -/
theorem runExtends_of_ballotAbove (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {x : Node} {c : HeadVote (Fintype.card V)}
    (hBA : BallotAbove r x.root c)
    (hStatus : x.status ≠ .pending → RunExtends r x c.target) : RunExtends r x c.target := by
  by_cases hx : x.status = .pending
  · obtain ⟨R, hR, hRr, T, hT, hTr, hRT⟩ := ballotAbove_iff.mp hBA
    have h := runExtends_pending_of_anc (honestChildBinds hv hnc) hR hRT c.target.status
    have hx' : (⟨R.root, .pending⟩ : Node) = x := by
      obtain ⟨xr, xs⟩ := x
      change xs = .pending at hx
      rw [hRr, hx]
    have hc' : (⟨T.root, c.target.status⟩ : Node) = c.target := by rw [hTr]
    rwa [hx', hc'] at h
  · exact hStatus hx

/-- **The honest ballot carry of a slow lock**, in the exact conclusion forms of SC's suppliers:
`hBA` is `ballotAbove_of_slow`'s conclusion (every later emitted ballot by `z` is above `L`'s
root) and `hExact`, needed only for a FULL or EMPTY target, is `slowStatus_of_not_high`'s (non-high
`L`) or Refined's `statusCarry_all` conclusion for a high family holding `L`. -/
theorem honestCarry_of_slow (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {z : Time} {s : Nat} {L : Lock} (hLs : L.slot < s)
    (hBA : ∀ b j, EmittedAt r b j → r.2.cutTime (j + 1) ≤ z → L.slot < b.slot →
      BallotAbove r L.target.root b)
    (hExact : L.target.status ≠ .pending → ∀ b j, EmittedAt r b j →
      r.2.cutTime (j + 1) ≤ z → L.slot < b.slot → RunExtends r L.target b.target)
    (hjz : ∀ c j, EmittedAt r c j → c.slot = s → r.2.cutTime (j + 1) ≤ z) :
    ∀ c j, EmittedAt r c j → c.slot = s →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → RunExtends r L.target c.target :=
  fun c j hc hcs _ => runExtends_of_ballotAbove hv hnc (hBA c j hc (hjz c j hc hcs) (hcs ▸ hLs))
    (fun hst => hExact hst c j hc (hjz c j hc hcs) (hcs ▸ hLs))

end Consensus.EpbsGoldilocks

end

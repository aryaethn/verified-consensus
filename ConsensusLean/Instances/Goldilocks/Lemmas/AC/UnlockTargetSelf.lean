module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain

public section

/-! # Goldilocks AC: when `unlock` leaves a lock in place

`unlockTarget(Φ, V, s, B)` is the deepest ancestor `B'` of `B` in the tree with
`2 · |opponents(Φ, V, s, B')| < committeeSize`, or `Φ.F`. So:

* `unlockTarget_eq_self`: if `B` has fewer than half the committee as opponents, the target is `B`;
* `unlockTarget_eq_self_of_subset`: the same when the opponents lie in a set smaller than
  half the committee.

`opponents` contains the equivocators of `V.votes`, and `V` is arbitrary, so a hypothesis
`∀ V, unlockTarget sp Φ V s B = B` can hold only for `B = Φ.F` in general (a view where every
validator equivocates has no block with few opponents). -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {Φ : Frm sp.n FGP}

/-- **`unlock` keeps a block with few opponents.** If `B` is in the tree and fewer than half of
the committee oppose `B` in `V` against the slot-`s` votes, then `unlockTarget` of `B` is `B`. -/
private theorem unlockTarget_eq_self (hΦ : FrameOK Φ) (V : View sp.n) (s : Int) {B : Blk sp.n FGP}
    (hB : B ∈ Φ.tree) (hopp : 2 * (opponents sp Φ V s B).ncard < sp.committeeSize) :
    unlockTarget sp Φ V s B = B :=
  Anc.antisymm hΦ.coherent (unlockTarget_anc sp hΦ V s hB).2
    (anc_unlockTarget_of_few hΦ hB .refl hopp)

/-- `unlockTarget_eq_self` when the opponents of `B` in `V` lie in a set `O` with
`2 · |O| < committeeSize`. -/
theorem unlockTarget_eq_self_of_subset (hΦ : FrameOK Φ) (V : View sp.n) (s : Int)
    {B : Blk sp.n FGP} (hB : B ∈ Φ.tree) {O : Set (Fin sp.n)}
    (hO : opponents sp Φ V s B ⊆ O) (hOn : 2 * O.ncard < sp.committeeSize) :
    unlockTarget sp Φ V s B = B :=
  unlockTarget_eq_self hΦ V s hB
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard hO O.toFinite)) hOn)

end Consensus.Goldilocks.AC

end

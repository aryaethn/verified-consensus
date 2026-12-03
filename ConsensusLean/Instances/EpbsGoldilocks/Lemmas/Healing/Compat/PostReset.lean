module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

/-! # Compatibility of post-reset fast locks -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Post-reset honest fast locks are pairwise compatible and compatible with `x`, in
every honest frame that names the nodes compared. `g` is the drain's GST. -/
def PostResetFastCompatible (r : (epbsSystem ep V).Run) (g : Time) (x : Node) : Prop :=
  ∀ v i w j z k,
    r.2.point.HonestAt v (r.2.cutTime i) → r.2.point.HonestAt w (r.2.cutTime j) →
    r.2.point.HonestAt z (r.2.cutTime k) →
    ∀ l ∈ (Reads.atCut r v i).node.ac.locks, ∀ l' ∈ (Reads.atCut r w j).node.ac.locks,
    l.fast = true → l'.fast = true →
    (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l.slot → (g / (4 * r.1.ΔAC)).toNat + 3 ≤ l'.slot →
    let Φ := eraseFrame (Goldilocks.Node.frame (Reads.atCut r z k).node)
    (∃ X ∈ Φ.tree, X.root = l.target.root) → (∃ Y ∈ Φ.tree, Y.root = l'.target.root) →
    (∃ Z ∈ Φ.tree, Z.root = x.root) →
    (Extends Φ l.target l'.target ∨ Extends Φ l'.target l.target) ∧
    (Extends Φ l.target x ∨ Extends Φ x l.target)

/-- **Named hypothesis: every vote counted by an honest optimistic lock is in that node's
resolved support.** Whenever an honest node's optimistic selection on its tallied view returns
`x`, the three-quarter test also passes on the resolved part of that view. Today
`optimisticSelect` counts held ballots, while `AC.unlock` counts only resolved ones and
equivocators: a held FULL ballot whose envelope never arrives, or a ballot on a non-PENDING status
of its own slot's beacon, is counted by the first and never by the second. If the selection's
test reads `actual Φ { V with held := V.support } x`, this holds by the selection's own
specification. -/
def ActualResolved (r : (epbsSystem ep V).Run) : Prop :=
  ∀ v i, ∀ q ∈ Reads.talliesAt r v i, r.2.point.HonestAt v q.time → q.kind = .optimistic →
    let sp := Family.params (Reads.atCut r v i)
    ∀ (joined : Prop) (veto : Node → Prop) x,
      Confirmation.optimisticSelect sp q.frame q.time joined veto q.heads = some x →
      3 * sp.committeeSize ≤
        4 * (Confirmation.actual q.frame { q.heads with held := q.heads.support } x).card

end Consensus.EpbsGoldilocks

end

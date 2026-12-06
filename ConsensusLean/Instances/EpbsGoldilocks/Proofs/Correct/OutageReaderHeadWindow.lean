module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.OutageReaderObligations

/-! # The in-window outage reader head

The raw head at a post-recovery read cut extends the source read `a` when the scored
declaration's voting deadline is inside the arming window: the walk follows a strict, unique,
resolved majority above `a` (`headReadAtCut_extends_of_majority`). Every honest ballot of the
scored slot is cast by its deadline and served, with its block, strictly before the support
cutoff, so it is held and resolved at the cut; counting at the read time, the participants are
ready holders or outage opponents with fewer opponents than holders, and each holder's cast
extends `a` by the slot-indexed carry (`OutagePostWindowCarry`; at the first restored slot
through its awake clause, from readiness at the cast deadline). The anchor comparison, the
domain along the anchor-to-`a` path and the split clause are the named input
`OutageReaderHeadDomain`. -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks Goldilocks.AC ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Named input: the raw head's anchor and domain at a post-recovery read cut.** Above the
floor, `a` is comparable with the read cut's anchor, every node between the anchor and `a` is in
the walk domain, and every non-PENDING split on that path is of an earlier slot (a fresh FULL
split held) — the non-majority conditions of `headReadAtCut_extends_of_majority`. -/
def OutageReaderHeadDomain (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (r : (epbsSystem ep V).Run) {avail T b₀ b₁ x y t},
    CleanRun r → Admissible ep r avail → OutagePolicy r T b₀ b₁ →
    ACServiceBefore r b₀ → PostStopService r b₁ → ReadyRead ep r x T →
    b₁ + 9 * r.1.ΔAC ≤ t → ReadyRead ep r y t →
    let k := ((epbsSystem ep V).trace r).endCut t
    let a := confirmedRead r x T
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    let s := sp.slot L.time
    let an := AC.anchor sp L.node.ac Φ L.time
    Extends Φ ⟨Φ.F.root, .pending⟩ a →
    (Extends Φ a an ∨ Extends Φ an a) ∧
      (∀ u, Extends Φ an u → Extends Φ u a → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      (∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ an ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ a → C.slot < s ∧
          (s = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C))

end Consensus.EpbsGoldilocks.Correct

end

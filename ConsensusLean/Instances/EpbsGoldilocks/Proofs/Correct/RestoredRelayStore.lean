module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCastService

/-! # An honestly held early line is in the restored caster's call store

A block held by an honest node at a cut by `ts s + 2Δ`, above the call store's finalized block,
is relayed by post-stop service to the slot-`(s + 1)` caster at a cut before its cast, so it is in
the caster's call store (as inside `restored_line_stamped_of_early_held`). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Relay into the call store.** -/
theorem relay_into_store {r : (epbsSystem ep V).Run} (clean : CleanRun r)
    {b₁ : Time} (post : PostStopService r b₁) {v : HeadVote (Fintype.card V)} {i p s : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i)
    (hqv : q.emittedHead = some v) (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (slot : v.slot = s + 1) (restore : b₁ ≤ 4 * r.1.ΔAC * s + r.1.ΔAC)
    {D : Beacon (Fintype.card V)} {x : V} {k : Nat} (hk : k ≤ r.2.events.length)
    (hx : r.2.point.HonestAt x (r.2.cutTime k)) (hDk : D ∈ (Reads.atCut r x k).node.fg.tree)
    (hkt : r.2.cutTime k ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC)
    (hFD : Goldilocks.Anc (HonestBlocks r) (fgBeforeCall r (r.2.key v.signer) i p).F D) :
    D ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree := by
  sorry

end Consensus.EpbsGoldilocks.Correct

end

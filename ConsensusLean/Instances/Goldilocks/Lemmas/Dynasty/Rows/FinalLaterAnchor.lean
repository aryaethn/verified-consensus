module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAssembly
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalAnchorOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalHead
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A high post-drain designated block is below every later honest proposal

A post-drain designated block `B` at slot `u`, high at an honest store, lies below a high
origin written before any slot `x ≥ u + 2` (`final_anchor_high_origin`), and every honest
post-drain proposal passes such origins (`final_high_origin_below_proposal_head`). So the
honest proposal at `x` extends `B` (`final_later_proposal_above`). Applied to the last anchor
of one query window and the first anchor of a later query's window, it places the earlier
window's anchors below the later captured anchor. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

set_option backward.isDefEq.respectTransparency false in
/-- **A later honest proposal extends a high post-drain designated block.** For the reset `a`
of a final query, a designated block `B` proposed at a post-drain slot `u`, honest one delay
later and high at an honest store, is an ancestor of every honest own proposal at a slot
`x ≥ u + 2` within the query's deadline. -/
theorem final_later_proposal_above (Q : FinalQueryAt S A V cfg M) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    {u : Nat} (hR : Healing.drainTime Q.params a ≤ Q.params.ts u)
    (hgu : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts u)
    {B : AsChainShape.Blk Q.params} (hBs : B.slot = u)
    {z : Fin (Fintype.card V)} {q k : Nat}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace z q k B)
    (hta : Q.trace.time k = Q.params.ts u)
    (hdes : z = NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn u)
    (hz : Q.run.2.key z ∉ Q.run.2.faultyAt (Q.params.ts u + Q.params.Δ))
    {w : Fin (Fintype.card V)} {c : Nat}
    (hw : Q.run.2.key w ∉ Q.run.2.faultyAt (Q.trace.time c))
    (hcb : Q.trace.time c ≤ Q.deadline) (hBw : B ∈ (Q.trace.state w c).fg.tree)
    (hhigh : Healing.Growing.HZ Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      Q.gst + 1 ≤ ((Q.trace.state w c).fg.σ B.root).h)
    {x : Nat} {p : Fin (Fintype.card V)} {kX qX : Nat} {X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (hoX : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p qX (qX + 1) X)
    (htX : Q.trace.time (qX + 1) = Q.params.ts x) (hcut : Q.params.ts x ≤ Q.deadline)
    (hx : u + 2 ≤ x) :
    Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B X := by
  have hux : Q.params.ts u + 8 * Q.params.Δ ≤ Q.params.ts x := by
    have h := (AC.ts_le_iff Q.params).mpr (show ((u + 2 : Nat) : Int) ≤ (x : Int) by
      exact_mod_cast hx)
    simp only [AC.ACParams.ts] at h ⊢
    push_cast at h
    linarith
  have hΔ := Q.params.toParams.hΔ
  have hcov := final_deep_cover Q.toHealthyQueryAt ha
  have horig := final_anchor_high_origin Q.toHealthyQueryAt ha hcov hR hgu (by linarith) hBs ho
    hta hdes hz hw hcb hBw hhigh hx
  exact final_anc_of_duty_head Q hpX hoX htX hcut (by linarith)
    (fun hp hu _ _ _ hc hcall hdh hti hib =>
      final_high_origin_below_proposal_head Q.toHealthyQueryAt ha hp hc hcall hdh hti hib)
    horig

end Consensus.Goldilocks.Dynasty.FinalProgress
end

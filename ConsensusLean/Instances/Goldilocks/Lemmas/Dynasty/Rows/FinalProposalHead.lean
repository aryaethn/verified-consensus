module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProposalPasses
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalSourceCover

public section

/-! # Earlier high origins below a post-reset proposal head at the final query -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- **Every earlier high origin is below a bounded honest proposal head** at the final
query, after its reset. The deep cover through the deadline comes from the reset
(`final_deep_cover`), and the passage from `final_high_origin_below_proposal_head_of_cover`. -/
theorem final_high_origin_below_proposal_head (Q : HealthyQueryAt S A V cfg M cap) {a : Time}
    (ha : Healing.Growing.IsReset Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst a)
    {p : Fin (Fintype.card V)} {i u : Nat}
    (hpH : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time i))
    {ell : ACLabel (goldilocksNode Q.params)}
    {d : DutyHead (Fintype.card V) (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))}
    {pay : AC.Payload (Fintype.card V)}
    (hci : Q.trace.projAC.CallAt p i ell) (hcall : ell.call = .proposal)
    (hd : (AC.acProposal Q.params (Q.trace.projAC.state p i) ell.frame
      (Q.trace.time i)).2 = some (d, pay))
    (hti : Q.trace.time i = Q.params.ts u) (hib : Q.trace.time i ≤ Q.deadline) :
    ∀ O, (∃ x r l, Healing.Growing.HighOrigin Q.trace
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst x r l O ∧
        Q.trace.time r < Q.params.ts u) →
      Anc (Q.trace.HonestBlocksAt (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}))
        O d.head :=
  final_high_origin_below_proposal_head_of_cover Q (final_deep_cover Q ha) hpH hci hcall hd
    hti hib

end Consensus.Goldilocks.Dynasty.FinalProgress
end

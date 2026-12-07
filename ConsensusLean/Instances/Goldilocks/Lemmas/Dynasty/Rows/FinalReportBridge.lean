module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalWarmParent
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalReportPassage

public section

/-! # Honest reports below a later proposer's held parent -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)}

/-- An honest report `C` above a warm ancestor in a frame window from `ts s₀` is
held by a later honest proposer at its own acceptance and is a store ancestor of
the proposal's parent. -/
theorem final_report_parent_bridge (Q : FinalQueryAt S A V cfg M)
    {s₀ u N m x : Nat} {hi : Time} {top : Prop} {J B C X : Blk Q.params}
    (hdl : hi ≤ Q.deadline)
    (win : Generic.FrameWindow Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) (Q.params.ts s₀) hi m top J)
    (hm : AC.gbar Q.gst + 4 * Q.params.Δ ≤ Q.params.ts s₀)
    (hwarm : s₀ + 2 * Q.params.k ≤ u) (hN : Q.params.ts N + Q.params.Δ ≤ hi)
    {y : Fin (Fintype.card V)} {i : Nat}
    (hy : Q.run.2.key y ∉ Q.run.2.faultyAt (Q.trace.time i))
    (hrep : Generic.ReportAt Q.trace y i C) (hBs : B.slot = u)
    (hBC : Anc (Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B C)
    (hihi : Q.trace.time i ≤ hi) (ht : Q.trace.time i < Q.params.ts x) (hxN : x ≤ N)
    {p : Fin (Fintype.card V)} {kX q : Nat}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (htq : Q.trace.time (q + 1) = Q.params.ts x) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ C ∈ st.toStore.tree ∧ st.toStore.Anc C P := by
  refine final_warm_parent_ancestry Q hpX ho htq fun ellp d pay hcp hcall hd => ?_
  obtain ⟨_, _, _, _, _, _, htime, _⟩ := (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  refine final_report_later_proposal_head Q hdl win hm hwarm hN hy hrep hBs hBC hihi ht hxN
    ?_ hcp hcall (htime.trans htq) hd
  rw [htime, htq]
  intro hfa
  apply hpX.honest
  exact Q.run.2.faultyAt_mono
    (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
        rw [Q.params.slotTime_eq]
        exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hfa

end Consensus.Goldilocks.Dynasty.FinalProgress
end

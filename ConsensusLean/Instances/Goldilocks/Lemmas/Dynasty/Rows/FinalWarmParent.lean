module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.FGProjection
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.ACRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Healing.Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTraceInput
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroCoherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions

public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

set_option backward.isDefEq.respectTransparency false in
private theorem parent_ancestry_of_global (Q : HealthyQueryAt S A V cfg M cap)
    {p : Fin (Fintype.card V)} {q : Nat} {B X : Blk Q.params}
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (hp : Q.run.2.key p ∉ Q.run.2.faultyAt (Q.trace.time (q + 1)))
    (hglobal : ∀ ell d pay, Q.trace.projAC.CallAt p q ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p q) ell.frame
        (Q.trace.time q)).2 = some (d, pay) →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B d.head) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  intro st pr hpr
  let policy := fun n => (cfg.policies M n).toFGPolicy
  obtain ⟨ell, hc, hcall, hf, _, _, _, hfg, d, pay, hd, hX⟩ :=
    (Compose.ownProposalAt_iff _ _ _ _ _ _).mp ho
  have hr := projectedTrace_acRun S policy Q.run.2 Q.hn Q.valid rfl Q.noCollision
  have hPhi := Simulation.nativeACTrace_frame_ok S policy Q.run.2 Q.hn
    ((Simulation.nativeACTrace_callAt S policy Q.run.2 Q.hn _ _ _).mpr
      ((projectedTrace_callAt S policy Q.run.2 Q.hn _ _ _).mp hc))
  have hstate : Q.trace.projAC.state p q = (Q.trace.state p q).ac := by
    rw [projectedTrace_projAC, projectedTrace_ac_state]
  have hd' : (AC.acProposal Q.params (Q.trace.projAC.state p q)
      ell.frame (Q.trace.time q)).2 = some (d, pay) := by rwa [hstate]
  have hD := AC.acProposal_head_mem hPhi hd'
  rw [hf, Node.frame_eq, Goldilocks.Store.toFrame_tree] at hD
  have hDpre : d.head ∈ st.toStore.tree := by
    have h := hfg ▸ hD.1
    change d.head ∈ (Q.trace.state p (q + 1)).fg.tree at h
    rw [projectedTrace_state, Simulation.project_eq] at h
    exact h
  have hpar : X.parent = some d.head.root := by rw [hX, Goldilocks.Node.mkBlock]
  have hanc := hglobal ell d pay (Compose.projAC_callAt.mpr hc) hcall hd'
  have sub : st.toStore.tree ⊆ Q.trace.HonestBlocksAt
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) := by
    intro C hC
    refine ⟨p, q + 1, Q.trace.time (q + 1), hr.localRun.time_nonneg _,
      fun j hj => hr.localRun.time_mono hj.le, hp, ?_⟩
    rw [projectedTrace_state, Simulation.project_eq]
    exact hC
  have hlocal := store_lift_ancestry
    (Simulation.nativeTrace_store_reachable S policy Q.run.2 Q.hn p (q + 1)) sub
    (Simulation.projectedTrace_honest_blocks_root_injective S policy Q.run.2 Q.hn
      Q.valid Q.noCollision) hanc hDpre
  refine ⟨d.head, hDpre, Option.some.inj (hpar.symm.trans hpr), ?_, hlocal⟩
  by_cases he : B = d.head
  · exact he ▸ hDpre
  · exact (hlocal.mem he).1

/-- Conditional transport of the warm proposal's global ancestry into the
actual later proposal's held parent, at the acceptance pre-state. `hglobal`
is charged only at the proposal call's own duty head. -/
theorem final_warm_parent_ancestry (Q : HealthyQueryAt S A V cfg M cap)
    {x : Nat} {p : Fin (Fintype.card V)} {kX q : Nat}
    {B X : Blk Q.params}
    (hpX : Generic.HonestProposal Q.trace
      (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})
      (NodeAsChainShape.CanonicalTrace.runProposer Q.run.2 Q.hn) x p kX X)
    (ho : Compose.OwnProposalAt (Goldilocks.Simulation.dgOf Q.run.2.hash S.genesisRoot)
      Q.trace p q (q + 1) X)
    (ht : Q.trace.time (q + 1) = Q.params.ts x)
    (hglobal : ∀ ell d pay, Q.trace.projAC.CallAt p q ell → ell.call = .proposal →
      (AC.acProposal Q.params (Q.trace.projAC.state p q) ell.frame
        (Q.trace.time q)).2 = some (d, pay) →
      Anc (Q.trace.HonestBlocksAt
        (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t})) B d.head) :
    let st := ((Simulation.nativeTrace S
      (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn).state p (q + 1)).fg
    ∀ pr, X.parent = some pr →
      ∃ P ∈ st.toStore.tree, P.root = pr ∧ B ∈ st.toStore.tree ∧ st.toStore.Anc B P := by
  apply parent_ancestry_of_global Q ho
  · rw [ht]
    intro hf
    apply hpX.honest
    exact Q.run.2.faultyAt_mono
      (by change Q.params.ts x ≤ Q.params.toParams.slotTime x + Q.params.Δ
          rw [Q.params.slotTime_eq]
          exact le_add_of_nonneg_right Q.params.toParams.hΔ.le) hf
  · exact hglobal

end Consensus.Goldilocks.Dynasty.FinalProgress
end

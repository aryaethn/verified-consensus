module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.Obligations
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.NativeRowDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ACService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedBlockService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Obligations.SignGap
import ConsensusLean.Lemmas.Tactic.Linarith
public section
namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape
variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- Assemble native service from the exact transport clauses. Signed-row delivery
and delay bounds follow from the final query and the actual release gap. -/
theorem final_service_of_transport (Q : HealthyQueryAt S A V cfg M cap) :
    let H := fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}
    let hold : Time := (A.releaseGap : Time) * Q.run.1.ΔAC
    let ΔF := Q.run.1.ΔFG + hold
    (∀ x i m, x ∈ H (Q.trace.time i) → Q.trace.SendOrAdmitAt x i m →
      ∀ y j, y ∈ H (Q.trace.time j) → Q.trace.IsCall y j →
      Q.trace.deadline y j (max (Q.trace.time i) Q.gst) Q.params.Δ ≤ Q.trace.time j →
      Q.trace.MsgDeliveredBy y j (Q.trace.time i) (max (Q.trace.time i) Q.gst) m) →
    (∀ x i B, x ∈ H (Q.trace.time i) → Q.trace.AcceptAt x i B ∨ Q.trace.OwnBlockAt x i B →
      ∀ y j, y ∈ H (Q.trace.time j) → Q.trace.IsCall y j →
      Q.trace.deadline y j (max (Q.trace.time i) Q.gst) Q.params.Δ ≤ Q.trace.time j →
      Q.trace.BlockDeliveredBy y j (Q.trace.time i) (max (Q.trace.time i) Q.gst) B) →
    (∀ x i B, x ∈ H (Q.trace.time i) → Q.trace.AcceptAt x i B → Q.gst ≤ Q.trace.time i →
      ∀ y j, y ∈ H (Q.trace.time j) → Q.trace.IsCall y j →
      Q.trace.deadline y j (max (Q.trace.time i) Q.gst) Q.params.Δ ≤ Q.trace.time j →
      Anc (Q.trace.HonestBlocksAt H) (Q.trace.state y j).fg.F B →
      Q.trace.BlockAcceptedBy y j (max (Q.trace.time i) Q.gst) B) →
    Generic.Service Q.trace H Q.gst ΔF Q.run.2.horizon hold := by
  intro H hold ΔF message block relay
  refine ⟨?_, message, block, relay, ?_, ?_⟩
  · have hh : 0 ≤ hold := mul_nonneg (Nat.cast_nonneg _) Q.run.1.ΔAC_pos.le
    have := Q.run.1.ΔFG_pos
    dsimp only [ΔF]
    linarith
  · intro x i att hx hs hsource y j hy hj hb hd
    have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
      (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1
    apply Simulation.signed_row_service_psync S _ Q.run.2 Q.hn Q.valid
      (Obligations.releaseGapAt_of_assumptions A (Model.pubOf Q.run.1) Q.hn)
      hnet hx hs ?_ hy hj hb ?_ hd
    · intro hR
      apply hsource i le_rfl hs rfl
      intro he
      have hpos : 0 < (A.releaseGap : Time) := by exact_mod_cast Nat.pos_of_ne_zero hR
      have : 0 < hold := mul_pos hpos Q.run.1.ΔAC_pos
      exact this.ne' he
    · intro _ v t ht htj hv
      exact Q.healthy.2.1.2 v t ht (htj.trans hb) hv
  · have := Q.run.1.ΔFG_pos
    dsimp only [ΔF]
    linarith

/-- All transport fields come from native execution. In particular block
delivery includes own-block sources without a reader-horizon premise. -/
theorem final_service (Q : HealthyQueryAt S A V cfg M cap) :
    Generic.Service Q.trace (fun t => {y | Q.run.2.key y ∉ Q.run.2.faultyAt t}) Q.gst
      (Q.run.1.ΔFG + (A.releaseGap : Time) * Q.run.1.ΔAC) Q.run.2.horizon
      ((A.releaseGap : Time) * Q.run.1.ΔAC) := by
  have hnet : Q.run.2.log.PSync Q.run.2.point Q.gst :=
    (Model.sysOf_delivers_iff Q.run.2 _ _ _).mp Q.healthy.1
  apply final_service_of_transport Q
  · intro x i m hx hm y j hy hj hd
    apply Simulation.projectedTrace_message_service S _ Q.run.2 Q.hn Q.valid hnet
      x i m ?_ hm y j ?_ hj hd
    · rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff]
      exact fun hf => hx (Q.run.2.faultyAt_mono (min_le_left _ _) hf)
    · rw [NodeAsChainShape.CanonicalTrace.mem_honestKeysAt_iff]
      exact fun hf => hy (Q.run.2.faultyAt_mono (min_le_left _ _) hf)
  · intro x i B hx hs y j hy hj hd
    exact Simulation.projectedTrace_block_service S _ Q.run.2 Q.hn Q.valid Q.noCollision
      hnet hx hs y j hy hj hd
  · exact Simulation.projectedTrace_relay S _ Q.run.2 Q.hn Q.valid Q.noCollision hnet

end Consensus.Goldilocks.Dynasty.FinalProgress
end

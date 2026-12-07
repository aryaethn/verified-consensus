module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Rows.FinalProgress
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedRun
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.Run

public section

/-! # The signing frontier of a final query

Before any time, the signed attestations of a run have bounded heights: a run has finitely many
labelled cuts in a bounded interval, and a signing cut carries one attestation. This supplies
the signing-frontier input of the final reset rows. -/

namespace Consensus.Goldilocks.Dynasty.FinalProgress
open Shape Goldilocks.AsChainShape

variable {S : Setup} {A : ContractAssumptions S} {V : Type} [Fintype V] [DecidableEq V]
  {cfg : AsChainShape.AdapterConfig V} {M : Valset.Policy (Valset.Slot V)} {cap : Capability}

/-- The height of the attestation a cut signs, or `0`. -/
private def signedHeight {P : Params} {Ac : NodeAC P} (tr : RunTrace Ac) (j : Nat) : Nat :=
  match tr.label j with
  | some (.fg (.attest _ (some a))) => a.h
  | _ => 0

/-- Signed heights are bounded before any time `T` when a bounded interval holds finitely many
labelled cuts. -/
private theorem sign_heights_bounded {P : Params} {Ac : NodeAC P} {tr : RunTrace Ac} {T : Time}
    (hfin : {i | tr.label i ≠ none ∧ tr.time i ≤ T}.Finite) :
    ∃ hfront : Nat, ∀ y j att, tr.SignAt y j att → tr.time j < T → att.h ≤ hfront := by
  obtain ⟨hfront, hb⟩ := (hfin.image (signedHeight tr)).bddAbove
  refine ⟨hfront, fun y j att ⟨src, hc⟩ hjT => hb ⟨j, ⟨?_, hjT.le⟩, ?_⟩⟩
  · rw [hc.2]
    exact Option.some_ne_none _
  · simp only [signedHeight, hc.2]

/-- **The signing frontier of a final query**: past any time `T₀` there is a time `T'` before
which every signed attestation, honest or not, has a bounded height. -/
theorem final_sign_frontier (Q : HealthyQueryAt S A V cfg M cap) (T₀ : Time) :
    ∃ (T' : Time) (hfront : Nat), (∀ y j att, Q.run.2.key y ∉ Q.run.2.faultyAt
        (max (Healing.cutZ Q.params.toParams Q.gst) (Q.trace.time j)) →
      Q.trace.SignAt y j att → Q.trace.time j < T' → att.h ≤ hfront) ∧ T₀ < T' := by
  have hrun := Simulation.projectedTrace_goldilocksRun S
    (fun n => (cfg.policies M n).toFGPolicy) Q.run.2 Q.hn Q.valid Q.noCollision
  obtain ⟨hfront, h⟩ := sign_heights_bounded (hrun.finite (T₀ + 1))
  exact ⟨T₀ + 1, hfront, fun y j att _ hs hj => h y j att hs hj, lt_add_one T₀⟩

end Consensus.Goldilocks.Dynasty.FinalProgress

end

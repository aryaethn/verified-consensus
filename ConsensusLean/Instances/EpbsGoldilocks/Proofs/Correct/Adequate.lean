module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Model.Adequate

public section

namespace Consensus.EpbsGoldilocks.Correct

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- Restriction leaves external admission and prefix reads unchanged. The only extra
requirement for coverage is admissibility of the chosen injected executions. -/
theorem adequate_of_injected
    (admissible : ∀ {E : Env V} (base : Run (epbsFamily ep) E) (g : Time),
      let r := base.injectGST g envelopeObservations
      r.ExecutionValid → ¬r.HashCollision → Admissible ep ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩)) :
    Adequate ep V := by
  refine ⟨(sysOf_adequate (epbsProgress ep V) rfl).admits, ?_, ?_⟩
  · rintro p hp ⟨key, sel⟩ hs g
    obtain ⟨base, ht, hk, hsel, hv, hn, he⟩ := exists_injected_run (ep := ep) p hp key sel hs g
    let r := base.injectGST g envelopeObservations
    have hext : (epbsProgress ep V).ext ⟨p.env, r⟩ = (key, sel) := Prod.ext hk hsel
    refine ⟨⟨p.env, r⟩, ⟨hv, _, admissible base g hv hn⟩, hn, ht, sysOf_eagerFrom r he, ?_, ?_⟩
    · change ∀ π c s t, (epbsProgress ep V).holds π c s t p (key, sel) →
        (epbsProgress ep V).holds π c s t r.point ((epbsProgress ep V).ext ⟨p.env, r⟩)
      rw [hext, ht]
      exact fun _ _ _ _ h => h
    · change ∀ t, (epbsProgress ep V).selected p.env ((epbsProgress ep V).ext ⟨p.env, r⟩) t =
        (epbsProgress ep V).selected p.env (key, sel) t
      rw [hext]
      exact fun _ => rfl
  · rintro ⟨E, r⟩ ⟨hv, a, ha⟩ b hb0 hb
    obtain ⟨hP, hview, hlog, hexc⟩ := r.truncate_prefix (O := epbsSchema) hv b
    refine ⟨⟨E, r.truncate b⟩, ⟨r.truncate_valid hv hb0 hb, a, admissible_truncate r hv ha hb⟩,
      hP, hview, hlog, hexc, ?_, ?_⟩
    · change ∀ π c s t, t ≤ b → (epbsProgress ep V).holds π c s t r.point (r.key, r.sel) →
        (epbsProgress ep V).holds π c s t (r.truncate b).point
          ((r.truncate b).key, (r.truncate b).sel)
      intro π c s t _ h
      rw [Run.truncate_eq]
      exact (epbsProgress ep V).shrink hb h
    · change ∀ t, (epbsProgress ep V).selected E ((r.truncate b).key, (r.truncate b).sel) t =
        (epbsProgress ep V).selected E (r.key, r.sel) t
      rw [Run.truncate_eq]
      exact fun _ => rfl

/-- Assemble the schedule's admissibility clauses. The protocol-specific obligations
left by injection are the HEAD oracle and the local release samples. -/
theorem injected_admissible_of_head_and_own {E : Env V} (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (head : let r := base.injectGST g envelopeObservations
      HeadOracle ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩))
    (own : let r := base.injectGST g envelopeObservations
      ∀ v i t o P, r.SendsAt v i t → o ∈ r.releasesAt i →
        o.msg = .data (.ac (.envelope P)) →
        ∃ u, (envelopePayload P, u) ∈ (Reads.atCut ⟨E, r⟩ v (i+1)).node.ac.observations) :
    let r := base.injectGST g envelopeObservations
    Admissible ep ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩) := by
  refine ⟨injected_ptcOracle base g hv, head, injected_service_of_own base g hv ?_,
    injected_sampleSound base g hv⟩
  intro r v i t o x P B hs ho hx hm hb
  rw [payloadId_of_binds hb]
  exact injected_carried_samples base g hv own v i t o x P hs ho hx hm

end Consensus.EpbsGoldilocks.Correct

end

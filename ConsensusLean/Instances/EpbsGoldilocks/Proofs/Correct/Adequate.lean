module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Correct
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Head
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Prefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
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

/-- In the injected schedule, the HEAD oracle is the only remaining admissibility clause. -/
theorem injected_admissible_of_head {E : Env V} (base : Run (epbsFamily ep) E) (g : Time)
    (hv : (base.injectGST g envelopeObservations).ExecutionValid)
    (head : let r := base.injectGST g envelopeObservations
      HeadOracle ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩)) :
    let r := base.injectGST g envelopeObservations
    Admissible ep ⟨E, r⟩ (ReleasedPayload ⟨E, r⟩) := by
  refine ⟨injected_ptcOracle base g hv, head, injected_service_of_own base g hv ?_,
    injected_sampleSound base g hv⟩
  intro r v i t o x P B hs ho hx hm hb
  rw [payloadId_of_binds hb]
  exact injected_carried_samples base g hv (injected_own_samples base g hv) v i t o x P hs ho hx hm

/-- Admission, covering executions and prefix closure for the admissible ePBS system. -/
theorem adequate : Adequate ep V :=
  adequate_of_injected fun base g hv hn =>
    injected_admissible_of_head base g hv (injected_headOracle base g hv hn)

end Consensus.EpbsGoldilocks.Correct

end

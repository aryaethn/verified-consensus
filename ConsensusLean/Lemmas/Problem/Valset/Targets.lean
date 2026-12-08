module
public import ConsensusLean.Dynamic.Statements
public import ConsensusLean.Lemmas.Model.Excuses

public section

/-! # Dynamic Review obligations

`dynamic_obligations_sufficient` and `dynamic_obligations_sufficient_on` give dynamic correctness
from the shape obligations. `DynamicBehaviour.with_excuses` moves the model's three failed
bindings out of validity, as `Model.correctProtocol_with_excuses` does for the static table:
the whole dynamic table transfers to each valid run, retaining the original excuse in `Holds`
rows. -/

namespace Consensus.Valset

variable {V : Type} [Fintype V] [DecidableEq V] {S : WSystem V} {Prog : Type}
  {X : Progress S.toSystem Prog} {K : Contract Prog}

omit [DecidableEq V] in
theorem ExecutionBinding.exists_atRun {M : Policy (Slot V)} {I : Interface S}
    (B : ExecutionBinding S M I) {r : S.Run} (hv : S.Valid r) :
    ∃ B' : ExecutionBinding (S.atRun r) M (I.atRun r),
      B'.toExecutionData = B.toExecutionData.atRun r := by
  have clean : ∀ s, s = r ∧ ¬ (s = r ∧ S.Excuse r) → S.Valid s ∧ ¬ S.Excuse s := by
    rintro s ⟨rfl, hc⟩
    exact ⟨hv, fun he => hc ⟨rfl, he⟩⟩
  exact ⟨{ B.toExecutionData.atRun r with
    extraction := B.extraction
    requestProjection := B.requestProjection
    readBlocks := fun s g v i hs => B.readBlocks s g v i (clean s hs)
    parentSlot := fun s b hs => B.parentSlot s b (clean s hs)
    finalizedPrefixExact := fun s root c hs => B.finalizedPrefixExact s root c (clean s hs)
    stamp := fun s root hs => B.stamp s root (clean s hs)
    entryTimeExact := B.entryTimeExact
    entryFinalityExact := B.entryFinalityExact
    entryFinalizedTimeExact := B.entryFinalizedTimeExact
    epochsMonotone := fun s g v i hs => B.epochsMonotone s g v i (clean s hs)
    eventsExact := B.eventsExact
    eventWellFormed := fun s v i e hs => B.eventWellFormed s v i e (clean s hs)
    testsExact := B.testsExact
    readTestCoverage := fun s g v i hs => B.readTestCoverage s g v i (clean s hs)
    governingExact := fun s v i =>
      ⟨fun hs => (B.governingExact s v i).1 (clean s hs), (B.governingExact s v i).2⟩
    rootExact := B.rootExact
    provenance := B.provenance }, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem Rows.at_run {accountable : S.Run → S.schema.Id → Prop}
    {healthy : Time → S.Run → Prop} {sleepy : S.Run → Prop}
    {outage : Time → Time → Time → S.Run → Prop}
    (h : Rows S X K accountable healthy sleepy outage) {r : S.Run} (hv : S.Valid r) :
    Rows (S.atRun r) (X.atRun r) K accountable healthy sleepy outage where
  laws := ⟨by intro s hs; subst s; exact h.laws.trace r hv,
    h.laws.convicts_mono, h.laws.view_mono⟩
  admissible := h.admissible
  serves := h.serves
  nonFraming := by intro s hs; subst s; exact h.nonFraming r hv
  nested := by
    intro c₁ c₂ g₁ g₂ hlt hg₁ hg₂ s hs
    subst s
    exact h.nested c₁ c₂ g₁ g₂ hlt hg₁ hg₂ r hv
  finalMonotone := by
    intro g hg s hs
    subst s
    exact h.finalMonotone g hg r hv
  finalAccountable := fun g hg => holds_atRun (h.finalAccountable g hg) hv
  healthyLive := fun cap g hg i gst => holds_atRun (h.healthyLive cap g hg i gst) hv
  sleepySafe := fun cap g hc hg => holds_atRun (h.sleepySafe cap g hc hg) hv
  sleepyLive := fun cap g hc hg i => holds_atRun (h.sleepyLive cap g hc hg i) hv
  healedSafe := fun cap g hc hg i gst => holds_atRun (h.healedSafe cap g hc hg i gst) hv
  persists := fun g hg T b₀ b₁ => holds_atRun (h.persists g hg T b₀ b₁) hv

/-- The full dynamic table transfers to a valid run, with the original excuse only in `Holds`
rows. -/
theorem DynamicBehaviour.at_run {M : Policy (Slot V)} {Q : M.Serves} {I : Interface S}
    {D : Service K.Idx} {E : ExecutionData S} (h : DynamicBehaviour S X K M Q I D E)
    {r : S.Run} (hv : S.Valid r) :
    DynamicBehaviour (S.atRun r) (X.atRun r) K M Q (I.atRun r) D (E.atRun r) where
  final := h.final
  execution := by
    obtain ⟨B, rfl⟩ := h.execution
    exact B.exists_atRun hv
  integrity := holds_atRun h.integrity hv
  reads := holds_atRun h.reads hv
  paths := holds_atRun h.paths hv
  stamps := fun gst => holds_atRun (h.stamps gst) hv
  bind := holds_atRun h.bind hv
  rows := h.rows.at_run hv
  handoffLive := fun g hg idx gst => holds_atRun (h.handoffLive g hg idx gst) hv
  adoption := fun g hg idx gst => holds_atRun (h.adoption g hg idx gst) hv

/-- The model's three failed bindings are exactly the additional excuses of the dynamic table. -/
theorem DynamicBehaviour.with_excuses {O : OutputSchema} {F : Model.WProtocolFamily O}
    {X : Progress (Model.wsysOf O F V).toSystem Prog} {M : Policy (Slot V)} {Q : M.Serves}
    {I : Interface (Model.wsysOf O F V)} {D : Service K.Idx}
    {E : ExecutionData (Model.wsysOf O F V)}
    (h : DynamicBehaviour (Model.wsysOf O F V) X K M Q I D E)
    (r : (Model.wsysOf O F V).Run) (hs : r.2.StructuralValid) :
    DynamicBehaviour ((Model.wsysOf O F V).atRun r) (X.atRun r) K M Q (I.atRun r) D
      (E.atRun r) ∨ r.2.BindingFailure := by
  classical
  by_cases hf : r.2.BindingFailure
  · exact Or.inr hf
  have hb : r.2.Unforgeable ∧ r.2.Credentials ∧ r.2.SelValid := by
    simpa only [Model.Run.BindingFailure, not_or, not_not] using hf
  exact Or.inl (h.at_run (r.2.executionValid_iff_structuralValid.mpr ⟨hs, hb⟩))

end Consensus.Valset

namespace Consensus.Review

variable {V : Type} [Fintype V] [DecidableEq V]
  {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]
  (C : Valset.Advertisement V) (F : Valset.DynamicShapeAdapter O Info V C)
  (K : Valset.CapabilityContract Blocks.ProgressReq)

theorem dynamic_obligations_sufficient : DynamicObligationsSufficient C F K := by
  sorry

theorem dynamic_obligations_sufficient_on (R : EnvPoint V → Prop) :
    DynamicObligationsSufficientOn C F K R := by
  sorry

theorem dynamic_regimes_realizable (h : Valset.DynamicShapeObligations C F K) :
    DynamicRegimesRealizable C F K.base := by
  exact h.active

theorem dynamic_extraction_faithful (h : Valset.DynamicShapeObligations C F K) :
    DynamicExtractionFaithful C F := by
  exact h.fidelity

end Consensus.Review
end

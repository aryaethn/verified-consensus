module
public import ConsensusLean.Dynamic.Statements
import ConsensusLean.Lemmas.Shape.Trace
import ConsensusLean.Lemmas.Model.Protection

public section

/-! # Dynamic Review obligations

`dynamic_obligations_sufficient_on` gives dynamic correctness on a class of runs from the
shape obligations there: the restricted chain claims give the rows through the ledger-trace
bridges (`rows_restrict`), and every other row transfers to the restricted validity. The
unrestricted `dynamic_obligations_sufficient` is its instance at the trivial class.
`DynamicBehaviour.with_excuses` moves the model's three failed bindings out of validity, as
`Model.correctProtocol_with_excuses` does for the static table: the whole dynamic table
transfers to each valid run, retaining the original excuse in `Holds` rows. -/

namespace Consensus.Valset

variable {V : Type} [Fintype V] [DecidableEq V] {S : WSystem V} {Prog : Type}
  {X : Progress S.toSystem Prog} {K : Contract Prog}

/-- `S` with validity `V'` and excuse `E'`; reads, evidence and weights unchanged. -/
private def rv (S : WSystem V) (V' E' : S.Run → Prop) : WSystem V :=
  { S with toSystem := { S.toSystem with Valid := V', Excuse := E' } }

private def Interface.rv (I : Interface S) (V' E' : S.Run → Prop) : Interface (rv S V' E') :=
  ⟨I.governing, I.tests, I.events, I.adoptedChain, I.authentic, I.genesisRoot,
    I.commitLog, I.finalLog, I.readChain,
    I.transactions, I.entryTime, I.entryFinalizedEpoch, I.entryFinalizedTime,
    I.onReadPath, I.runKey⟩

private def ExecutionData.rv (E : ExecutionData S) (V' E' : S.Run → Prop) :
    ExecutionData (rv S V' E') where
  decoder := E.decoder
  actualBlock := E.actualBlock
  blockTime := E.blockTime
  finalizedPrefix := E.finalizedPrefix
  finalizedSlot := E.finalizedSlot
  eligibleTest := E.eligibleTest
  acceptedCheckpoint := E.acceptedCheckpoint
  signed := E.signed

private def _root_.Consensus.Progress.rv (X : Progress S.toSystem Prog) (V' E' : S.Run → Prop) :
    Progress (rv S V' E').toSystem Prog where
  Ext := X.Ext
  ext := X.ext
  Admits := X.Admits
  selected := X.selected
  holds := X.holds
  mono := X.mono
  shrink := X.shrink
  submit_irrel := X.submit_irrel

omit [Fintype V] [DecidableEq V] in
private theorem holds_rv {V' E' : S.Run → Prop} (hV : ∀ s, V' s → S.Valid s)
    (hE : ∀ s, V' s → S.Excuse s → E' s) {A P : S.Run → Prop} (h : S.Holds A P) :
    (rv S V' E').Holds A P := fun s hs ha => (h s (hV s hs) ha).imp_right (hE s hs)

omit [DecidableEq V] in
private theorem ExecutionBinding.exists_rv {M : Policy (Slot V)} {I : Interface S}
    (B : ExecutionBinding S M I) {V' E' : S.Run → Prop} (hV : ∀ s, V' s → S.Valid s)
    (hE : ∀ s, V' s → S.Excuse s → E' s) :
    ∃ B' : ExecutionBinding (rv S V' E') M (I.rv V' E'),
      B'.toExecutionData = B.toExecutionData.rv V' E' := by
  have clean : ∀ s, V' s ∧ ¬ E' s → S.Valid s ∧ ¬ S.Excuse s :=
    fun s hs => ⟨hV s hs.1, fun he => hs.2 (hE s hs.1 he)⟩
  exact ⟨{ B.toExecutionData.rv V' E' with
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
private theorem Rows.rv {accountable : S.Run → S.schema.Id → Prop}
    {healthy : Time → S.Run → Prop} {sleepy : S.Run → Prop}
    {outage : Time → Time → Time → S.Run → Prop}
    (h : Rows S X K accountable healthy sleepy outage) {V' E' : S.Run → Prop}
    (hV : ∀ s, V' s → S.Valid s) (hE : ∀ s, V' s → S.Excuse s → E' s) :
    Rows (rv S V' E') (X.rv V' E') K accountable healthy sleepy outage where
  laws := ⟨fun s hs => h.laws.trace s (hV s hs), h.laws.convicts_mono, h.laws.view_mono⟩
  admissible := h.admissible
  serves := h.serves
  nonFraming := fun s hs => h.nonFraming s (hV s hs)
  nested := fun c₁ c₂ g₁ g₂ hlt hg₁ hg₂ s hs => h.nested c₁ c₂ g₁ g₂ hlt hg₁ hg₂ s (hV s hs)
  finalMonotone := fun g hg s hs => h.finalMonotone g hg s (hV s hs)
  finalAccountable := fun g hg => holds_rv hV hE (h.finalAccountable g hg)
  healthyLive := fun cap g hg i gst => holds_rv hV hE (h.healthyLive cap g hg i gst)
  sleepySafe := fun cap g hc hg => holds_rv hV hE (h.sleepySafe cap g hc hg)
  sleepyLive := fun cap g hc hg i => holds_rv hV hE (h.sleepyLive cap g hc hg i)
  healedSafe := fun cap g hc hg i gst => holds_rv hV hE (h.healedSafe cap g hc hg i gst)
  persists := fun g hg T b₀ b₁ => holds_rv hV hE (h.persists g hg T b₀ b₁)

/-- The dynamic table transfers to stronger validity whose excuse contains the original one. -/
private theorem DynamicBehaviour.rv {M : Policy (Slot V)} {Q : M.Serves} {I : Interface S}
    {D : Service K.Idx} {E : ExecutionData S} (h : DynamicBehaviour S X K M Q I D E)
    {V' E' : S.Run → Prop} (hV : ∀ s, V' s → S.Valid s)
    (hE : ∀ s, V' s → S.Excuse s → E' s) :
    DynamicBehaviour (rv S V' E') (X.rv V' E') K M Q (I.rv V' E') D (E.rv V' E') where
  final := h.final
  execution := by
    obtain ⟨B, rfl⟩ := h.execution
    exact B.exists_rv hV hE
  integrity := holds_rv hV hE h.integrity
  reads := holds_rv hV hE h.reads
  paths := holds_rv hV hE h.paths
  stamps := fun gst => holds_rv hV hE (h.stamps gst)
  bind := holds_rv hV hE h.bind
  rows := h.rows.rv hV hE
  handoffLive := fun g hg idx gst => holds_rv hV hE (h.handoffLive g hg idx gst)
  adoption := fun g hg idx gst => holds_rv hV hE (h.adoption g hg idx gst)

/-- The full dynamic table transfers to a valid run, with the original excuse only in `Holds`
rows. -/
theorem DynamicBehaviour.at_run {M : Policy (Slot V)} {Q : M.Serves} {I : Interface S}
    {D : Service K.Idx} {E : ExecutionData S} (h : DynamicBehaviour S X K M Q I D E)
    {r : S.Run} (hv : S.Valid r) :
    DynamicBehaviour (S.atRun r) (X.atRun r) K M Q (I.atRun r) D (E.atRun r) :=
  h.rv (V' := fun s => s = r) (E' := fun s => s = r ∧ S.Excuse r)
    (fun _ hs => hs ▸ hv) (fun _ hs he => ⟨hs, hs ▸ he⟩)

/-- Witness rows with an activity predicate are witness rows without it. -/
private theorem WitnessRows.forget_activity {HB PB : S.Run → Prop}
    {activity : Capability → K.Idx → Time → S.Run → Prop}
    (h : WitnessRows S X K HB PB activity) : WitnessRows S X K HB PB where
  sleepy cap i a b ha hb := by
    obtain ⟨r, hw, hl, hp, -⟩ := h.sleepy cap i a b ha hb
    exact ⟨r, hw, hl, hp, trivial⟩
  healthy cap i a b gst ha hb hab hg := by
    obtain ⟨r, hw, hl, hp, -, hs⟩ := h.healthy cap i a b gst ha hb hab hg
    exact ⟨r, hw, hl, hp, trivial, hs⟩
  sleepyStress cap hc ho k hk hθ := by
    obtain ⟨i, hi⟩ := h.sleepyStress cap hc ho k hk hθ
    refine ⟨i, fun a b ha hb => ?_⟩
    obtain ⟨r, hw, hl, hp, -, hk'⟩ := hi a b ha hb
    exact ⟨r, hw, hl, hp, trivial, hk'⟩
  outage := h.outage
  sleepyGrowth cap i a b ha hb := by
    obtain ⟨r, hv, hc, h₁, h₂, hl, hp, -, hg⟩ := h.sleepyGrowth cap i a b ha hb
    exact ⟨r, hv, hc, h₁, h₂, hl, hp, trivial, hg⟩
  healthyGrowth cap i a b gst ha hb hab hg := by
    obtain ⟨r, hv, hc, h₁, h₂, hl, hp, -, hg'⟩ := h.healthyGrowth cap i a b gst ha hb hab hg
    exact ⟨r, hv, hc, h₁, h₂, hl, hp, trivial, hg'⟩
  outageGrowth := h.outageGrowth

section Shape

open Shape Blocks
variable {O : OutputSchema} {Info : Type} [DecidableEq Info] [Countable Info]

/-- Restricted chain claims give the parameterized rows of the restricted weighted system: the
ledger trace is the chain trace mapped by `ledgerOf`, and the budgets ride along as extra regime
conjuncts. -/
private theorem rows_restrict {F : WChainShapeFamily O Info} {M : Policy (Slot V)}
    {I : Interface (WSys F V)} {K : Contract ProgressReq} {R : EnvPoint V → Prop}
    (hc : DynamicChainClaims F M I K R) (ha : K.params.Admissible) (hs : O.Serves)
    (hg : GuardIdleAlways (unweighted F)) :
    Rows ((WSys F V).restrict fun r => R ((WSys F V).pt r))
      ((shapeProgress (unweighted F) V).restrict fun r => R ((WSys F V).pt r)) K
      (fun r g => AccountablySafe (WSys F V) M I r K.params.α g)
      (fun gst r => (WSys F V).Healthy (shapeProgress (unweighted F) V).toExternal K gst r ∧
        FGObservationBudget _ I r)
      (fun r => (WSys F V).Sleepy (shapeProgress (unweighted F) V).toExternal K r ∧
        PairBudget _ I ((WSys F V).aheadDur K r) r)
      (fun T b₀ b₁ r => (WSys F V).Outage (shapeProgress (unweighted F) V).toExternal K T b₀ b₁ r ∧
        PairBudget _ I ((WSys F V).aheadDur K r) r) := by
  have trace : ∀ {E : Env V} (rho : Model.Run (compiled (unweighted F)) E),
      ((WSys F V).restrict fun r => R ((WSys F V).pt r)).trace ⟨E, rho⟩ =
        (chainTrace rho).map ledgerOf := fun rho => ledgerTrace rho
  refine ⟨?_, ha, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hl := Model.sysOf_laws O (compiled (unweighted F)) V
    exact ⟨fun r hv => hl.trace r hv.1, hl.convicts_mono, hl.view_mono⟩
  · intro r hv
    exact Model.sysOf_nonFraming O (compiled (unweighted F)) V (hg V) r hv.1
  · rintro c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ ⟨hv, hq⟩
    rw [trace]
    exact (hc.nested c₁ c₂ g₁ g₂ hlt h₁ h₂ ⟨E, rho⟩ hv hq).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ ⟨hv, hq⟩
    rw [trace]
    simp only [Trace.Monotone, Trace.map_point]
    exact (hc.finalMonotone g hg ⟨E, rho⟩ hv hq).map ledgerOf_prefix
  · rintro g hg ⟨E, rho⟩ ⟨hv, hq⟩ -
    exact hc.accountable g hg ⟨E, rho⟩ hv hq
  · rintro cap g hg i gst ⟨E, rho⟩ ⟨hv, hq⟩ ⟨⟨hH, hB⟩, hp⟩
    simp only [trace]
    exact (hc.healthyLive cap g hg i gst ⟨E, rho⟩ hv ⟨hq, hH, hB, hp⟩).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hH.1)
        (gst_le_heal K rho cap i gst)) id
  · rintro cap g hcap hg ⟨E, rho⟩ ⟨hv, hq⟩ ⟨hS, hP⟩
    simp only [trace]
    exact (hc.sleepySafe cap g hcap hg ⟨E, rho⟩ hv ⟨hq, hS, hP⟩).imp
      (fun h => h.map ledgerOf_prefix) id
  · rintro cap g hcap hg i ⟨E, rho⟩ ⟨hv, hq⟩ ⟨⟨hS, hP⟩, hp⟩
    simp only [trace]
    exact (hc.sleepyLive cap g hcap hg i ⟨E, rho⟩ hv ⟨hq, hS, hP, hp⟩).imp
      (proposalLive_txLive hv ha.catchUp_pos (psync_of_sys hS.1) le_rfl) id
  · rintro cap g hcap hg i gst ⟨E, rho⟩ ⟨hv, hq⟩ ⟨⟨hH, hB⟩, hp⟩
    simp only [trace]
    exact (hc.healedSafe cap g hcap hg i gst ⟨E, rho⟩ hv ⟨hq, hH, hB, hp⟩).imp
      (fun h => h.map ledgerOf_prefix) id
  · rintro g hg T b₀ b₁ ⟨E, rho⟩ ⟨hv, hq⟩ ⟨hO, hP⟩
    simp only [trace]
    refine (hc.persists g hg T b₀ b₁ ⟨E, rho⟩ hv ⟨hq, hO, hP⟩).imp (fun h => ?_) id
    unfold Trace.ProtectedReadyFrom
    rw [Trace.map_point]
    exact h.map ledgerOf_prefix

end Shape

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

theorem dynamic_obligations_sufficient_on (R : EnvPoint V → Prop) :
    DynamicObligationsSufficientOn C F K R := by
  intro H M hM
  let Q := fun r => R ((Shape.WSys (F.shape M) V).pt r)
  have hV : ∀ s, (Shape.WSys (F.shape M) V).Valid s ∧ Q s →
      (Shape.WSys (F.shape M) V).Valid s := fun _ hs => hs.1
  have hE : ∀ s, (Shape.WSys (F.shape M) V).Valid s ∧ Q s →
      (Shape.WSys (F.shape M) V).Excuse s → (Shape.WSys (F.shape M) V).Excuse s :=
    fun _ _ he => he
  refine ⟨{ final := H.final
            execution := ?_
            integrity := Valset.holds_rv hV hE (H.integrity M hM)
            reads := Valset.holds_rv hV hE (H.reads M hM)
            paths := Valset.holds_rv hV hE (H.paths M hM)
            stamps := fun gst => Valset.holds_rv hV hE (H.stamps M hM gst)
            bind := Valset.holds_rv hV hE (H.binding M hM)
            rows := Valset.rows_restrict (H.claims M hM) H.admissible H.serves (H.guardIdle M hM)
            handoffLive := fun g hg idx gst => Valset.holds_rv hV hE (H.handoff M hM g hg idx gst)
            adoption := fun g hg idx gst => Valset.holds_rv hV hE (H.adoption M hM g hg idx gst) },
    H.adequate M hM, fun hn => ⟨(H.active hn M hM).rows.forget_activity, H.changes hn M hM⟩⟩
  obtain ⟨B, hB⟩ := (H.fidelity M hM).2
  rw [← hB]
  exact B.exists_rv hV hE

theorem dynamic_obligations_sufficient : DynamicObligationsSufficient C F K := by
  intro H M hM
  obtain ⟨hb, had, hr⟩ := dynamic_obligations_sufficient_on C F K (fun _ => True) H M hM
  exact { toDynamicBehaviour := hb.rv (V' := (Shape.WSys (F.shape M) V).Valid)
            (E' := (Shape.WSys (F.shape M) V).Excuse) (fun _ hs => ⟨hs, trivial⟩)
            (fun _ _ he => he)
          adequate := had
          realizable := fun hn => (hr hn).1
          changes := fun hn => (hr hn).2 }

theorem dynamic_regimes_realizable (h : Valset.DynamicShapeObligations C F K) :
    DynamicRegimesRealizable C F K.base := by
  exact h.active

theorem dynamic_extraction_faithful (h : Valset.DynamicShapeObligations C F K) :
    DynamicExtractionFaithful C F := by
  exact h.fidelity

end Consensus.Review
end

module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.GoldilocksBridge
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Induction

public section

/-! # Goldilocks event and read adapters

Open proof targets over the existing sleepy invariant, not a second induction.
Committee facts and slot constancy remain explicit; these heads do not supply an
unconditional instance of the generic event-safety contract.
-/

namespace Consensus.Goldilocks.Generic.SleepyLayer1

open AC (ACParams)

/-- Updates, including vetoed results, and optimistic locks are confirmation events. -/
def goldilocksEvents (sp : ACParams) :
    Data (goldilocksNode sp) where
  ConfirmedEvent tr x k s B :=
    ∃ CV, AC.ResultAt tr.projAC x k s B CV ∨ AC.OptimisticLockAt tr.projAC x k s B CV

variable {sp : ACParams}
  {sign : Fin sp.n → Time → Bool} {G : Nat}


/-- The event projection records results and optimistic locks, without exposing the data body. -/
theorem goldilocksEvents_confirmedEvent_iff {tr : GoldilocksTrace sp} {x k s B} :
    (goldilocksEvents sp).ConfirmedEvent tr x k s B ↔
      ∃ CV, AC.ResultAt tr.projAC x k s B CV ∨ AC.OptimisticLockAt tr.projAC x k s B CV := by
  rfl

/-- Output provenance at the reader's actual evaluation time. -/
def GoldilocksOutputProvenance (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    ∀ y i t, HonestReadPoint tr H b y i t → ReadBoundary tr y i →
      confirmedRead tr y i t ∈ (tr.state y i).fg.tree ∧
      (Anchored (goldilocksEvents sp) tr H b t (confirmedRead tr y i t) ∨
        Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (tr.state y i).fg.F)

/-- The output-provenance obligation at the actual evaluation time. -/
theorem goldilocksOutputProvenance_iff :
    GoldilocksOutputProvenance (sp := sp) sign G ↔
      ∀ cm proposer dg H tr b,
        (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
          Compose.NoCollRun dg tr →
        ∀ y i t, HonestReadPoint tr H b y i t → ReadBoundary tr y i →
          confirmedRead tr y i t ∈ (tr.state y i).fg.tree ∧
          (Anchored (goldilocksEvents sp) tr H b t (confirmedRead tr y i t) ∨
            Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (tr.state y i).fg.F) := by
  rfl

/-- A report's source is genesis, below its finalized tip, or below a same-reporter event. -/
def GoldilocksSourceProvenance (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    ∀ y i B, y ∈ H (tr.time i) → tr.time i ≤ b → ReportAt tr y i B →
    B.root = sp.genesisRoot ∨
      Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
      ∃ k s B', k ≤ i ∧ y ∈ H (tr.time k) ∧ tr.time k ≤ b ∧
        (goldilocksEvents sp).ConfirmedEvent tr y k s B' ∧ Anc (tr.HonestBlocksAt H) B B'

/-- Source provenance retains the reporter and ancestry, with the finalized floor. -/
theorem goldilocksSourceProvenance_iff :
    GoldilocksSourceProvenance (sp := sp) sign G ↔
      ∀ cm proposer dg H tr b,
        (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
          Compose.NoCollRun dg tr →
        ∀ y i B, y ∈ H (tr.time i) → tr.time i ≤ b → ReportAt tr y i B →
        B.root = sp.genesisRoot ∨
          Anc (tr.HonestBlocksAt H) B (tr.state y i).fg.F ∨
          ∃ k s B', k ≤ i ∧ y ∈ H (tr.time k) ∧ tr.time k ≤ b ∧
            (goldilocksEvents sp).ConfirmedEvent tr y k s B' ∧
              Anc (tr.HonestBlocksAt H) B B' := by
  rfl

/-- Numerical data and the concrete finite sleepy service; no local correctness supplier is
assumed by these adapters. The generic `SleepyServicePrefix` reaches the service through
`sleepyServiceBefore_of_prefix`. -/
def GoldilocksWindowPremises (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (p : EnvPoint (Fin sp.n)) (cm : Time → Finset (Fin sp.n))
    (c look committeeLook ΔF b : Time) : Prop :=
  RunPointBinding tr H p ∧ b ≤ p.horizon ∧
  Regimes.catchUp sp ≤ c ∧ 5 * sp.Δ ≤ look ∧ 5 * sp.Δ ≤ committeeLook ∧
  (∀ s, cm (sp.ts s + sp.Δ) = cm (sp.ts s)) ∧
  0 ≤ b ∧ Compose.Growing.SleepyServiceBefore tr H ΔF b ∧
  (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead committeeLook t) →
    (cm t).Nonempty →
    let q := p.retain d
    (1 / 2 : ℚ) * (((q.readyAt c t ∩ cm t).card +
      (q.faultyAt t ∩ cm t).card : Nat) : ℚ) < ((q.readyAt c t ∩ cm t).card : ℚ)) ∧
  (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead look t) →
    (p.retain d).ReadyAbove (1 / 2) c t)

/-- The independent population and committee windows used by the concrete adapters. -/
theorem goldilocksWindowPremises_iff {tr : GoldilocksTrace sp}
    {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}
    {cm : Time → Finset (Fin sp.n)} {c look committeeLook ΔF b : Time} :
    GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b ↔
      RunPointBinding tr H p ∧ b ≤ p.horizon ∧
      Regimes.catchUp sp ≤ c ∧ 5 * sp.Δ ≤ look ∧ 5 * sp.Δ ≤ committeeLook ∧
      (∀ s, cm (sp.ts s + sp.Δ) = cm (sp.ts s)) ∧
      0 ≤ b ∧ Compose.Growing.SleepyServiceBefore tr H ΔF b ∧
      (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead committeeLook t) →
        (cm t).Nonempty →
        let q := p.retain d
        (1 / 2 : ℚ) * (((q.readyAt c t ∩ cm t).card +
          (q.faultyAt t ∩ cm t).card : Nat) : ℚ) < ((q.readyAt c t ∩ cm t).card : ℚ)) ∧
      (∀ t d, 0 ≤ t → t ≤ d → d ≤ min b (p.lookAhead look t) →
        (p.retain d).ReadyAbove (1 / 2) c t) := by
  rfl

/-- Adapt the two count windows to `sleepy_invariant_at`; keep the existing induction. -/
def GoldilocksInvariantAdapter (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr p c look committeeLook ΔF b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
    GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
    Compose.Growing.SleepyInvariantUpTo tr H b

/-- The invariant adapter applies the existing induction to the supplied windows. -/
theorem goldilocksInvariantAdapter_iff :
    GoldilocksInvariantAdapter (sp := sp) sign G ↔
      ∀ cm proposer dg H tr p c look committeeLook ΔF b,
        (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
          Compose.NoCollRun dg tr →
        Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
        GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
        Compose.Growing.SleepyInvariantUpTo tr H b := by
  rfl

/-- Event compatibility on the actual run, not on arbitrary frame sequences. -/
def GoldilocksEventSafety (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr p c look committeeLook ΔF b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
    GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
    AnchoredFrames (goldilocksEvents sp) tr H b →
    ∀ B B', EventWithin (goldilocksEvents sp) tr H b b B →
      EventWithin (goldilocksEvents sp) tr H b b B' → Compatible (tr.HonestBlocksAt H) B B'

/-- Event safety compares events on the supplied run and windows. -/
theorem goldilocksEventSafety_iff : GoldilocksEventSafety (sp := sp) sign G ↔
    ∀ cm proposer dg H tr p c look committeeLook ΔF b,
      (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
        Compose.NoCollRun dg tr →
      Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
      GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
      AnchoredFrames (goldilocksEvents sp) tr H b →
      ∀ B B', EventWithin (goldilocksEvents sp) tr H b b B →
        EventWithin (goldilocksEvents sp) tr H b b B' →
          Compatible (tr.HonestBlocksAt H) B B' := by
  rfl

/-- Same-reader extension is a separate obligation, not a consequence of compatibility. -/
def GoldilocksExtension (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr p c look committeeLook ΔF b,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
    GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
    AnchoredFrames (goldilocksEvents sp) tr H b →
    ∀ y i j t u, ReadyReadPoint tr H b c y i t → ReadyReadPoint tr H b c y j u →
      ReadBoundary tr y i → ReadBoundary tr y j → i ≤ j → t ≤ u →
      Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (confirmedRead tr y j u)

/-- Extension keeps both actual read points and their ordering. -/
theorem goldilocksExtension_iff : GoldilocksExtension (sp := sp) sign G ↔
    ∀ cm proposer dg H tr p c look committeeLook ΔF b,
      (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
        Compose.NoCollRun dg tr →
      Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
      GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
      AnchoredFrames (goldilocksEvents sp) tr H b →
      ∀ y i j t u, ReadyReadPoint tr H b c y i t → ReadyReadPoint tr H b c y j u →
        ReadBoundary tr y i → ReadBoundary tr y j → i ≤ j → t ≤ u →
        Anc (tr.HonestBlocksAt H) (confirmedRead tr y i t) (confirmedRead tr y j u) := by
  rfl

/-- Serviced proposal ancestry at the actual bounded read, from `include_sleepy_at`.
The committee facts stay explicit. Catch-up and hold dominate the concrete durations,
and the margin covers six delays. No proposal witness is selected here. -/
def GoldilocksProposalCoverage (sign : Fin sp.n → Time → Bool := fun _ _ => true)
    (G : Nat := 0) :
    Prop :=
  ∀ cm proposer dg H tr p c look committeeLook ΔF b hold margin,
    (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
      Compose.NoCollRun dg tr →
    Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
    GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
    sp.Δ ≤ hold → 6 * sp.Δ ≤ margin →
    AnchoredFrames (goldilocksEvents sp) tr H b →
    ∀ B k y j t, ReadyProposal tr H c hold B k → 0 ≤ tr.time k →
    tr.time k + hold ≤ b → tr.time k ≤ b → tr.time k + margin ≤ t →
    ReadyReadPoint tr H b c y j t → ReadBoundary tr y j → t < tr.time j →
      Anc (tr.HonestBlocksAt H) B (confirmedRead tr y j t)

/-- Proposal coverage preserves the proposal, hold, margin and actual read. -/
theorem goldilocksProposalCoverage_iff :
    GoldilocksProposalCoverage (sp := sp) sign G ↔
    ∀ cm proposer dg H tr p c look committeeLook ΔF b hold margin,
      (goldilocksRunInterface sp sign G).Run cm proposer dg H tr →
        Compose.NoCollRun dg tr →
      Compose.Growing.CommitteeFacts tr H (dictOfTime sp cm) →
      GoldilocksWindowPremises tr H p cm c look committeeLook ΔF b →
      sp.Δ ≤ hold → 6 * sp.Δ ≤ margin →
      AnchoredFrames (goldilocksEvents sp) tr H b →
      ∀ B k y j t, ReadyProposal tr H c hold B k → 0 ≤ tr.time k →
      tr.time k + hold ≤ b → tr.time k ≤ b → tr.time k + margin ≤ t →
      ReadyReadPoint tr H b c y j t → ReadBoundary tr y j → t < tr.time j →
        Anc (tr.HonestBlocksAt H) B (confirmedRead tr y j t) := by
  rfl

end Consensus.Goldilocks.Generic.SleepyLayer1

end

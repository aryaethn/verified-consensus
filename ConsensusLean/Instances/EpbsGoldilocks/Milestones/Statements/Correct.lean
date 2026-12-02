module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Protocol

@[expose] public section

/-! # The M3 rows of G4(a)

These are rows of the direct system, not of a compiled chain shape. In particular the
existential witnesses in adequacy and realizability must themselves satisfy both oracles,
service and sample soundness. A canonical run containing only honest releases is not a
general construction: the covering run must also supply unsigned sampling observations.
The statements leave their construction open, as does G4(a). -/

namespace Consensus.EpbsGoldilocks.Correct

variable (ep : EpbsParams) (V : Type) [Fintype V] [DecidableEq V]

/-- Restrict validity, not the set of runs, their reads, or their evidence. A valid
run now has one availability predicate witnessing all four ePBS admissibility clauses. -/
noncomputable abbrev system := (epbsSystem ep V).restrict fun r => ∃ a, Admissible ep r a

/-- The progress reader for this restriction still uses the external roster and slot
selection of the very same run, not the injected observation stream. -/
noncomputable abbrev progress := (epbsProgress ep V).restrict fun r => ∃ a, Admissible ep r a

/-- Valid restricted runs have lawful traces. Evidence monotonicity and growth of the
local views remain unconditional, including on runs outside the restriction. -/
def Laws : Prop := (system ep V).Laws

/-- The ePBS schema offers the services required by the L0 `serves` row. -/
def Serves : Prop := epbsSchema.Serves

/-- The contract numbers obey the L0 admissibility inequalities under the two timing
bounds of G4(a). This is parameter admissibility, not availability admissibility. -/
def ContractAdmissible : Prop := 2 ≤ ep.fgSlots → 3 * ep.fgSlots ≤ ep.timeout →
  (epbsContract ep).params.Admissible

/-- On every valid restricted run, each provided lower-rank ledger prefixes each provided
higher-rank ledger, at every read required by `Nested`, without a collision escape. -/
def Nested : Prop :=
  let S := system ep V
  ∀ c₁ c₂ g₁ g₂, c₁.rank < c₂.rank → S.schema.output c₁ = some g₁ →
    S.schema.output c₂ = some g₂ → S.HoldsAlways (fun r => (S.trace r).Nested g₁ g₂)

/-- The finalized ledger cannot roll back from time zero, including across restart.
Like `nested`, this row has no collision escape. -/
def FinalMonotone : Prop :=
  let S := system ep V
  ∀ g, S.schema.output .final = some g → S.HoldsAlways (fun r => (S.trace r).Monotone g 0)

/-- Evidence seen while honest cannot frame a validator still honest at the charge time.
This holds on every valid restricted run without a regime or collision exception. -/
def NonFraming : Prop := (system ep V).HoldsAlways (system ep V).NonFraming

/-- A conflict between honest finalized reads convicts the contract's accountability
fraction on their evidence, unless the run has the L0 excuse. No regime is assumed. -/
def FinalAccountable : Prop :=
  let S := system ep V
  ∀ g, S.schema.output .final = some g →
    S.Holds (fun _ => True) (fun r => S.AccountablySafe r (epbsContract ep).params.α g 0)

/-- Every environment admits external data. Coverage at every GST supplies a valid,
excuse-free *restricted* witness preserving the point, progress and selection. Prefix
closure supplies another valid restricted witness with the stipulated prefix data. -/
def Adequate : Prop := (system ep V).Adequate (progress ep V)

/-- Under the G4(a) timing and population bounds, active Sleepy, Healthy, stress, outage
and three growing-fault witnesses exist on the restricted system. Injection of unsigned
samples is allowed; neither validity nor the availability obligations are waived. -/
def Realizable : Prop := 2 ≤ ep.fgSlots → 3 * ep.fgSlots ≤ ep.timeout →
  (epbsContract ep).params.Room (Fintype.card V) →
    Consensus.Realizable (system ep V) (progress ep V) (epbsContract ep)

end Consensus.EpbsGoldilocks.Correct

end

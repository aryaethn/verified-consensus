module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Realizable.Fit
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Dynasty.Store
public import ConsensusLean.Lemmas.Model.Canonical.Construction

public section

/-! # Budgets on a light witness run

On a run whose observed tables (governing, read-path and test tables of honest readers) are all
bound, whose authentic tables have light logs at slot `z` and whose faults stay at `z`'s
validator, every observed table charges the faults less than a third: the run meets the FG
observation budget and the pair budget at every look-ahead (`light_budgets`).

For the dynasty shape, `RequestProvenance` is the request provenance the witnesses consume: on a
clean causal run with the eager relay, every request of an authentic table and of an honest
reader's final log was submitted. -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **A light run meets both budgets.** -/
theorem light_budgets (S : WSystem V) (I : Valset.Interface S) (r : S.Run)
    (hn : 5 ≤ Fintype.card V) {z : Valset.Slot V}
    (hcov : ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
      (∀ s ∈ I.governing r v i, Valset.Bound I r s) ∧
      (∀ a b, (a, b) ∈ I.tests r v i → Valset.Bound I r a ∧ Valset.Bound I r b) ∧
      (∀ g s, I.onReadPath r g v i s → Valset.Bound I r s))
    (hlog : ∀ s, I.authentic r s → LightAt z s.log)
    (hf : ∀ t, (S.pt r).faultyAt t ⊆ {I.runKey r z}) :
    Valset.FGObservationBudget S I r ∧ ∀ ahead, Valset.PairBudget S I ahead r := by
  have below : ∀ t s, Valset.Bound I r s →
      Valset.Below s.snapshot.weights ((S.pt r).faultyAt t) (1 / 3) ∧
        Valset.Below s.snapshot.weights ((S.pt r).faultyAt t) (2 / 3) := by
    intro t s hb
    obtain ⟨⟨ha, -, -⟩, -, -, hw⟩ := hb
    rw [hw]
    exact below_light (I.runKey r) hn (hlog s ha) s.applied (hf t)
  refine ⟨⟨fun v i hi hh a b hab => ?_, fun v i hi hh s hs => ?_⟩,
    fun ahead v i hi hh a b hab => ?_⟩
  · obtain ⟨ha, hb⟩ := (hcov v i hi hh).2.1 a b hab
    exact ⟨(below _ a ha).1, (below _ b hb).1⟩
  · rcases hs with hs | ⟨g, hs⟩
    · exact (below _ s ((hcov v i hi hh).1 s hs)).1
    · exact (below _ s ((hcov v i hi hh).2.2 g s hs)).1
  · exact Or.inl (below _ a ((hcov v i hi hh).2.1 a b hab).1).2

/-- Request provenance on clean causal runs of the dynasty shape with the eager relay: every
request of an authentic table and of an honest reader's final log was submitted. -/
def RequestProvenance : Prop :=
  ∀ (S : Setup) (V : Type) [Fintype V] [DecidableEq V] (epochOf : Nat → Nat)
    (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run),
    r.2.ExecutionValid → ¬ r.2.HashCollision → r.2.Causal →
    r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit →
    (∀ s, (AsChainShape.interface S epochOf).authentic r s → ∀ x t,
      Valset.Entry.request x t ∈ s.log → ∃ w τ, x ∈ r.2.submit w τ) ∧
    ∀ g u k x t, k ≤ r.2.events.length → r.2.point.HonestAt u (r.2.cutTime k) →
      Valset.Entry.request x t ∈ (AsChainShape.interface S epochOf).finalLog r g u k →
      ∃ w τ, x ∈ r.2.submit w τ

theorem requestProvenance_iff : RequestProvenance ↔
    ∀ (S : Setup) (V : Type) [Fintype V] [DecidableEq V] (epochOf : Nat → Nat)
      (r : (WSys (AsChainShape.goldilocks S epochOf) V).Run),
      r.2.ExecutionValid → ¬ r.2.HashCollision → r.2.Causal →
      r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit →
      (∀ s, (AsChainShape.interface S epochOf).authentic r s → ∀ x t,
        Valset.Entry.request x t ∈ s.log → ∃ w τ, x ∈ r.2.submit w τ) ∧
      ∀ g u k x t, k ≤ r.2.events.length → r.2.point.HonestAt u (r.2.cutTime k) →
        Valset.Entry.request x t ∈ (AsChainShape.interface S epochOf).finalLog r g u k →
        ∃ w τ, x ∈ r.2.submit w τ := Iff.rfl

end Consensus.Goldilocks.Dynasty.Realizable

end

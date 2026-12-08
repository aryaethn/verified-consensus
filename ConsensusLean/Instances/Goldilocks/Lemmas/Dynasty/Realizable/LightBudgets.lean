module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Bind
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.RequestProvenance
import ConsensusLean.Lemmas.Problem.Valset.Basic

public section

/-! # Budgets on a quiet witness run with a light fault

A supported policy has a *light witness transaction* (`LightWitnessTx`) when some transaction `x`
and slot `z` keep `z` below a third of every table captured from a log whose requests all carry
`x`. On a clean, causal run with the eager relay whose every submission is `x` and whose faults
are only the validator of `z`, every governing, read-path and test table of an honest node is such
a table (`authentic_request_submitted`), so the run meets the FG observation budget and the pair
budget at every look-ahead (`light_budgets`). A *witness fit* (`WitnessFit`) asks for such a
transaction and slot at every public parameter set, with the slot outside any fixed participation
committee that one fault would bring to its tolerance. -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Some transaction `x` and slot `z` keep `z` below a third of every table captured from a log
whose requests all carry `x`, prefixes and marker-only logs included. -/
def LightWitnessTx (M : Valset.Policy (Valset.Slot V)) (x : Tx) (z : Valset.Slot V) : Prop :=
  ∀ L : Valset.CommittedLog, (∀ y t, Valset.Entry.request y t ∈ L → y = x) →
    3 * (M.snapshot L).2 z < total (M.snapshot L).2

omit [DecidableEq V] in
theorem lightWitnessTx_iff (M : Valset.Policy (Valset.Slot V)) (x : Tx) (z : Valset.Slot V) :
    LightWitnessTx M x z ↔ ∀ L : Valset.CommittedLog,
      (∀ y t, Valset.Entry.request y t ∈ L → y = x) →
        3 * (M.snapshot L).2 z < total (M.snapshot L).2 := Iff.rfl

/-- **Witness fit.** For each public parameter set at this population, choose a transaction `x`
and a slot `z`. In every log whose request entries all carry `x`, `z` has strictly less than
one-third of the captured stake; `z` must also lie outside any fixed participation committee for
which one fault does not stay below its tolerance (`1 < βK·|T|`). The logs include marker-only
and non-execution logs, and `x` need not be inert. AC committees are fixed by the setup, while FG
stake comes from the policy, so their fit is a joint property. An idle-stable policy with an inert
transaction and a positive seed vector fits (`witnessFit_of_idle`). -/
def WitnessFit {S : Setup} {A : ContractAssumptions S} (K : DynamicContract S A)
    (M : Valset.Policy (Valset.Slot V)) : Prop :=
  ∀ (pub : Model.Public) (h : pub.n = Fintype.card V), ∃ (x : Tx) (z : Valset.Slot V),
    LightWitnessTx M x z ∧ ∀ k T, S.vote.participationKind = some k →
      S.vote.kindSel pub k = .fixed T →
        Fin.cast h.symm z ∉ T ∨ 1 < K.toCapabilityContract.base.params.βK * T.card

omit [DecidableEq V] in
theorem witnessFit_iff {S : Setup} {A : ContractAssumptions S} (K : DynamicContract S A)
    (M : Valset.Policy (Valset.Slot V)) :
    WitnessFit K M ↔ ∀ (pub : Model.Public) (h : pub.n = Fintype.card V),
      ∃ (x : Tx) (z : Valset.Slot V), LightWitnessTx M x z ∧ ∀ k T,
        S.vote.participationKind = some k → S.vote.kindSel pub k = .fixed T →
          Fin.cast h.symm z ∉ T ∨ 1 < K.toCapabilityContract.base.params.βK * T.card := Iff.rfl

/-- A bound authentic table on such a run is light at `z`. -/
private theorem bound_below (S : Setup) (cfg : AsChainShape.AdapterConfig V)
    (M : Valset.Policy (Valset.Slot V))
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    {x : Tx} (hsub : ∀ w t y, y ∈ r.2.submit w t → y = x)
    {z : Valset.Slot V} (hz : LightWitnessTx M x z)
    {F : Finset V} (hF : F ⊆ {r.2.key z})
    (s : Valset.Source V)
    (hb : Valset.Bound M (AsChainShape.interface S (cfg.policies M)) r s) :
    Valset.Below s.snapshot.weights F (1 / 3) ∧ Valset.Below s.snapshot.weights F (2 / 3) := by
  obtain ⟨⟨ha, -, -⟩, -, hw, -⟩ := hb
  have hquiet : ∀ y t, Valset.Entry.request y t ∈ s.log → y = x := fun y t hm => by
    obtain ⟨w, τ, hy⟩ :=
      Binding.authentic_request_submitted S (cfg.policies M) r hv hc hrel s ha hm
    exact hsub w τ y hy
  obtain ⟨L, hL, hwL⟩ : ∃ L : Valset.CommittedLog, (∀ y t, Valset.Entry.request y t ∈ L → y = x) ∧
      s.snapshot.weights = Valset.pull r.2.key (M.snapshot L).2 := by
    rcases hw with ⟨-, -, -, h⟩ | ⟨-, h⟩
    · exact ⟨[], fun _ _ hm => (List.not_mem_nil hm).elim, h⟩
    · exact ⟨s.log, hquiet, h⟩
  have hlight := Valset.below_light r.2.key _ (hz L hL)
  have hmass : ∀ f : ℚ, Valset.Below (Valset.pull r.2.key (M.snapshot L).2) {r.2.key z} f →
      Valset.Below (Valset.pull r.2.key (M.snapshot L).2) F f := by
    intro f ⟨hpos, hlt⟩
    refine ⟨hpos, lt_of_le_of_lt ?_ hlt⟩
    exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => Nat.zero_le _)
  rw [hwL]
  exact ⟨hmass _ hlight.1, hmass _ hlight.2⟩

/-- **A quiet clean causal run with a light fault meets both budgets.** -/
theorem light_budgets (S : Setup) (A : ContractAssumptions S)
    (cfg : AsChainShape.AdapterConfig V) (C : Valset.Advertisement V)
    (K : DynamicContract S A) (hC : K.advertisement V = some C)
    (M : Valset.Policy (Valset.Slot V)) (hM : M ∈ C.supports)
    (r : (WSys (AsChainShape.goldilocks S (fun n => (cfg.policies M n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision) (hc : r.2.Causal)
    (hrel : r.2.relay = Model.eagerRelay r.1 r.2.faultyAt r.2.submit)
    {x : Tx} (hsub : ∀ w t y, y ∈ r.2.submit w t → y = x)
    {z : Valset.Slot V} (hz : LightWitnessTx M x z)
    (hf : ∀ t, r.2.faultyAt t ⊆ {r.2.key z}) :
    Valset.FGObservationBudget _ (AsChainShape.interface S (cfg.policies M)) r ∧
      ∀ ahead, Valset.PairBudget _ (AsChainShape.interface S (cfg.policies M)) ahead r := by
  have below := fun t s hb => bound_below S cfg M r hv hc hrel hsub hz (hf t) s hb
  have hbind := Binding.bind_clean S A V cfg C K hC M hM r hv hcol
  refine ⟨⟨fun v i hi hh a b hab => ?_, fun v i hi hh s hs => ?_⟩,
    fun ahead v i hi hh a b hab => ?_⟩
  · obtain ⟨-, -, htest, -⟩ := hbind v i hi hh
    obtain ⟨ha, hb, -⟩ := htest a b hab
    exact ⟨(below _ a ha).1, (below _ b hb).1⟩
  · rcases hs with hs | ⟨g, hs⟩
    · exact (below _ s (governing_bounds_clean S A V cfg C K hC M hM r hv hcol v i hi hh
        s hs)).1
    · exact (below _ s (read_bounds_clean S A V cfg C K hC M hM r hv hcol v i hi hh
        g s hs)).1
  · obtain ⟨-, -, htest, -⟩ := hbind v i hi hh
    obtain ⟨ha, -, -⟩ := htest a b hab
    exact Or.inl (below _ a ha).2

end Consensus.Goldilocks.Dynasty.Realizable

end

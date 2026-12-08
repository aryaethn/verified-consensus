module
public import ConsensusLean.Instances.Goldilocks.Statements.Obligations
public import ConsensusLean.Instances.Goldilocks.Dynasty.AsChainShape

@[expose] public section

/-! # Pending dynasty headlines

These trusted statements are not yet proved and are outside the Challenge/Solution endpoint.

Scope: the dynamic claim covers request-driven membership only, deposits and exits under the
canonical `Valset.members`. Stake changes that come from no request (rewards, inactivity
leak, ejection, slashing) are not modelled and not claimed. Requests are not authenticated
(forged requests apply). The non-vacuity witnesses satisfy `Valset.OwnerSubmitted`, which
stands in for signature unforgeability; no correctness row assumes it.
-/

namespace Consensus.Goldilocks.Dynasty

noncomputable section

open Blocks Shape
open Goldilocks.AsChainShape (Setup schema)

/-- The dynamic extension chooses only the public service and the dynasty's handoff
interval. Membership is canonical; there is no policy class. The stock Goldilocks base,
including its admitted deep indices, is fixed definitionally. -/
structure DynamicContract (S : Setup) (A : ContractAssumptions S) where
  service : Valset.Service (goldilocksContract A (contract_coefficients S A)).Idx
  /-- Dynasty mechanism: the advertised bound between consecutive finalized handoffs. -/
  handoffInterval : (goldilocksContract A (contract_coefficients S A)).Idx → Nat
  handoffInterval_pos : ∀ idx, 0 < handoffInterval idx

/-- Assemble the capability contract without an equality premise or index cast. -/
abbrev DynamicContract.toCapabilityContract {S : Setup} {A : ContractAssumptions S}
    (K : DynamicContract S A) : Valset.CapabilityContract ProgressReq where
  base := goldilocksContract A (contract_coefficients S A)
  service := K.service

/-- Four final-latency intervals with their reserves, in ΔAC units.
Indexed by the same outer proposer gap as final progress. The conservative bound
requires a handoff sufficiency proof. -/
def handoffBound (S : Setup) (A : ContractAssumptions S)
    (idx : {X : ℕ+ // DeepAdmits S A X}) : Nat :=
  4 * (contract_latency S A .final idx.val + 1)

/-- The dynasty's advertised change latency, in ΔAC units: one epoch for the stamp,
then capture, installation and retirement at three handoffs. -/
def dynastyLatency {S : Setup} {A : ContractAssumptions S} (K : DynamicContract S A)
    (idx : (goldilocksContract A (contract_coefficients S A)).Idx) : Nat :=
  K.service.epochDuration + 3 * K.handoffInterval idx

section Mechanism
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Marker recurrence: a dynasty mechanism lemma, not part of the generic claim. A marker
must be in every ready reader's finalized log within the interval, even if no quorum test
was performed. -/
def HandoffLive (S : WSystem V) (I : Valset.Interface S) {Prog : Type}
    (X : Progress S.toSystem Prog) (K : Contract Prog) (interval : K.Idx → Nat) : Prop :=
  ∀ g, S.schema.output .final = some g → ∀ idx gst,
    S.Holds (fun r => S.Healthy X.toExternal K gst r ∧ Valset.FGObservationBudget S I r ∧
      S.prog X K .final idx (S.ready K gst r) (S.pt r).horizon r)
    (fun r => ∀ k v i, k ≤ (S.trace r).cuts → i ≤ (S.trace r).cuts →
      S.heal K .final idx gst r ≤ (S.trace r).cutTime k →
      (S.trace r).cutTime k + (interval idx : Time) * (S.pt r).env.ΔAC ≤
        (S.trace r).cutTime i →
      (S.pt r).Ready (S.cDur K r) v ((S.trace r).cutTime i) →
      ∃ pre h f post, I.finalLog r g v i = pre ++ .handoff h f :: post ∧
        (S.trace r).cutTime k ≤ I.entryTime r (I.readChain r g v i) pre.length ∧
        f = I.entryFinalizedEpoch r (I.readChain r g v i) pre.length ∧
        (S.trace r).cutTime k ≤ I.entryFinalizedTime r (I.readChain r g v i) pre.length)

/-- A dynasty capture identity: the genesis table (index 0, empty log and ledger), or a
capture whose index is its log's marker count plus one. -/
def CaptureIndexed (s : Valset.Source V) : Prop :=
  (s.snapshot.index = 0 ∧ s.log = [] ∧ s.ledger = []) ∨ s.snapshot.index = markers s.log + 1

/-- The dynasty roles of a chain `L`: it installs exactly the previous table `a` and the
current table `b`, whose logs are the marker pair of `L`'s committed log and whose indices
are its marker count minus one and its marker count. -/
def DynastyRoles (S : WSystem V) (I : Valset.Interface S) (r : S.Run) (L : Ledger)
    (a b : Valset.Source V) : Prop :=
  I.governingOf r L = {a, b} ∧
    a.log = (markerPair (I.commitLog r L)).previous ∧
    b.log = (markerPair (I.commitLog r L)).current ∧
    a.snapshot.index = markers (I.commitLog r L) - 1 ∧
    b.snapshot.index = markers (I.commitLog r L)

/-- The dynasty's previous/current pair schedule: every authentic table has its capture
index; every honest reader's adopted chain installs both roles; and every quorum test uses
exactly the two roles of its candidate's parent chain, in order. -/
def PairSchedule (S : WSystem V) (I : Valset.Interface S) (r : S.Run) : Prop :=
  (∀ s, I.authentic r s → CaptureIndexed s) ∧
  ∀ v i, i ≤ (S.trace r).cuts → (S.pt r).HonestAt v ((S.trace r).cutTime i) →
    (∃ a b, DynastyRoles S I r (I.adoptedChain r v i) a b) ∧
    ∀ a b, (a, b) ∈ I.tests r v i →
      ∃ p c, DynastyRoles S I r a.chain.dropLast p c ∧ p.SameTable a ∧ c.SameTable b

end Mechanism

/-- The explicit dynamic premises: the dynasty interval covers the handoff bound, the epoch
clock and change latency are the advertised ones, and the slot verifier signs requests. -/
structure DynamicPremises (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A) : Prop where
  handoff : ∀ idx, handoffBound S A idx ≤ K.handoffInterval idx
  epoch : ∀ s, cfg.epochOf s = 4 * s / K.service.epochDuration
  latency : ∀ idx, K.service.changeLatency idx = dynastyLatency K idx
  integrity : Valset.RequestIntegrity (AsChainShape.execution S cfg)

/-- The configuration and operational shape are fixed before correctness is asserted. The
dynasty's pair schedule is part of the claim. -/
def DynamicMeetsObligationsAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (K : DynamicContract S A) : Prop :=
  let F := AsChainShape.dynamicAdapter S cfg
  Valset.DynamicShapeObligations F K.toCapabilityContract ∧
    (Shape.WSys F.shape V).Holds (fun _ => True) (PairSchedule _ F.interface)

/-- Concrete optional headline: fixed shape, progress, service and canonical membership;
arbitrary validator types and per-run PKIs remain quantified by the system. -/
def DynamicGoldilocksCorrectAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (D : DynamicContract S A) : Prop :=
  let K := D.toCapabilityContract
  let F := AsChainShape.dynamicAdapter S cfg
  Valset.DynamicExtractionFaithful F ∧
  K.base.params.OptimalFaultTolerance ∧
  Valset.DynamicCorrect (Shape.WSys F.shape V)
    (shapeProgress (Shape.unweighted F.shape) V)
    K.base F.interface K.service F.execution ∧
  (Shape.WSys F.shape V).Holds (fun _ => True) (PairSchedule _ F.interface)

/-- Actual compiled structural validity and binding failure only. Extraction,
global laws, adequacy and clean realizability are not hidden by the disjunction. -/
def DynamicGoldilocksCorrectWithExcusesAt (S : Setup) (A : ContractAssumptions S)
    (V : Type) [Fintype V] [DecidableEq V] (cfg : AsChainShape.AdapterConfig V)
    (D : DynamicContract S A) : Prop :=
  let K := D.toCapabilityContract
  let F := AsChainShape.dynamicAdapter S cfg
  let S := Shape.WSys F.shape V
  let X := shapeProgress (Shape.unweighted F.shape) V
  Valset.DynamicExtractionFaithful F ∧
    S.Holds (fun _ => True) (PairSchedule S F.interface) ∧
    S.Laws ∧ (∀ r : S.Run, r.2.StructuralValid →
      Valset.DynamicBehaviour (S.atRun r) (X.atRun r) K.base
        (F.interface.atRun r) K.service (F.execution.atRun r) ∨ r.2.BindingFailure) ∧
    Valset.Adequate S X F.interface ∧
    (K.base.params.Room (Fintype.card V) →
      Valset.WitnessRows S X K.base
        (fun r => Valset.FGObservationBudget S F.interface r ∧
          Valset.OwnerSubmitted S F.interface r)
        (fun r => Valset.PairBudget S F.interface (S.aheadDur K.base r) r ∧
          Valset.OwnerSubmitted S F.interface r) ∧
      ∃ r, S.Valid r ∧ ¬ S.Excuse r ∧
        Valset.DepositRealized S F.interface X K.base K.service r)

/-- Universal obligations under the explicit dynamic premises. -/
def DynamicMeetsObligations : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
    DynamicPremises S A V cfg K → DynamicMeetsObligationsAt S A V cfg K

/-- All implementations meeting the explicit premises, not an existential choice. -/
def DynamicGoldilocksCorrect : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
    DynamicPremises S A V cfg K → DynamicGoldilocksCorrectAt S A V cfg K

/-- The universal closure retains actual structural validity and binding excuses. -/
def DynamicGoldilocksCorrectWithExcuses : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V]
    (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
    DynamicPremises S A V cfg K → DynamicGoldilocksCorrectWithExcusesAt S A V cfg K

/-- The explicit premises are satisfiable at the useful handoff bound, for every nonempty
population. Non-vacuity of change itself is the `nonVacuous` clause of correctness.
This is a statement only; the instance supplies concrete inhabitants. -/
def DynamicPremisesRealizable : Prop :=
  ∀ (S : Setup) (A : ContractAssumptions S) (V : Type) [Fintype V] [DecidableEq V],
    0 < Fintype.card V →
    ∃ (cfg : AsChainShape.AdapterConfig V) (K : DynamicContract S A),
      DynamicPremises S A V cfg K ∧ ∀ idx, K.handoffInterval idx = handoffBound S A idx

end

end Consensus.Goldilocks.Dynasty

end

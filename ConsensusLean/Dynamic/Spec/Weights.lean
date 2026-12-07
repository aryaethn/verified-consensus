module
public import ConsensusLean.Spec.Problem.CorrectProtocol
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Weighted observations outside the static system -/

@[expose] public section
namespace Consensus

/-- Frozen, undiscounted stake, including inactivity scores fixed at capture. -/
abbrev Weight (V : Type) := V → Nat

/-- Stake in a finite set of validators. -/
def mass {V : Type} (w : Weight V) (A : Finset V) : Nat := ∑ v ∈ A, w v

/-- Total captured stake. -/
def total {V : Type} [Fintype V] (w : Weight V) : Nat := mass w Finset.univ

/-- The stock one-key-one-vote weights. -/
def unit {V : Type} : Weight V := fun _ => 1

/-- A fork-local capture identity, not merely a vector of stake. -/
structure Snapshot (V : Type) where
  index : Nat
  captureRoot : Nat
  weights : Weight V

/-- Default provenance for an unweighted protocol. -/
def unitSnapshot (V : Type) : Snapshot V := ⟨0, 0, unit⟩

/-- Current authenticated read histories and pairs consumed at this cut only.
Historical cache validations and failed honest quorum tests belong in `uses`;
old uses are not cumulatively charged after validators exit. -/
structure Observations (V Id : Type) where
  readSnapshots : Id → Set (Snapshot V) := fun _ => {unitSnapshot V}
  uses : Set (Snapshot V × Snapshot V) := ∅

/-- Reindex stake without losing the index or capture root. -/
def Snapshot.reindex {V W : Type} (e : W → V) (p : Snapshot V) : Snapshot W :=
  ⟨p.index, p.captureRoot, fun w => p.weights (e w)⟩

/-- Reindex the entire observation, including pair identities. -/
def Observations.reindex {V W Id : Type} (e : W → V) (o : Observations V Id) :
    Observations W Id where
  readSnapshots g := Snapshot.reindex e '' o.readSnapshots g
  uses := (fun pq => (pq.1.reindex e, pq.2.reindex e)) '' o.uses

/-- Observations from consecutive engine states. Reads use the current state;
consumption metadata must distinguish no-op and restart cuts, with no uses at zero. -/
structure StateWeights (V Id State : Type) where
  observe : Nat → State → State → Observations V Id := fun _ _ _ => {}

/-- The static system with read provenance and per-cut consumption added.
The underlying runs, validity and observations of the static system are unchanged. -/
structure WSystem (V : Type) extends System V where
  weights : Run → V → Nat → Observations V schema.Id := fun _ _ _ => {}

namespace WSystem

/-- Restrict validity without changing weighted observations. -/
def restrict {V : Type} (S : WSystem V) (Q : S.Run → Prop) : WSystem V :=
  { S with toSystem := S.toSystem.restrict Q }

/-- Restrict to one run without changing weighted observations. -/
def atRun {V : Type} (S : WSystem V) (r : S.Run) : WSystem V :=
  { S with toSystem := S.toSystem.atRun r }

end WSystem

/-- All observed vectors are unit, with one authentic seed shared by every
read history. Other snapshots retain their own indices and capture roots. -/
def UnitWeights {V : Type} (S : WSystem V) : Prop :=
  ∃ seed : Snapshot V, seed.weights = unit ∧
    ∀ r v i,
      (∀ g, seed ∈ (S.weights r v i).readSnapshots g) ∧
      (∀ g p, p ∈ (S.weights r v i).readSnapshots g → p.weights = unit) ∧
      (∀ p q, (p, q) ∈ (S.weights r v i).uses → p.weights = unit ∧ q.weights = unit)

end Consensus
end

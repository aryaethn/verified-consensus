module
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Client
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

/-! # Dynasty extension -/

@[expose] public section
namespace Consensus.Goldilocks.Dynasty

/-- Indexed evidence in the actual stock slashing rule. The stage-0 strong E1 timeout
disjunct is deliberately absent. The port must establish stock weakened e1 at the minimal
conflicting height; a case requiring only the timeout disjunct is a counterexample to report,
not permission to change slashing or the validator record. -/
def EvidenceAt {n : Nat} (c d : List (FGBlock n)) (j : Nat) (v : Fin n) : Prop :=
  ∃ a ∈ c.flatMap (fun b => b.atts), ∃ b ∈ d.flatMap (fun b => b.atts),
    a.val = v ∧ b.val = v ∧ FG.slashable a b ∧
      ((FG.e1 a b ∧ b.h = j) ∨ (FG.e1 b a ∧ a.h = j) ∨ (FG.e2 a b ∧ a.h = j))

/-- The critical port's exact integer target, instantiated with stock evidence and full
outer-block authentication. Both orientations are covered by the ordered chain quantifiers.
The exact counting candidates must be non-shared; their pre-states may be shared.
The evidence set is a subset of both counted quorums, not an arbitrary convicted set. -/
def ChainAccountability (gp : FGParams) : Prop :=
  ∀ c d s t, replay gp c = some s → replay gp d = some t → OuterAuthenticated gp c d →
    Conflict c d s.F t.F →
      ∃ j a b pa pb qa qb E candidateC candidateD, 1 ≤ j ∧ j ≤ min s.hF t.hF ∧
        CountedAt gp c j a qa candidateC ∧ CountedAt gp d j b qb candidateD ∧
        ¬ candidateC.IsPrefix d ∧ ¬ candidateD.IsPrefix c ∧ Uses a pa ∧ Uses b pb ∧
        Captured gp c pa ∧ Captured gp d pb ∧ pa = pb ∧ 0 < total pa.weights ∧
        E ⊆ qa ∩ qb ∧ (∀ x ∈ E, EvidenceAt c d j x) ∧
        2 * ((2 * total pa.weights + 2) / 3) - total pa.weights ≤ mass pa.weights E

end Consensus.Goldilocks.Dynasty

end

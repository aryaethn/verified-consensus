module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Regimes.BlockFinality
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Spec.Problem.Basic
public import ConsensusLean.Dynamic.Spec.Weights

public section

/-! # Finalized ancestry from shared-snapshot chain accountability

Accountability is not honest quorum intersection. The evidence supplier identifies
the shared snapshot; the budget is charged to that same snapshot and chain pair.
-/

namespace Consensus.Goldilocks.Healing.Growing

variable {P : Params} {A : NodeAC P} {ι : Type}

/-- Weighted evidence and its exclusion budget, for the same shared snapshot.
The sharing relation is supplied by the execution, not inferred from equal weights. -/
structure ChainAccountabilityFacts (tr : RunTrace A) (H : Time → Set (Fin P.n))
    (b : Time) (weights : ι → Weight (Fin P.n))
    (shared : Fin P.n → Nat → Fin P.n → Nat → A.Blk → A.Blk → ι → Prop) : Prop where
  evidence : ∀ y z k m t u, 0 ≤ t → t ≤ b → (∀ q < k, tr.time q ≤ t) → y ∈ H t →
    0 ≤ u → u ≤ b → (∀ q < m, tr.time q ≤ u) → z ∈ H u →
    ∀ X ∈ (tr.state y k).fg.tree, ∀ F ∈ (tr.state y k).fg.tree,
      F.root = ((tr.state y k).fg.σ X.root).F →
      ∀ W ∈ (tr.state z m).fg.tree,
        ((tr.state y k).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h →
        ¬ Anc (tr.HonestBlocksAt H) F W →
        ∃ cfg S, shared y k z m X W cfg ∧ total (weights cfg) ≤ 3 * mass (weights cfg) S ∧
          ∀ v ∈ S, ∃ a ∈ BlockFinality.ChainAtts tr y k X ∪ BlockFinality.ChainAtts tr z m W,
            ∃ a' ∈ BlockFinality.ChainAtts tr y k X ∪ BlockFinality.ChainAtts tr z m W,
              a.val = v ∧ FG.slashable a a'
  budget : ∀ y z k m t u, 0 ≤ t → t ≤ b → (∀ q < k, tr.time q ≤ t) → y ∈ H t →
    0 ≤ u → u ≤ b → (∀ q < m, tr.time q ≤ u) → z ∈ H u →
    ∀ X ∈ (tr.state y k).fg.tree, ∀ W ∈ (tr.state z m).fg.tree,
      ∀ cfg, shared y k z m X W cfg → ∀ S,
        (∀ v ∈ S, ∃ a ∈ BlockFinality.ChainAtts tr y k X ∪ BlockFinality.ChainAtts tr z m W,
          ∃ a' ∈ BlockFinality.ChainAtts tr y k X ∪ BlockFinality.ChainAtts tr z m W,
            a.val = v ∧ FG.slashable a a') →
        3 * mass (weights cfg) S < total (weights cfg)

/-- Strict-height finalized ancestry needs the evidence and budget of one shared snapshot,
not a globally compatible quorum family or an honest signer. -/
theorem selected_finalized_anc_of_lt_conv_upTo
    {tr : RunTrace A} {H : Time → Set (Fin P.n)} {b : Time}
    {weights : ι → Weight (Fin P.n)}
    {shared : Fin P.n → Nat → Fin P.n → Nat → A.Blk → A.Blk → ι → Prop}
    (facts : ChainAccountabilityFacts tr H b weights shared)
    {y z : Fin P.n} {k m : Nat} {t u : Time} (ht : 0 ≤ t) (hk : ∀ q < k, tr.time q ≤ t)
    (hy : y ∈ H t) (htb : t ≤ b) (hu : 0 ≤ u) (hm : ∀ q < m, tr.time q ≤ u)
    (hz : z ∈ H u) (hub : u ≤ b)
    {X F W : A.Blk} (hX : X ∈ (tr.state y k).fg.tree) (hF : F ∈ (tr.state y k).fg.tree)
    (hFr : F.root = ((tr.state y k).fg.σ X.root).F) (hW : W ∈ (tr.state z m).fg.tree)
    (hlt : ((tr.state y k).fg.σ X.root).hF < ((tr.state z m).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) F W := by
  by_contra hn
  obtain ⟨cfg, S, hshared, hmass, hevidence⟩ :=
    facts.evidence y z k m t u ht htb hk hy hu hub hm hz X hX F hF hFr W hW hlt hn
  exact (not_lt_of_ge hmass)
    (facts.budget y z k m t u ht htb hk hy hu hub hm hz X hX W hW cfg hshared S hevidence)

end Consensus.Goldilocks.Healing.Growing
end

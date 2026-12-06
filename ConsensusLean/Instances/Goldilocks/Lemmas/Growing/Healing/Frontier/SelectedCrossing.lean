module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CountedCrossing

public section

/-! # Selected held-chain crossing consumers

Native accepted certificates are mapped to observations without forgetting their
configuration, semantic root or counted height. No stock replay is imported.
-/

namespace Consensus.Goldilocks.Healing.Growing

open Consensus.ProtocolBlocks

variable {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
  {tr : RunTrace A} {H : Time → Set (Fin P.n)} {E : FGExecution P.fg K}

/-- Supply the replay-free crossing interface from native held-chain executions.
The observation map preserves the accepted certificate's root and counted height. -/
theorem selectedCrossingFacts
    (facts : Generic.SelectedQuorumFacts K tr H)
    (exec : ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      FGStoreExecution E A.genesisPayload (tr.state y i).fg)
    (genesis : ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      P.genesisBlock A.genesisPayload ∈ (tr.state y i).fg.tree)
    (counted : ∀ y i t ht hi hy, ∀ B ∈ (tr.state y i).fg.tree, ∀ cfg j root Q,
      SelectedCountedQuorum E
        (((exec y i t ht hi hy).chains B.root).map (exec y i t ht hi hy).embed) cfg j root Q →
        facts.Counted y i cfg Q root j) : Generic.SelectedCrossingFacts facts := {
  finalized := by
    intro y i t z k u ht hi hy hu hk hz X F W hX hFr hW hlt hoff
    obtain ⟨R, cfg, cfg', Q, Q', hc, hc', hw⟩ :=
      (exec y i t ht hi hy).finalized_counted_crossing (exec z k u hu hk hz)
        (genesis y i t ht hi hy) (genesis z k u hu hk hz) hX hFr hW hlt hoff
    exact ⟨R, cfg, cfg', Q, Q', counted y i t ht hi hy X hX cfg _ _ Q hc,
      counted z k u hu hk hz W hW cfg' _ R Q' hc', hw⟩
  justified := by
    intro y i t z k u ht hi hy hu hk hz B B' hB hB' he hn
    obtain ⟨cfg, cfg', Q, Q', hc, hc', hw⟩ :=
      (exec y i t ht hi hy).justified_counted_crossing (exec z k u hu hk hz)
        (genesis y i t ht hi hy) (genesis z k u hu hk hz) hB hB' he hn
    exact ⟨cfg, cfg', Q, Q', counted y i t ht hi hy B hB cfg _ _ Q hc.counted,
      counted z k u hu hk hz B' hB' cfg' _ _ Q' hc'.counted, hw⟩ }

end Consensus.Goldilocks.Healing.Growing
end

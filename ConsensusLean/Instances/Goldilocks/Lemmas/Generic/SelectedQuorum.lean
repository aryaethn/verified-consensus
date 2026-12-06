module
public import ConsensusLean.ProtocolBlocks.Lemmas.Quorum.Interface
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.SleepyLayer1

public section

/-! # Selected quorum facts at actual observations

A certificate retains the configuration and height at which its test counted.
Cache extraction needs only one honest signer; supplying an honest quorum and
sharing signers use the stronger live budget. Compatibility covers any two
counted certificates at the same height, regardless of certificate kind.
-/

namespace Consensus.Goldilocks.Generic

/-- Run-local certificate suppliers for quorum-parametric row kernels. -/
structure SelectedQuorumFacts {P : Params} {A : NodeAC P} {ι : Type}
    (K : QuorumFamily ι P.n) (tr : RunTrace A) (H : Time → Set (Fin P.n)) where
  H_antitone : Antitone H
  Counted : Fin P.n → Nat → ι → Finset (Fin P.n) → Nat → Nat → Prop
  CacheBudget : ι → Time → Prop
  LiveBudget : ι → Time → Prop
  cache_mono : ∀ cfg t t', CacheBudget cfg t → t' ≤ t → CacheBudget cfg t'
  live_mono : ∀ cfg t t', LiveBudget cfg t → t' ≤ t → LiveBudget cfg t'
  counted_quorum : ∀ y i cfg Q root j, Counted y i cfg Q root j → (K.model cfg).Q Q
  cache_quorum : ∀ y i t, 0 ≤ t → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk),
      X.root = P.genesisRoot ∨ ∃ cfg Q j, Counted y i cfg Q X.root j ∧
        ∀ v ∈ Q, ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload,
          a.val = v ∧ a.T = X.root
  cache_honest : ∀ y i cfg Q root j t, Counted y i cfg Q root j → CacheBudget cfg t →
    ∃ v ∈ Q, v ∈ H t
  honest_supply : letI := Classical.propDecidable; ∀ cfg t, LiveBudget cfg t →
    (K.model cfg).Q (Finset.univ.filter (fun v => v ∈ H t))
  compat : ∀ y i cfg Q r j y' i' cfg' Q' r' t,
    Counted y i cfg Q r j → Counted y' i' cfg' Q' r' j →
      LiveBudget cfg t → LiveBudget cfg' t → K.Compat cfg cfg'
  share : ∀ cfg cfg' t Q Q', K.Compat cfg cfg' → LiveBudget cfg t → LiveBudget cfg' t →
    (K.model cfg).Q Q → (K.model cfg').Q Q' → ∃ v ∈ Q ∩ Q', v ∈ H t

/-- Cache anchoring uses only a held naming certificate and an honest signer.
Signing provenance and cache membership are supplied by the actual node run. -/
theorem selected_cache_anchored {P : Params} {A : NodeAC P} {ι : Type}
    {K : QuorumFamily ι P.n} {tr : RunTrace A} {H : Time → Set (Fin P.n)}
    (facts : SelectedQuorumFacts K tr H) (D : SleepyLayer1.Data A)
    {b t : Time} {y : Fin P.n} {i : Nat}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (htb : t ≤ b)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.CacheBudget cfg t)
    (hsigned : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H t →
      ∃ k, k < i ∧ tr.time k ≤ t ∧ tr.SignAt a.val k a)
    (hrows : ∀ x k a, k < i → x ∈ H (tr.time k) → tr.SignAt x k a → tr.time k ≤ b →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧ SleepyLayer1.Anchored D tr H b (tr.time k) E)
    {X : A.Blk} (hX : X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk))
    (hheld : X ∈ (tr.state y i).fg.tree) : SleepyLayer1.Anchored D tr H b t X := by
  rcases facts.cache_quorum y i t ht hi hy X hX with hg | ⟨cfg, Q, j, hc, hv⟩
  · exact Or.inl hg
  obtain ⟨v, hvQ, hvH⟩ := facts.cache_honest y i cfg Q X.root j t hc
    (hbudget cfg Q X.root j hc)
  obtain ⟨Z, hZ, a, ha, hav, haT⟩ := hv v hvQ
  have hva : a.val ∈ H t := hav ▸ hvH
  obtain ⟨k, hki, hkt, hsign⟩ := hsigned Z hZ a ha hva
  obtain ⟨E, hE, hEr, hanchor⟩ := hrows a.val k a hki (facts.H_antitone hkt hva) hsign
    (hkt.trans htb)
  have hXH : X ∈ tr.HonestBlocksAt H := ⟨y, i, t, ht, hi, hy, hheld⟩
  obtain rfl : X = E := hcoh.1 hXH hE (haT.symm.trans hEr.symm)
  rcases hanchor with hg | ⟨B, he, hEB⟩
  · exact Or.inl hg
  · obtain ⟨x, j, s, hx, hjk, hjb, hevent⟩ := he
    exact Or.inr ⟨B, ⟨x, j, s, hx, hjk.trans hkt, hjb, hevent⟩, hEB⟩

end Consensus.Goldilocks.Generic
end

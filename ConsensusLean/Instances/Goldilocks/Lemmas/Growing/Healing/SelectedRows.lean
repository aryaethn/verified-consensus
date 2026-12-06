module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum

public section

/-! # Selected cache certificates and honest row supply

These leaves use the configuration retained by each counted certificate. Run-specific
signing provenance and exact report rows remain inputs; no stock replay is imported.
-/

namespace Consensus.Goldilocks.Healing.Growing

variable {P : Params} {A : NodeAC P} {ι : Type} {K : QuorumFamily ι P.n}
  {tr : RunTrace A} {H : Time → Set (Fin P.n)}

/-- A non-genesis cache root has a held naming row whose signer is still honest at the
budget horizon, which can be later than the cache observation. -/
theorem selected_cache_honest_row (facts : Generic.SelectedQuorumFacts K tr H)
    {y : Fin P.n} {i : Nat} {t d : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.CacheBudget cfg d)
    {X : A.Blk} (hX : X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk))
    (hne : X.root ≠ P.genesisRoot) :
    ∃ Z ∈ (tr.state y i).fg.tree, ∃ a ∈ Z.fgPayload, a.val ∈ H d ∧ a.T = X.root := by
  obtain hg | ⟨cfg, Q, j, hc, hv⟩ := facts.cache_quorum y i t ht hi hy X hX
  · exact (hne hg).elim
  obtain ⟨v, hvQ, hvH⟩ := facts.cache_honest y i cfg Q X.root j d hc
    (hbudget cfg Q X.root j hc)
  obtain ⟨Z, hZ, a, ha, hav, haT⟩ := hv v hvQ
  exact ⟨Z, hZ, a, ha, hav ▸ hvH, haT⟩

/-- Actual held-row provenance turns cache extraction into a historical honest signing.
Honesty is charged at the later horizon, not merely at the signature's claimed height. -/
theorem selected_cache_signed_row (facts : Generic.SelectedQuorumFacts K tr H)
    {y : Fin P.n} {i : Nat} {t d : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) (htd : t ≤ d)
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.CacheBudget cfg d)
    (hsigned : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H t →
      ∃ k < i, tr.SignAt a.val k a)
    {X : A.Blk} (hX : X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk))
    (hne : X.root ≠ P.genesisRoot) :
    ∃ k < i, ∃ a, tr.SignAt a.val k a ∧ tr.time k ≤ t ∧
      a.val ∈ H d ∧ a.val ∈ H (tr.time k) ∧ a.T = X.root := by
  obtain ⟨Z, hZ, a, ha, haH, haT⟩ :=
    selected_cache_honest_row facts ht hi hy hbudget hX hne
  obtain ⟨k, hki, hs⟩ := hsigned Z hZ a ha (facts.H_antitone htd haH)
  exact ⟨k, hki, a, hs, hi k hki, haH,
    facts.H_antitone ((hi k hki).trans htd) haH, haT⟩

/-- Cache compatibility needs one honest naming row, not quorum intersection.
The row source is compared with the held target in the coherent block universe. -/
theorem selected_cache_compatible (facts : Generic.SelectedQuorumFacts K tr H)
    {y : Fin P.n} {i : Nat} {t : Time}
    (ht : 0 ≤ t) (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j → facts.CacheBudget cfg t)
    {U : Set A.Blk} (hcoh : Coherent U) (hsub : (tr.state y i).fg.tree ⊆ U)
    {X B : A.Blk} (hX : X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk))
    (hheld : X ∈ (tr.state y i).fg.tree)
    (hgenesis : X.root = P.genesisRoot → Compatible U X B)
    (hrows : ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload, a.val ∈ H t →
      ∃ E ∈ U, E.root = a.T ∧ Compatible U E B) : Compatible U X B := by
  by_cases hg : X.root = P.genesisRoot
  · exact hgenesis hg
  obtain ⟨Z, hZ, a, ha, haH, haT⟩ :=
    selected_cache_honest_row facts ht hi hy hbudget hX hg
  obtain ⟨E, hE, hEr, hEB⟩ := hrows Z hZ a ha haH
  obtain rfl : X = E := hcoh.1 (hsub hheld) hE (haT.symm.trans hEr.symm)
  exact hEB

/-- Exact rows supplied for all validators honest at the consumption horizon form a
quorum in the proposal parent's selected configuration. The row contract may include
target, timeout and historical finality fields without reintroducing count arithmetic. -/
theorem selected_row_signers_of_reports (facts : Generic.SelectedQuorumFacts K tr H)
    {cfg : ι} {d e : Time} (hde : d ≤ e) (hbudget : facts.LiveBudget cfg e)
    (row : FG.Att P.n → Prop)
    (hreports : ∀ z ∈ H d, ∃ k a, tr.SignAt z k a ∧ a.val = z ∧
      tr.time k ≤ d ∧ row a) :
    ∃ ids : Finset (Fin P.n), (K.model cfg).Q ids ∧
      ∀ z ∈ ids, z ∈ H e ∧ ∃ k a, tr.SignAt z k a ∧ a.val = z ∧
        tr.time k ≤ d ∧ row a := by
  classical
  refine ⟨Finset.univ.filter (· ∈ H e), facts.honest_supply cfg e hbudget, ?_⟩
  intro z hz
  have hzH := (Finset.mem_filter.mp hz).2
  exact ⟨hzH, hreports z (facts.H_antitone hde hzH)⟩

end Consensus.Goldilocks.Healing.Growing
end

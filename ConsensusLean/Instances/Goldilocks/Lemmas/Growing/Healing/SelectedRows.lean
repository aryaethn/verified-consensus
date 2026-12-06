module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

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

/-- Report rows retain their original signing bound while honest supply is charged
at the later quarantine/consumption horizon. -/
theorem selected_exact_report_rows (facts : Generic.SelectedQuorumFacts K tr H)
    {cfg : ι} {cutZ d e : Time} (hde : d ≤ e)
    (hbudget : facts.LiveBudget cfg (max cutZ e))
    (σ : FG.ChainState P.n) (root : Nat)
    (hreports : ∀ z ∈ H (max cutZ d), ∃ k a, tr.SignAt z k a ∧ a.val = z ∧
      tr.time k ≤ d ∧ a.h = σ.h ∧ a.T = root ∧ a.timeout = false ∧
      (σ.previousHeightJustified → a.fin = some (σ.hj, σ.J))) :
    ∃ ids : Finset (Fin P.n), (K.model cfg).Q ids ∧
      ∀ z ∈ ids, z ∈ H (max cutZ e) ∧ ∃ k a, tr.SignAt z k a ∧ a.val = z ∧
        tr.time k ≤ d ∧ a.h = σ.h ∧ a.T = root ∧ a.timeout = false ∧
        (σ.previousHeightJustified → a.fin = some (σ.hj, σ.J)) := by
  classical
  refine ⟨Finset.univ.filter (· ∈ H (max cutZ e)),
    facts.honest_supply cfg (max cutZ e) hbudget, ?_⟩
  intro z hz
  have hh := (Finset.mem_filter.mp hz).2
  exact ⟨hh, hreports z (facts.H_antitone (max_le_max le_rfl hde) hh)⟩

/-- Finalized ancestry between independently honest observations. Crossing exposes
certificates at the same finalized height; both live budgets use the later cut. -/
theorem selected_finalized_anc_obs (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (huh : ∀ horizon ∈ tr.observationHorizon, u ≤ horizon)
    (hth : ∀ horizon ∈ tr.observationHorizon, t ≤ horizon)
    (hby : ∀ cfg Q root j, facts.Counted y m cfg Q root j → facts.LiveBudget cfg (max u t))
    (hbx : ∀ cfg Q root j, facts.Counted x i cfg Q root j → facts.LiveBudget cfg (max u t))
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsafe : ∀ Z ∈ (tr.state y m).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ V ∈ (tr.state x i).fg.tree, ∀ b ∈ V.fgPayload,
        a.val ∈ H (max u t) → ¬ FG.slashable a b)
    {X F W : A.Blk} (hX : X ∈ (tr.state y m).fg.tree)
    (hF : F ∈ (tr.state y m).fg.tree) (hFr : F.root = ((tr.state y m).fg.σ X.root).F)
    (hW : W ∈ (tr.state x i).fg.tree)
    (hlt : ((tr.state y m).fg.σ X.root).hF < ((tr.state x i).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) F W := by
  have ha := Generic.finalized_anc_with facts crossing hu hytime hy ht hxtime hx huh hth hby hbx
    (fun a b ⟨Z, hZ, ha⟩ ⟨V, hV, hb⟩ => hsafe Z hZ a ha V hV b hb)
    hcoh hX hF hFr hW hlt
  exact ha.mono (fun _ h => ⟨x, i, t, ht, hxtime, hx, h⟩)

/-- Equal justified heights at independent observations name the same root.
No compatibility between certificates at different heights is presumed. -/
theorem selected_justified_roots_eq_obs (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (huh : ∀ horizon ∈ tr.observationHorizon, u ≤ horizon)
    (hth : ∀ horizon ∈ tr.observationHorizon, t ≤ horizon)
    (hby : ∀ cfg Q root j, facts.Counted y m cfg Q root j → facts.LiveBudget cfg (max u t))
    (hbx : ∀ cfg Q root j, facts.Counted x i cfg Q root j → facts.LiveBudget cfg (max u t))
    (hsafe : ∀ Z ∈ (tr.state y m).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ V ∈ (tr.state x i).fg.tree, ∀ b ∈ V.fgPayload,
        a.val ∈ H (max u t) → ¬ FG.slashable a b)
    {B B' : A.Blk} (hB : B ∈ (tr.state y m).fg.tree) (hB' : B' ∈ (tr.state x i).fg.tree)
    (he : ((tr.state y m).fg.σ B.root).hj = ((tr.state x i).fg.σ B'.root).hj) :
    ((tr.state y m).fg.σ B.root).J = ((tr.state x i).fg.σ B'.root).J := by
  exact Generic.justified_root_eq_with facts crossing hu hytime hy ht hxtime hx huh hth hby hbx
    (fun a b ⟨Z, hZ, ha⟩ ⟨V, hV, hb⟩ => hsafe Z hZ a ha V hV b hb) hB hB' he

/-- Cached finality is below every higher held entry. The cache supplier retains
the actual finalizing carrier and its height bound, not an ancestry conclusion. -/
theorem selected_finalized_below_of_hj_lt_at (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (huh : ∀ horizon ∈ tr.observationHorizon, u ≤ horizon)
    (hth : ∀ horizon ∈ tr.observationHorizon, t ≤ horizon)
    (hby : ∀ cfg Q root j, facts.Counted y m cfg Q root j → facts.LiveBudget cfg (max u t))
    (hbx : ∀ cfg Q root j, facts.Counted x i cfg Q root j → facts.LiveBudget cfg (max u t))
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsafe : ∀ Z ∈ (tr.state y m).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ V ∈ (tr.state x i).fg.tree, ∀ b ∈ V.fgPayload,
        a.val ∈ H (max u t) → ¬ FG.slashable a b)
    (hF : (tr.state y m).fg.F ∈ (tr.state y m).fg.tree)
    (hcache : ∃ X ∈ (tr.state y m).fg.tree,
      (tr.state y m).fg.F.root = ((tr.state y m).fg.σ X.root).F ∧
        ((tr.state y m).fg.σ X.root).hF ≤ (tr.state y m).fg.hj)
    {W : A.Blk} (hW : W ∈ (tr.state x i).fg.tree)
    (hgt : (tr.state y m).fg.hj < ((tr.state x i).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) (tr.state y m).fg.F W := by
  obtain ⟨X, hX, hFr, hbound⟩ := hcache
  exact selected_finalized_anc_obs facts crossing hu hytime hy ht hxtime hx huh hth hby hbx
    hcoh hsafe hX hF hFr hW (hbound.trans_lt hgt)

/-- Equal cached justified heights identify the held cache blocks, using the
actual justification carriers supplied by each store. -/
theorem selected_cache_justified_eq_obs (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (huh : ∀ horizon ∈ tr.observationHorizon, u ≤ horizon)
    (hth : ∀ horizon ∈ tr.observationHorizon, t ≤ horizon)
    (hby : ∀ cfg Q root j, facts.Counted y m cfg Q root j → facts.LiveBudget cfg (max u t))
    (hbx : ∀ cfg Q root j, facts.Counted x i cfg Q root j → facts.LiveBudget cfg (max u t))
    (hcoh : Coherent (tr.HonestBlocksAt H))
    (hsafe : ∀ Z ∈ (tr.state y m).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ V ∈ (tr.state x i).fg.tree, ∀ b ∈ V.fgPayload,
        a.val ∈ H (max u t) → ¬ FG.slashable a b)
    (hJy : (tr.state y m).fg.J ∈ (tr.state y m).fg.tree)
    (hJx : (tr.state x i).fg.J ∈ (tr.state x i).fg.tree)
    (hcy : ∃ B ∈ (tr.state y m).fg.tree,
      ((tr.state y m).fg.σ B.root).J = (tr.state y m).fg.J.root ∧
        ((tr.state y m).fg.σ B.root).hj = (tr.state y m).fg.hj)
    (hcx : ∃ B ∈ (tr.state x i).fg.tree,
      ((tr.state x i).fg.σ B.root).J = (tr.state x i).fg.J.root ∧
        ((tr.state x i).fg.σ B.root).hj = (tr.state x i).fg.hj)
    (he : (tr.state y m).fg.hj = (tr.state x i).fg.hj) :
    (tr.state y m).fg.J = (tr.state x i).fg.J := by
  exact Generic.cache_J_eq_with facts crossing hu hytime hy ht hxtime hx huh hth hby hbx
    (fun a b ⟨Z, hZ, ha⟩ ⟨V, hV, hb⟩ => hsafe Z hZ a ha V hV b hb)
    hcoh hJy hJx hcy hcx he

section HistoricalSafety

variable {law : OnBlockLaw P A.Payload} {labels : RunTrace.EventLabels A}
  {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {sg : A.Msg → Fin P.n} {ini : Fin P.n → A.State}
  {ownOrigin : Fin P.n → Nat → A.Blk → Prop}

/-- Historical client safety supplies the selected observation consumers' held-row
premise. Valid inputs are required only at actual honest successful signing cuts. -/
theorem selected_held_rows_safe_with
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t) :
    ∀ Z ∈ (tr.state y m).fg.tree, ∀ a ∈ Z.fgPayload,
      ∀ V ∈ (tr.state x i).fg.tree, ∀ b ∈ V.fgPayload,
        a.val ∈ H (max u t) → ¬ FG.slashable a b := by
  intro Z hZ a ha V hV b hb hav
  exact Generic.held_atts_safe_at_fromWith hrun hinput hu hytime hy ht hxtime hx
    (le_max_left _ _) (le_max_right _ _) a b ⟨Z, hZ, ha⟩ ⟨V, hV, hb⟩ hav

/-- The selected Report ancestry consumer with held-row safety discharged by
the actual law-parametric client history, rather than a stock reachability premise. -/
theorem selected_finalized_anc_obs_with (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {y x : Fin P.n} {m i : Nat} {u t : Time}
    (hu : 0 ≤ u) (hytime : ∀ k < m, tr.time k ≤ u) (hy : y ∈ H u)
    (ht : 0 ≤ t) (hxtime : ∀ k < i, tr.time k ≤ t) (hx : x ∈ H t)
    (huh : ∀ horizon ∈ tr.observationHorizon, u ≤ horizon)
    (hth : ∀ horizon ∈ tr.observationHorizon, t ≤ horizon)
    (hby : ∀ cfg Q root j, facts.Counted y m cfg Q root j → facts.LiveBudget cfg (max u t))
    (hbx : ∀ cfg Q root j, facts.Counted x i cfg Q root j → facts.LiveBudget cfg (max u t))
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {X F W : A.Blk} (hX : X ∈ (tr.state y m).fg.tree)
    (hF : F ∈ (tr.state y m).fg.tree) (hFr : F.root = ((tr.state y m).fg.σ X.root).F)
    (hW : W ∈ (tr.state x i).fg.tree)
    (hlt : ((tr.state y m).fg.σ X.root).hF < ((tr.state x i).fg.σ W.root).h) :
    Anc (tr.HonestBlocksAt H) F W :=
  selected_finalized_anc_obs facts crossing hu hytime hy ht hxtime hx huh hth hby hbx hcoh
    (selected_held_rows_safe_with hrun hinput hu hytime hy ht hxtime hx) hX hF hFr hW hlt

end HistoricalSafety

end Consensus.Goldilocks.Healing.Growing
end

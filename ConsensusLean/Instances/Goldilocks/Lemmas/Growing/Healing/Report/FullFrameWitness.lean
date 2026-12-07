module
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.HeldSafety
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.HeldSafetyAt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.SelectedQuorum

public section

/-! # The full P-U frame has a viable witness

Moved from `Leaves` so that suppliers upstream of `ReportFollow` (`FollowWrite`) can read it. -/

namespace Consensus.Goldilocks.Healing

variable {P : Params} {ACP : Type} {st : Store P ACP}

private theorem full_frame_viable_witness_of_max {acp₀ : ACP}
    (hr : st.Reachable acp₀)
    (hF : ∀ Q ∈ st.tree, (st.σ Q.root).h = st.hmax → st.Anc st.F Q) :
    ∃ Q ∈ st.toFrame.tree, Q ∈ st.toFrame.viableHeads ∧
      st.toFrame.Anc st.toFrame.F Q := by
  obtain ⟨_, _, _, _, _, ⟨Q, hQ, hheight⟩, _⟩ := Store.cache_invariants _ _ _ _ hr
  have hFQ := hF Q hQ hheight
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [Store.toFrame_tree]
    exact ⟨hQ, hFQ⟩
  · rw [Store.toFrame_viableHeads]
    exact ⟨hQ, hFQ, (Store.isViable_iff _ _).2 (Or.inl hheight.ge)⟩
  · change Anc st.toFrame.tree st.toFrame.F Q
    rw [Store.toFrame_tree, Store.toFrame_F]
    exact Anc.restrict .refl hFQ

end Consensus.Goldilocks.Healing

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}

/-- Selected cache certificates put a held maximum-height witness above finality.
Only actual signing inputs and the observed cache carriers are supplied. -/
theorem full_frame_viable_witness_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, tr.time i ≤ horizon)
    (hbudget : ∀ cfg Q root j, facts.Counted y i cfg Q root j →
      facts.LiveBudget cfg (tr.time i))
    (hF : (tr.state y i).fg.F ∈ (tr.state y i).fg.tree)
    (hcarrier : ∃ X ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ X.root).F = (tr.state y i).fg.F.root ∧
      ((tr.state y i).fg.σ X.root).hF ≤ (tr.state y i).fg.hj)
    (hj : (tr.state y i).fg.hj < (tr.state y i).fg.hmax)
    (hmax : ∃ Q ∈ (tr.state y i).fg.tree,
      ((tr.state y i).fg.σ Q.root).h = (tr.state y i).fg.hmax) :
    ∃ Q ∈ (Node.frame (tr.state y i)).tree,
      Q ∈ (Node.frame (tr.state y i)).viableHeads ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F Q := by
  have ht := hrun.time_nonneg i
  have hi : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => hrun.time_mono hk.le
  obtain ⟨Q, hQ, hheight⟩ := hmax
  have hFQ := Generic.cache_F_anc_with facts crossing ht hi hy ht hi hy
    hhorizon hhorizon hbudget hbudget
    (Generic.held_atts_safe_at_fromWith hrun.toLocalRun hinput ht hi hy ht hi hy le_rfl le_rfl)
    hcoh hF hcarrier hQ
    (by omega)
  simp only [Node.frame_eq]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [Store.toFrame_tree]
    exact ⟨hQ, hFQ⟩
  · rw [Store.toFrame_viableHeads]
    exact ⟨hQ, hFQ, (Store.isViable_iff _ _).2 (Or.inl hheight.ge)⟩
  · change Anc (tr.state y i).fg.toFrame.tree (tr.state y i).fg.toFrame.F Q
    rw [Store.toFrame_tree, Store.toFrame_F]
    exact Anc.restrict .refl hFQ

/-- The full P-U frame has a viable maximum-height witness above its finalized root. -/
theorem full_frame_viable_witness_at {proposer : Nat → Fin sp.n}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
    {tr : GoldilocksTrace sp} {ini}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (_hnc : Compose.NoCollRun dg tr) {y : Fin sp.n} {i : Nat}
    (hy : y ∈ H (tr.time i))
    (hf : (H (tr.time i))ᶜ.ncard < 2 * sp.toParams.fg.q - sp.n) :
    ∃ Q ∈ (Node.frame (tr.state y i)).tree,
      Q ∈ (Node.frame (tr.state y i)).viableHeads ∧
      (Node.frame (tr.state y i)).Anc (Node.frame (tr.state y i)).F Q := by
  have ht := hrun.time_nonneg i
  have hle : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => hrun.time_mono hk.le
  have hr := Compose.Growing.reachable_at hrun ht hy hle
  simp only [Node.frame_eq]
  apply full_frame_viable_witness_of_max hr
  intro Q hQ hheight
  exact Goldilocks.Store.F_anc_of_hmax_le_of_safe hr hr
    (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1 subset_rfl subset_rfl hf
    (Healing.Growing.held_atts_safe_at hrun ht hle hy ht hle hy le_rfl le_rfl) hQ hheight.ge

end Consensus.Goldilocks.Healing.Growing

end

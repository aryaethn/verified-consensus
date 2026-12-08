module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Internal

public section

/-! # Accountable safety from height-indexed replay witnesses -/

namespace Consensus.Goldilocks.FGExecution

open FG

variable {ι : Type} {gp : FGParams} {K : QuorumFamily ι gp.n} (E : FGExecution gp K)

/-- Finality signers are a quorum at an accepted certificate index, not necessarily
the terminal configuration. -/
theorem finalized_quorum {c : List E.Block} {s : E.State}
    (h : E.replay c = some s) (hF : 1 ≤ (E.view s).hF) :
    ∃ i Q, E.CountedQuorum c i Q ∧ ∀ v ∈ Q,
      ∃ a ∈ gp.chainAtts (c.map E.block),
        a.val = v ∧ a.fin = some ((E.view s).hF, (E.view s).F) := by
  obtain ⟨i, Q, hQ, hv⟩ := E.replay_counted_finality h hF
  exact ⟨i, Q, hQ.forget E, hv⟩

/-- Crossing and finalization certificates expose their own accepted indices. -/
theorem finalization_meets_crossing {c₁ c₂ : List E.Block} {s₁ s₂ : E.State}
    (h₁ : E.replay c₁ = some s₁) (h₂ : E.replay c₂ = some s₂)
    (hF : 1 ≤ (E.view s₁).hF) (hlt : (E.view s₁).hF < (E.view s₂).h)
    (hnot : (E.view s₁).F ∉ gp.roots (c₂.map E.block)) :
    ∃ i j Q₁ Q₂, E.CountedQuorum c₁ i Q₁ ∧ E.CountedQuorum c₂ j Q₂ ∧
      ∀ v ∈ Q₁ ∩ Q₂, ∃ a ∈ gp.chainAtts (c₁.map E.block),
        ∃ b ∈ gp.chainAtts (c₂.map E.block), a.val = v ∧ slashable a b := by
  obtain ⟨i, Q₁, hQ₁, hv₁⟩ := E.finalized_quorum h₁ hF
  obtain ⟨R, hR, j, Q₂, hQ₂, hv₂⟩ := E.replay_counted_crossing h₂ _ hF hlt
  refine ⟨i, j, Q₁, Q₂, hQ₁, hQ₂.forget E, fun v hv => ?_⟩
  obtain ⟨a, ha, rfl, hfa⟩ := hv₁ v (Finset.mem_inter.1 hv).1
  obtain ⟨b, hb, hvb, hbh, rfl⟩ := hv₂ a.val (Finset.mem_inter.1 hv).2
  refine ⟨a, ha, b, hb, rfl, hvb.symm,
    Or.inl ⟨((E.view s₁).hF, (E.view s₁).F), by simp [hfa], hbh, ?_⟩⟩
  intro he
  exact hnot (by simpa [he] using hR)

end Consensus.Goldilocks.FGExecution

namespace Consensus.Goldilocks.FG

namespace FGParams

variable (gp : FGParams)

/-- A positive finalized height has a quorum of signed finality pairs on its chain. -/
theorem finalized_quorum {c : List (FGBlock gp.n)} {σ : ChainState gp.n}
    (h : gp.chainState c = some σ) (hF : 1 ≤ σ.hF) :
    ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q,
      ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.fin = some (σ.hF, σ.F) := by
  obtain ⟨i, Q, hQ, hv⟩ := (FGExecution.stock gp).finalized_quorum
    ((FGExecution.stock_replay gp c).trans h) hF
  rw [FGExecution.countedQuorum_iff] at hQ
  obtain ⟨pre, B, suf, s, t, he, hs, ht, hi, _, hq⟩ := hQ
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq
  exact ⟨Q, hq, by simpa using hv⟩

/-- **G1.2.** A finalization at `j ≥ 1` on one chain meets the crossing of `j` on a chain
without the finalized block in `2q − n` validators with an E1 pair. -/
theorem finalization_meets_crossing {c₁ c₂ : List (FGBlock gp.n)}
    {σ₁ σ₂ : ChainState gp.n} (h₁ : gp.chainState c₁ = some σ₁)
    (h₂ : gp.chainState c₂ = some σ₂) (hF : 1 ≤ σ₁.hF) (hlt : σ₁.hF < σ₂.h)
    (hnot : σ₁.F ∉ gp.roots c₂) :
    ∃ S : Finset (Fin gp.n), 2 * gp.q - gp.n ≤ S.card ∧
      ∀ v ∈ S, ∃ a ∈ gp.chainAtts c₁, ∃ b ∈ gp.chainAtts c₂, a.val = v ∧ slashable a b := by
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hv⟩ :=
    (FGExecution.stock gp).finalization_meets_crossing
      ((FGExecution.stock_replay gp c₁).trans h₁)
      ((FGExecution.stock_replay gp c₂).trans h₂) hF hlt (by simpa using hnot)
  rw [FGExecution.countedQuorum_iff] at hQ₁ hQ₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ := hQ₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ := hQ₂
  rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hq₁ hq₂
  exact ⟨Q₁ ∩ Q₂, (quorum_intersection gp Q₁ Q₂ hq₁ hq₂).1, by simpa using hv⟩

end FGParams

/-- **G1.3** (with G1.2 as its core). -/
theorem accountable_safety (gp : FGParams) : AccountableSafety gp := by
  intro c₁ c₂ σ₁ σ₂ h₁ h₂ hn₁ hn₂
  obtain ⟨-, -, -, -, hg₁, -⟩ := chain_invariants gp c₁ σ₁ h₁
  obtain ⟨-, hFj₂, hjh₂, -, hg₂, -⟩ := chain_invariants gp c₂ σ₂ h₂
  obtain ⟨-, hFj₁, hjh₁, -⟩ := chain_invariants gp c₁ σ₁ h₁
  have hgen : ∀ c, gp.genesis ∈ gp.roots c := fun c => List.mem_cons_self
  have hF₁ : 1 ≤ σ₁.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₁ (hg₁ h ▸ hgen c₂)
  have hF₂ : 1 ≤ σ₂.hF := Nat.one_le_iff_ne_zero.2 fun h => hn₂ (hg₂ h ▸ hgen c₁)
  rcases le_total σ₁.hF σ₂.hF with hle | hle
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₁ h₂ hF₁ (by omega) hn₁
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_left _ ha, b, List.mem_append_right _ hb, h⟩⟩
  · obtain ⟨S, hS, hv⟩ := gp.finalization_meets_crossing h₂ h₁ hF₂ (by omega) hn₂
    exact ⟨S, hS, fun v h => let ⟨a, ha, b, hb, h⟩ := hv v h
      ⟨a, List.mem_append_right _ ha, b, List.mem_append_left _ hb, h⟩⟩

end Consensus.Goldilocks.FG
end

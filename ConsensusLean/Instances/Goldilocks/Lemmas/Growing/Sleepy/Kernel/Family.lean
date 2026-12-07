module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry

/-! # Healed family ancestry from bounded frame geometry -/

public section
namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

private theorem lock_below_origin
    {x : Fin sp.n} {i s : Nat}
    (frame : ∀ ell, tr.projAC.CallAt x i ell → ell.frame.tree ⊆ tr.HonestBlocksAt H)
    {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (h : (∃ CV, AC.FastLockAt tr.projAC x i s C CV) ∨ AC.SlowLockAt tr.projAC x i s C) :
    ∃ O OV, (AC.ResultAt tr.projAC x i s O OV ∨ AC.OptimisticLockAt tr.projAC x i s O OV) ∧
      Anc (tr.HonestBlocksAt H) C O := by
  rcases h with ⟨CV, ⟨ell, O, hu, hconf, hdeep, _⟩ | hop⟩ | ⟨ell, O, hu, hconf, hdeep⟩
  · exact ⟨O, _, Or.inl ⟨ell, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frame ell hu.1)⟩
  · exact ⟨C, CV, Or.inr hop, .refl⟩
  · exact ⟨O, _, Or.inl ⟨ell, hu, hconf, rfl⟩,
      ((AC.deepest_mem hdeep).1.1.2.2).mono (frame ell hu.1)⟩

theorem healed_below_origin
    (hanti : Antitone H) {b g : Time}
    (frame : ∀ x i ell, x ∈ H (tr.time i) → tr.time i ≤ b →
      tr.projAC.CallAt x i ell → ell.frame.tree ⊆ tr.HonestBlocksAt H)
    (high : ∀ x i s C, Healing.Growing.HighOrigin tr H g x i s C → tr.time i ≤ b →
      ∃ D CV, AC.FastLockAt tr.projAC x i s D CV ∧ Anc (tr.HonestBlocksAt H) C D)
    {rL rO : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hC : HealedOrigin tr H g rL rO C s b) :
    ∃ O, OriginWithin tr H O s b ∧ Anc (tr.HonestBlocksAt H) C O := by
  rcases healedOrigin_iff.mp hC with ⟨_, h⟩ | ⟨_, h⟩ | ⟨x, i, hib, ho⟩
  · exact ⟨C, h, .refl⟩
  · obtain ⟨x, i, hx, hib, h⟩ := lockWithin_iff.mp h
    obtain ⟨O, OV, hO, hCO⟩ := lock_below_origin (fun ell hc => frame x i ell hx hib hc) h
    exact ⟨O, originWithin_iff.mpr ⟨x, i, OV, hx, hib, hO⟩, hCO⟩
  · have hx := hanti (le_max_right _ _) ho.1
    obtain ⟨D, CV, hfl, hCD⟩ := high x i s C ho hib
    obtain ⟨O, OV, hO, hDO⟩ := lock_below_origin (fun ell hc => frame x i ell hx hib hc)
      (Or.inl ⟨CV, hfl⟩)
    exact ⟨O, originWithin_iff.mpr ⟨x, i, OV, hx, hib, hO⟩, hCD.trans hDO⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end

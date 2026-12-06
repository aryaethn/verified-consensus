module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed

public section

/-! # Healed-member compatibility from source suppliers

Different labels compare through a later origin's supporting vote. Equal labels
compare through their underlying origins; below the lock floor both members are
high origins. The execution model is confined to the supplied source facts.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}

theorem member_compatible
    (hU : Coherent (tr.HonestBlocksAt H)) {g b : Time} {rL rO : Nat}
    (hfloor : rL ≤ rO)
    (below : ∀ C s, HealedOrigin tr H g rL rO C s b →
      ∃ O, OriginWithin tr H O s b ∧ Anc (tr.HonestBlocksAt H) C O)
    (supporter : ∀ C s, rL ≤ s → OriginWithin tr H C s b →
      ∃ z j e, z ∈ H (tr.time j) ∧ tr.time j ≤ b ∧ AC.VoteAt tr.projAC z j e ∧
        e.msg.slot = s ∧ AC.VoteExtends (tr.HonestBlocksAt H) e.msg C)
    (votes : ∀ C s, HealedOrigin tr H g rL rO C s b →
      ∀ y i e, HVoteAt tr H y i e → tr.time i ≤ b → s < e.msg.slot →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg C)
    (same : ∀ C C' s, rL ≤ s → OriginWithin tr H C s b → OriginWithin tr H C' s b →
      Compatible (tr.HonestBlocksAt H) C C')
    (high : ∀ x i s C x' i' s' C',
      Healing.Growing.HighOrigin tr H g x i s C → tr.time i ≤ b →
      Healing.Growing.HighOrigin tr H g x' i' s' C' → tr.time i' ≤ b →
      Compatible (tr.HonestBlocksAt H) C C')
    {C C' : AC.Blk sp.n (List (FG.Att sp.n))} {s s' : Nat}
    (hC : HealedOrigin tr H g rL rO C s b)
    (hC' : HealedOrigin tr H g rL rO C' s' b) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have ordered : ∀ {C C' s s'}, HealedOrigin tr H g rL rO C s b →
      HealedOrigin tr H g rL rO C' s' b → s < s' → rL ≤ s' →
      Compatible (tr.HonestBlocksAt H) C C' := by
    intro C C' s s' hC hC' hss hrs
    obtain ⟨O, hO, hCO⟩ := below C' s' hC'
    obtain ⟨z, j, e, hz, hjb, hv, hes, Hd, hHd, he, hOH⟩ := supporter O s' hrs hO
    obtain ⟨Hd', hHd', he', hCH⟩ := votes C s hC z j e
      (hVoteAt_iff.mpr ⟨hz, hv⟩) hjb (by omega)
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (he'.trans he.symm)
    exact AC.anc_total hU hCH (hCO.trans hOH)
  have floor : ∀ {C s}, HealedOrigin tr H g rL rO C s b →
      rL ≤ s ∨ ∃ x i, tr.time i ≤ b ∧ Healing.Growing.HighOrigin tr H g x i s C := by
    intro C s hC
    rcases healedOrigin_iff.mp hC with ⟨hs, -⟩ | ⟨hs, -⟩ | h
    · exact Or.inl (hfloor.trans hs)
    · exact Or.inl hs
    · exact Or.inr h
  have high_or : rL ≤ s ∨ rL ≤ s' ∨ Compatible (tr.HonestBlocksAt H) C C' := by
    rcases floor hC with h | ⟨x, i, hib, ho⟩
    · exact Or.inl h
    rcases floor hC' with h | ⟨x', i', hib', ho'⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (high x i s C x' i' s' C' ho hib ho' hib'))
  rcases high_or with hrs | hrs | h
  rotate_right
  · exact h
  all_goals
    rcases lt_trichotomy s s' with hlt | rfl | hgt
    · exact ordered hC hC' hlt (by omega)
    · obtain ⟨O, hO, hCO⟩ := below C s hC
      obtain ⟨O', hO', hCO'⟩ := below C' s hC'
      rcases same O O' s (by omega) hO hO' with h | h
      · exact AC.anc_total hU (hCO.trans h) hCO'
      · exact AC.anc_total hU hCO (hCO'.trans h)
    · exact (ordered hC' hC hgt (by omega)).symm

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

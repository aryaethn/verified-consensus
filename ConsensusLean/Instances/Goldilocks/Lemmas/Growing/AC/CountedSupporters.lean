module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Counted writer votes are supporters at a carrying vote

The writer `X` and the voter `y` are honest at their own cuts. Each validator counted by `X`'s
fast count for `C` (slot `s`) is a supporter of every ancestor `B` of `C` in `y`'s merged view of
slot `s + 1`, when `y` carries the counted votes and every merged vote of slot `s` is in `X`'s
pool or makes its validator an equivocator there (the writer-pool condition): the carried vote,
or the two votes of its validator that `y` holds instead, are merged votes, so the validator does
not equivocate there, and `AC.carried_supporterU` on the prefix through `y`'s vote applies. -/

namespace Consensus.Goldilocks.AC.Growing

variable {FGP : Type} {sp : ACParams}
  {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {proposer : Nat → Fin sp.n}

/-- **Carrying a fast count carries its supporters** to each ancestor `B` of the counted block. -/
theorem carried_counted_supporters {ini} (hrun : ACRun proposer tr H U ini)
    {X y : Fin sp.n} {i₀ i s : Nat} (hX : X ∈ H (tr.time i₀)) (hy : y ∈ H (tr.time i))
    {B C : Blk sp.n FGP} {ℓX ℓ : ACLabel (goldilocksAC sp FGP)} {e : Em sp FGP}
    (hcX : tr.CallAt X i₀ ℓX) (hc : CastAt tr y i ℓ e) (hs : e.msg.slot = s + 1)
    (hBC : Anc U B C)
    (hcarry : CarryAt tr U y i e s (fastCounted sp (tr.state X i₀) ℓX.frame s C))
    (hviab : ViableAtVote ℓ e (s + 1) B)
    (hd : ∀ v ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes, v.slot = s →
      v ∈ (tr.state X i₀).pool s ∨ v.val ∈ equivocators {w | w ∈ (tr.state X i₀).pool s}) :
    {w | ∃ v ∈ fastCounted sp (tr.state X i₀) ℓX.frame s C, v.val = w} ⊆
      supporters ℓ.frame (mergedVoteView sp e.readPoint ℓ.frame (s + 1)) s B := by
  have hrX := hrun.localRun.upTo (hrun.localRun.time_nonneg i₀)
  have hry := hrun.upTo (hrun.localRun.time_nonneg i)
  have hcX' := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hcX⟩
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hU := hrun.localRun.coherent
  obtain ⟨hΦX, hΦXU⟩ := frameIn_of_callU hrX.toU hX hcX'
  obtain ⟨hΦ, _⟩ := frameIn_of_callU hry.localRun.toU hy hc'.1
  have hCt : B ∈ ℓ.frame.tree := by
    rcases hviab with h | h
    · exact h.1.1
    · exact mem_of_anc h hΦ.rooted.1
  have hone : ∀ w ∉ equivocators {x | x ∈ (tr.state X i₀).pool s}, ∀ v₁ v₂,
      v₁ ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes →
      v₂ ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes →
      v₁.val = w → v₂.val = w → v₁ = v₂ := by
    intro w hw v₁ v₂ h₁ h₂ hv₁ hv₂
    by_contra hne
    rcases hd v₁ h₁ (merged_vote_slotU hry.localRun.toU hry.vstart hy hc' v₁ h₁)
      with h₁' | h₁'
    · rcases hd v₂ h₂ (merged_vote_slotU hry.localRun.toU hry.vstart hy hc' v₂ h₂)
      with h₂' | h₂'
      · exact hw ⟨v₁, h₁', v₂, h₂', hne, hv₁, hv₂⟩
      · exact hw (hv₂ ▸ h₂')
    · exact hw (hv₁ ▸ h₁')
  rintro w ⟨v, ⟨hvp, hvw, hvres, hvanc⟩, rfl⟩
  have hst := Trace.upTo_state tr X (d := tr.time i₀) (i := i₀)
    (fun _ hk => hrun.localRun.time_mono hk.le)
  have hvp' : v ∈ ((tr.upTo (tr.time i₀)).state X i₀).pool s := hst.symm ▸ hvp
  have hvs := state_pool_slotU sp hrX.toU hrun.vstart hX i₀ s v hvp'
  obtain ⟨Hd, hHd, hHdr, hHds⟩ : ∃ Hd ∈ ℓX.frame.tree, Hd.root = v.head ∧ Hd.slot ≤ v.slot := by
    exact (resolutionTime_elim hvres).1
  have hCHd : Anc U C Hd := by
    obtain ⟨R, hR, hRr, hCR⟩ := hvanc
    obtain rfl : R = Hd := hU.1 (hΦXU hR) (hΦXU hHd) (hRr.trans hHdr.symm)
    exact Anc.mono hΦXU hCR
  have hheld : HeldBefore e.readPoint v (sp.ts s + 3 * sp.Δ) := by
    rcases hcarry.holds v ⟨hvp, hvw, hvres, hvanc⟩ with h |
      ⟨v₁, v₂, h12, _, _, hv₁, hv₂, hs₁, hs₂, hh₁, hh₂⟩
    · exact h
    · exfalso
      have hm : ∀ u, u.slot = s → HeldBefore e.readPoint u (sp.ts s + 3 * sp.Δ) →
          u ∈ (mergedVoteView sp e.readPoint ℓ.frame (s + 1)).votes := by
        intro u hus hu
        refine Or.inl (List.mem_filter.mpr ⟨?_, ?_⟩)
        · simp only [ACState.poolAt, show ¬ (((s + 1 : Nat) : Int) - 1 < 0) by omega, ite_false]
          simpa [hus] using hu.1
        · simpa [freeze] using hu.2
      exact h12 (hone _ hvw v₁ v₂ (hm v₁ hs₁ hh₁) (hm v₂ hs₂ hh₂) hv₁ hv₂)
  obtain ⟨Hv, hHv, hHvr, hacc⟩ := hcarry.heads v ⟨hvp, hvw, hvres, hvanc⟩
  have hEq : Hd = Hv := hU.1 (hΦXU hHd) hHv (hHdr.trans hHvr.symm)
  subst Hd
  have hacc' : AcceptedBefore (tr.upTo (tr.time i)) y Hv (sp.ts s + 3 * sp.Δ) := by
    have hT : sp.ts s + 3 * sp.Δ < tr.time i := by
      have hslot : e.msg.slot = sp.slot (tr.time i) := (castAt_specU hry.localRun.toU hy hc').2.1
      have h := (ts_le_iff_le_slot sp (hrun.localRun.time_nonneg i) ((s : Int) + 1)).mpr
        (by rw [← hslot, hs]; push_cast; rfl)
      have hΔ := sp.toParams.hΔ
      simp only [ACParams.ts] at h ⊢
      linarith
    rcases hacc Hv Relation.ReflTransGen.refl with hg | ⟨k, hk, ht⟩
    · exact Or.inl hg
    · exact Or.inr ⟨k, (ACTrace.upTo_acceptAt (A := goldilocksAC sp FGP)).mpr
        ⟨ht.le.trans hT.le, hk⟩, ht⟩
  refine carried_supporterU hry.toU hy hc' hs hCt hvs hheld
    ⟨Hv, hHv, hHvr, hvs ▸ hHds, hBC.trans hCHd, hacc'⟩ fun hq => ?_
  obtain ⟨x, hx, x', hx', hne, hxv, hx'v⟩ := hq
  exact hne (hone _ hvw x x' hx hx' hxv hx'v)

end Consensus.Goldilocks.AC.Growing

end

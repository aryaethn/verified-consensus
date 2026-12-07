module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Opponents
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission

public section

/-! # Finite latest-result induction on the native AC trace

The domain and transfer suppliers read each cast at its own cut. Strong cut
induction supplies earlier honest votes to both transfers; the later transfer
also receives all votes of its preceding label, whose cuts are strictly earlier.
No FG run, reset premises, quorum family or service policy enters this kernel.
-/

namespace Consensus.Goldilocks.AC.Growing

/-- Later votes extend a result prefix when the domain and the first and later
transfers preserve it. Each supplier may use the strictly earlier honest votes. -/
theorem latest_result_prefix_votes
    {sp : ACParams} {FGP : Type} {tr : GTrace sp FGP}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
    (hac : ACRun proposer tr H U ini) {b : Time} {s : Nat} {B : Blk sp.n FGP}
    (hdomain : ∀ y i ell e, y ∈ H (tr.time i) → CastAt tr y i ell e →
      tr.time i ≤ b → s < e.msg.slot →
      (∀ z q e', q < i → z ∈ H (tr.time q) → VoteAt tr z q e' →
        s < e'.msg.slot → VoteExtends U e'.msg B) →
      Anc U B ell.frame.F ∨
        B ∈ ell.frame.viableTree (voterBlockTree sp e.readPoint ell.frame e.msg.slot))
    (hfirst : ∀ y i ell e, y ∈ H (tr.time i) → CastAt tr y i ell e →
      tr.time i ≤ b → e.msg.slot = s + 1 →
      Anc U ell.frame.F B →
      B ∈ ell.frame.viableTree (voterBlockTree sp e.readPoint ell.frame e.msg.slot) →
      (∀ z q e', q < i → z ∈ H (tr.time q) → VoteAt tr z q e' →
        s < e'.msg.slot → VoteExtends U e'.msg B) → VoteExtends U e.msg B)
    (hlater : ∀ y i ell e m, y ∈ H (tr.time i) → CastAt tr y i ell e →
      tr.time i ≤ b → e.msg.slot = m + 1 → s < m →
      Anc U ell.frame.F B →
      B ∈ ell.frame.viableTree (voterBlockTree sp e.readPoint ell.frame e.msg.slot) →
      (∀ z q e', q < i → z ∈ H (tr.time q) → VoteAt tr z q e' →
        s < e'.msg.slot → VoteExtends U e'.msg B) →
      (∀ z q e', z ∈ H (tr.time q) → VoteAt tr z q e' → e'.msg.slot = m →
        VoteExtends U e'.msg B) → VoteExtends U e.msg B) :
    ∀ i, tr.time i ≤ b → ∀ y, y ∈ H (tr.time i) → ∀ ell e,
      CastAt tr y i ell e → s < e.msg.slot → VoteExtends U e.msg B := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hib y hy ell e hc hs
  have hprior : ∀ z q e', q < i → z ∈ H (tr.time q) → VoteAt tr z q e' →
      s < e'.msg.slot → VoteExtends U e'.msg B := by
    rintro z q e' hqi hz ⟨ell', hc'⟩ hse
    exact ih q hqi ((hac.localRun.time_mono hqi.le).trans hib) z hz ell' e' hc' hse
  have hr := hac.upTo (hac.localRun.time_nonneg i)
  have hc' := upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hPhi, hPhiU⟩ := frameIn_of_callU hr.localRun.toU hy hc'.1
  have hsl := (castAt_specU hr.localRun.toU hy hc').2.1
  change e.msg.slot = sp.slot (tr.time i) at hsl
  rcases hdomain y i ell e hy hc hib hs hprior with hBF | hv
  · obtain ⟨⟨D, hD, hDr, hFD⟩, -⟩ :=
      Compose.cast_head_fcRoot hr.localRun hr.vstart hy hc'
    exact ⟨D, hPhiU hD, hDr, hBF.trans (hFD.mono hPhiU)⟩
  have hFB : Anc U ell.frame.F B := (hPhi.rooted.2 B hv.1.1).mono hPhiU
  by_cases hf : e.msg.slot = s + 1
  · exact hfirst y i ell e hy hc hib hf hFB hv hprior
  · obtain ⟨m, hm⟩ : ∃ m, e.msg.slot = m + 1 := ⟨e.msg.slot - 1, by omega⟩
    apply hlater y i ell e m hy hc hib hm (by omega) hFB hv hprior
    rintro z q e' hz ⟨ell', hcq⟩ hslot
    have hqi : q < i := by
      by_contra hn
      have hq := (castAt_specU (hac.upTo (hac.localRun.time_nonneg q)).localRun.toU hz
        (upTo_castAt.mpr ⟨le_rfl, hcq⟩)).2.1
      change e'.msg.slot = sp.slot (tr.time q) at hq
      have := slot_mono sp (hac.localRun.time_nonneg i)
        (hac.localRun.time_mono (Nat.le_of_not_gt hn))
      omega
    exact hprior z q e' hqi hz ⟨ell', hcq⟩ (by omega)

end Consensus.Goldilocks.AC.Growing

end

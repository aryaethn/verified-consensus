module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views

public section

/-! # Goldilocks AC: the update after an optimistic confirmation (A1.4 (b))

If every honest slot-`(s+1)` vote extends `B`, an honest node `z` at its update of slot `s + 1`
that holds the votes of at least half the committee size in honest voters, all resolved before
`t_{s+1} + 2Δ`, counts each of them for every block of its tree at or above `B` (or at or above
`Φ.F`, when `B` is below it): their heads are in `z`'s tree and extend `B`. Every vote of its
slot-`(s+1)` pool is signed by a member of the committee `K (s + 1)`, so with
`2 |K (s+1) ∩ Hᶜ| < committeeSize` those blocks beat the participation bound
`voters < 2 · score` and pass the fast test, so the result, the deepest such block (the
candidates lie on one chain), extends `B`, and so does the fast test's block on its path. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams}

/-- A block of `S` compatible with the deepest block of `S` (in a well-formed frame) is at or
below it. -/
theorem anc_of_isDeepest {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {S : Set (Blk sp.n FGP)}
    {D X : Blk sp.n FGP} (hD : IsDeepest Φ S D) (hX : X ∈ S) (hXt : X ∈ Φ.tree)
    (h : Compatible Φ.tree X D) : Φ.Anc X D := by
  refine h.elim id fun hDX => ?_
  by_cases hne : D = X
  · exact hne ▸ Relation.ReflTransGen.refl
  · have := depth_lt_of_anc hΦ hDX hne hXt
    rcases hD.2 X hX (Ne.symm hne) with h | h <;> omega

/-- An actual update with an early-resolved honest majority extending a target
selects a result extending it. Source provenance and service only produce these inputs. -/
theorem update_extends_of_resolved_votes
    {H : Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
    {ini} (hrun : ACRun proposer tr H U ini) {s : Nat} {z : Fin sp.n} {k : Nat}
    {B : Blk sp.n FGP} {ℓ : ACLabel (goldilocksAC sp FGP)} (K : CommitteeDict sp.n)
    (hP : ∀ v ∈ (tr.state z k).pool (s + 1), v.val ∈ K.committee (s + 1))
    (hf : 2 * (K.committee (s + 1) ∩ Hᶜ).ncard < sp.committeeSize)
    (hext : ∀ x ∈ H, ∀ j e, VoteAt tr x j e → e.msg.slot = s + 1 → VoteExtends U e.msg B)
    (hz : z ∈ H) (hup : UpdateAt tr z k (s + 1) ℓ)
    (hh : sp.committeeSize ≤ 2 * {v | v ∈ H ∧ ∃ x ∈ (tr.state z k).pool (s + 1), x.val = v}.ncard)
    (hres : ∀ x ∈ (tr.state z k).pool (s + 1), x.val ∈ H →
      resolutionTime (tr.state z k) ℓ.frame x < ETime.of (sp.ts (s + 1 : Nat) + 2 * sp.Δ)) :
    ∃ C, getConfirmation sp (tr.state z k) ℓ.frame (s + 1) = some C ∧ Anc U B C ∧
      (B.root ≠ sp.genesisRoot →
        ∃ D, fastSelect sp (tr.state z k) ℓ.frame (s + 1) C = some D ∧ Anc U B D) := by
  have hr := hrun.localRun
  have hU := hr.coherent
  obtain ⟨hc, -, -, -⟩ := hup
  obtain ⟨hΦ, hΦU⟩ : FrameOK ℓ.frame ∧ ℓ.frame.tree ⊆ U := by
    rcases hr.frameLaw z hz k ℓ hc with ⟨-, Φ₀, -, -, h⟩ | ⟨j, ℓ', -, -, -, h⟩ <;> exact h.1
  set A := tr.state z k
  set Φ := ℓ.frame
  set Hv := {v | v ∈ H ∧ ∃ x' ∈ A.pool (s + 1), x'.val = v}
  have hps := state_pool_slotU sp hr.toU hrun.vstart hz k (s + 1)
  -- an honest vote of the pool: no second vote, resolved early, its head extends `B`
  have key : ∀ v ∈ A.pool (s + 1), v.val ∈ H →
      v.val ∉ equivocators {x | x ∈ A.pool (s + 1)} ∧
      resolutionTime A Φ v < ETime.of (sp.ts (s + 1 : Nat) + 2 * sp.Δ) ∧
      ∃ Hd ∈ Φ.tree, Hd.root = v.head ∧ Anc U B Hd := by
    intro v hv hvH
    refine ⟨?_, hres v hv hvH, ?_⟩
    · rintro ⟨x₁, hx₁, x₂, hx₂, hne, h₁, h₂⟩
      obtain ⟨j₁, -, e₁, hv₁, rfl⟩ := hrun.honest.pool_vote z hz k _ x₁ hx₁ (h₁ ▸ hvH)
      obtain ⟨j₂, -, e₂, hv₂, rfl⟩ := hrun.honest.pool_vote z hz k _ x₂ hx₂ (h₂ ▸ hvH)
      rw [h₁] at hv₁
      rw [h₂] at hv₂
      exact hne (congrArg Emission.msg (one_vote_per_slotU sp _ _ _ _ hr.toU _ hvH _ _ _ _ hv₁
        hv₂ ((hps _ hx₁).trans (hps _ hx₂).symm)).2)
    · obtain ⟨j, -, e, hve, rfl⟩ := hrun.honest.pool_vote z hz k _ v hv hvH
      obtain ⟨Hd, hHdU, hHdr, hBHd⟩ := hext _ hvH j e hve (hps _ hv)
      obtain ⟨Hd', hHd', hr'⟩ := inTree_of_resolutionTime_ne_top (ne_top_of_lt (hres _ hv hvH))
      exact ⟨Hd', hHd', hr', hU.1 (hΦU hHd') hHdU (hr'.trans hHdr.symm) ▸ hBHd⟩
  -- an honest vote of the pool exists
  obtain ⟨_, hvH, v₀, hv₀, rfl⟩ : Hv.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨-, -, Hd₀, hHd₀, -, hBHd₀⟩ := key v₀ hv₀ hvH
  -- `B*`: `B` if it is in the tree, else `Φ.F`
  obtain ⟨Bs, hBsΦ, hFBs, hBBs, hBsv, hgen⟩ : ∃ Bs ∈ Φ.tree, Φ.Anc Φ.F Bs ∧ Anc U B Bs ∧
      (∀ Hd ∈ Φ.tree, Anc U B Hd → Φ.Anc Bs Hd) ∧
      (B.root ≠ sp.genesisRoot → Bs.root ≠ sp.genesisRoot) := by
    by_cases hB : B ∈ Φ.tree
    · exact ⟨B, hB, hΦ.rooted.2 B hB, Relation.ReflTransGen.refl,
        fun Hd hHd h => anc_tree_of_anc_U hU hΦ hΦU hB h hHd, id⟩
    have hBF : Anc U B Φ.F := (anc_total hU hBHd₀ ((hΦ.rooted.2 Hd₀ hHd₀).mono hΦU)).resolve_right
      fun h => hB (frame_mem_of_between sp hU hΦ hΦU hHd₀ hBHd₀ h)
    refine ⟨Φ.F, hΦ.rooted.1, Relation.ReflTransGen.refl, hBF,
      fun Hd hHd _ => hΦ.rooted.2 Hd hHd, fun _ hg => ?_⟩
    obtain ⟨G, hGU, hGr, hGp⟩ := genesis_mem_of_callU sp hr.toU hz _ _ hc
    have hFG := hU.1 (hΦU hΦ.rooted.1) hGU (hg.trans hGr.symm)
    obtain h | ⟨c, -, hcF⟩ := (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hBF
    · exact hB (h ▸ hΦ.rooted.1)
    · rw [hFG] at hcF
      simp [hcF.2.2] at hGp
  -- every honest voter of the pool supports `B*`
  have hscore : Hv.ncard ≤ confirmationScore sp A Φ (s + 1) Bs := by
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨hwH, v, hv, rfl⟩
    obtain ⟨hne, hres', Hd, hHd, hHdr, hBHd⟩ := key v hv hwH
    exact ⟨hne, v, ⟨hv, hres'⟩, rfl, by rw [hps v hv], Hd, hHd, hHdr, hBsv Hd hHd hBHd⟩
  have hvot : (voters {v | v ∈ A.pool (s + 1)}).ncard ≤
      Hv.ncard + (K.committee (s + 1) ∩ Hᶜ).ncard := by
    refine (Set.ncard_le_ncard (t := Hv ∪ (K.committee (s + 1) ∩ Hᶜ)) ?_ (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)
    rintro i ⟨v, hv, rfl⟩
    by_cases hi : v.val ∈ H
    · exact Or.inl ⟨hi, v, hv, rfl⟩
    · exact Or.inr ⟨hP v hv, hi⟩
  have hBsS : Bs ∈ {C | C ∈ Φ.tree ∧ Φ.Anc Φ.F C ∧
      (voters {v | v ∈ A.pool (s + 1)}).ncard < 2 * confirmationScore sp A Φ (s + 1) C} :=
    ⟨hBsΦ, hFBs, by omega⟩
  obtain ⟨C, hC⟩ := exists_deepest hΦ (fun _ h => h.1) ⟨Bs, hBsS⟩
  have hCd := deepest_mem hC
  have hBsC : Φ.Anc Bs C := anc_of_isDeepest hΦ hCd hBsS hBsΦ
    (majority_chain sp _ Φ ⟨{v | v ∈ A.pool (s + 1)}, {v | v ∈ A.pool (s + 1) ∧
      resolutionTime A Φ v < ETime.of (sp.ts (s + 1 : Nat) + 2 * sp.Δ)}⟩ _ Bs C hΦ
      (fun _ h => h.1) hBsΦ hCd.1.1 hBsS.2.2 hCd.1.2.2)
  refine ⟨C, hC, hBBs.trans (hBsC.mono hΦU), fun hg => ?_⟩
  have hBsP : Bs ∈ {X | X ∈ confirmationPath sp Φ C ∧ FastTest sp A Φ (s + 1) X} :=
    ⟨⟨hBsΦ, hgen hg, hBsC⟩, by unfold FastTest; omega⟩
  obtain ⟨D, hD⟩ := exists_deepest hΦ (fun _ h => h.1.1) ⟨Bs, hBsP⟩
  have hDd := deepest_mem hD
  exact ⟨D, hD, hBBs.trans ((anc_of_isDeepest hΦ hDd hBsP hBsΦ
    (anc_total hΦ.coherent hBsC hDd.1.1.2.2)).mono hΦU)⟩

end Consensus.Goldilocks.AC

end

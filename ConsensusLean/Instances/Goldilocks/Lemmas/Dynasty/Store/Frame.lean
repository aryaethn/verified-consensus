module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Caches

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

private theorem frameStep_of {n : Nat} {FGP ACP : Type} {T T' : Set (Block n FGP ACP)}
    {B F F' : Block n FGP ACP} {v v' : Set (Block n FGP ACP)} (hT' : T' = insert B T)
    (hB : B ∉ T) (hX : ∀ V ∈ T, V.parent ≠ some B.root) (hBB : B.parent ≠ some B.root)
    (hF : F ∈ T) (hFB : Goldilocks.Anc T' F B) (hFF' : Goldilocks.Anc T' F F')
    (hF'B : Goldilocks.Anc T' F' B) :
    FrameStep ⟨{X | X ∈ T ∧ Goldilocks.Anc T F X}, F, v⟩ B
      ⟨{X | X ∈ T' ∧ Goldilocks.Anc T' F' X}, F', v'⟩ := by
  subst hT'
  have hR : insert B {X | X ∈ T ∧ Goldilocks.Anc T F X} =
      {Y | Y ∈ insert B T ∧ Goldilocks.Anc (insert B T) F Y} := by
    ext Y
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hY, hFY⟩)
      · exact ⟨Or.inl rfl, hFB⟩
      · exact ⟨Or.inr hY, hFY.mono (Set.subset_insert _ _)⟩
    · rintro ⟨rfl | hY, hFY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hY, hFY.of_insert hY hX⟩
  obtain ⟨Y, hFY, e⟩ := ((Relation.ReflTransGen.cases_tail_iff _ _ _).1 hFB).resolve_left
    fun h => hB (h ▸ hF)
  have hYT : Y ∈ T := e.1.resolve_left fun h => by subst h; exact hBB e.2.2
  refine ⟨fun h => hB h.1, ⟨Y, ⟨hYT, Anc.of_insert hFY hYT hX⟩, e.2.2⟩, ?_, ?_, ?_⟩ <;>
    dsimp only <;> rw [hR]
  · exact Anc.restrict .refl hFF'
  · exact Anc.restrict hFF' hF'B
  · ext X
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hXT, hF'X⟩
      exact ⟨⟨hXT, hFF'.trans hF'X⟩, Anc.restrict hFF' hF'X⟩
    · rintro ⟨hXT, hF'X⟩
      exact ⟨hXT.1, hF'X.mono fun _ h => h.1⟩

private theorem onBlock_F {encode : ACP → Nat} {st st' : Store P ACP R}
    {B : NodeBlock P ACP} (h : onBlock encode st B = some st') :
    st'.F = st.F ∨ (st'.blocks (st'.σ B.root).F = some st'.F ∧
      st'.toStore.Anc st.F st'.F) := by
  obtain ⟨pr, next, _, _, _, _, _, rfl⟩ := onBlock_eq_some h
  let stock : Goldilocks.Store P ACP :=
    { st.toStore with
      blocks := Function.update st.blocks B.root (some B)
      σ := Function.update st.σ B.root next.toChainState }
  obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
    (stock.updateFinality next.toChainState) B.fgPayload
  obtain ⟨hk, hσ, _, _, _, hF⟩ := Goldilocks.Store.updateFinality_spec stock next.toChainState
  rw [he]
  simp only [Goldilocks.Store.Anc, Goldilocks.Store.tree, hk, hσ,
    show stock.σ B.root = next.toChainState from Function.update_self ..]
  exact hF.imp id (fun h => ⟨h.1, h.2.1⟩)

/-- Accepting a dynasty block obeys the same AC frame step as stock FG. -/
theorem accept_frame_step {encode : ACP → Nat} {acp₀ : ACP} {st st' : Store P ACP R}
    (hs : Reachable encode acp₀ st) {B : NodeBlock P ACP}
    (h : onBlock encode st B = some st') :
    FrameStep st.toStore.toFrame B st'.toStore.toFrame := by
  have hs' := hs.tail (Or.inl ⟨B, h⟩)
  have htree := onBlock_tree h
  obtain ⟨pr, next, hp, hn, hpr, hab, _, _⟩ := onBlock_eq_some h
  have hF : st'.toStore.Anc st.F st'.F := by
    rcases onBlock_F h with he | ⟨_, ha⟩
    · rw [he]; exact .refl
    · exact ha
  have hF'B : st'.toStore.Anc st'.F B := by
    rcases onBlock_F h with he | ⟨hb, _⟩
    · rw [he, Goldilocks.Store.Anc, htree]
      exact hab
    · obtain ⟨X, hx, hr, ha⟩ := (checkpoint_anc hs' (htree ▸ Set.mem_insert _ _)).2.2
      have he : X = st'.F := Option.some.inj
        ((hx : st'.blocks X.root = some X).symm.trans (hr ▸ hb))
      exact he ▸ ha
  apply frameStep_of htree (fun hb => by cases hn.symm.trans hb) ?_ ?_
    (cache_invariants hs).1 (htree ▸ hab) hF hF'B
  · intro V hv hpar
    rcases block_origin hs hv with ⟨he, _⟩ | ⟨r, hr, held, _⟩
    · rw [he] at hpar
      cases hpar
    · have he := Option.some.inj (hr.symm.trans hpar)
      rw [he, hn] at held
      cases held
  · intro he
    rw [hp, Option.some.injEq] at he
    rw [he, hn] at hpr
    cases hpr

end Consensus.Goldilocks.Dynasty.Store
end

module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StoreExecution

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

namespace StrictReplay

variable {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
  (E : FGExecution gp K)

private theorem step_fields {s t : E.State} {B : E.Block} (ht : E.step s B = some t) :
    (E.view t).s = (E.block B).slot ∧
    ((E.view t).F = (E.view s).F ∨ ∃ p ∈ (E.view s).pending, (E.view t).F = p.2) ∧
    ∀ A : Nat → Prop, A (E.view s).Th → A (E.view s).F →
      A (E.block B).root → (∀ p ∈ (E.view s).pending, A p.2) →
      A (E.view t).Th ∧ A (E.view t).F ∧ ∀ p ∈ (E.view t).pending, A p.2 := by
  classical
  rw [(E.step_sound _ _ _ ht).2.2]
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [he]
  obtain ⟨F, hF, mid, rfl, hc, cases⟩ := FG.QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { { { E.view s with s := (E.block B).slot } with fin := f, prog := p, target := q }
      with L := (E.block B).root }
  have fin : F = (E.view s).F ∨ ∃ p ∈ (E.view s).pending, F = p.2 := by
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨(hF, F), h, rfl⟩
  have finA : ∀ A : Nat → Prop, A (E.view s).F →
      (∀ p ∈ (E.view s).pending, A p.2) → A F := by
    intro A hf hp
    rcases fin with h | ⟨p, h, he⟩
    · exact h ▸ hf
    · exact he ▸ hp p h
  rcases cases with ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ <;>
    rw [hh] <;> dsimp only [FG.ChainState.advance]
  · refine ⟨rfl, fin, fun A hT hF hL hp => ⟨hL, finA A hF hp, ?_⟩⟩
    intro p h
    rcases List.mem_append.mp (List.mem_of_mem_drop h) with h | h
    · exact hp p (List.mem_of_mem_filter h)
    · exact List.mem_singleton.mp h ▸ hT
  · exact ⟨rfl, fin, fun A _ hF hL hp =>
      ⟨hL, finA A hF hp, fun p h => hp p (List.mem_of_mem_filter h)⟩⟩
  · exact ⟨rfl, fin, fun A hT hF _ hp =>
      ⟨hT, finA A hF hp, fun p h => hp p (List.mem_of_mem_filter h)⟩⟩

private theorem replay_fields {c : List E.Block} {s : E.State} (hc : E.replay c = some s) :
    (∀ B ∈ c, (E.block B).slot ≤ (E.view s).s) ∧
    (E.view s).Th ∈ gp.genesis :: c.map (fun B => (E.block B).root) ∧
    (E.view s).F ∈ gp.genesis :: c.map (fun B => (E.block B).root) ∧
    ∀ p ∈ (E.view s).pending, p.2 ∈ gp.genesis :: c.map (fun B => (E.block B).root) := by
  apply E.replay_induction (P := fun c s =>
    (∀ B ∈ c, (E.block B).slot ≤ (E.view s).s) ∧
    (E.view s).Th ∈ gp.genesis :: c.map (fun B => (E.block B).root) ∧
    (E.view s).F ∈ gp.genesis :: c.map (fun B => (E.block B).root) ∧
    ∀ p ∈ (E.view s).pending, p.2 ∈ gp.genesis :: c.map (fun B => (E.block B).root)) ?_ ?_ hc
  · rw [E.initial_view]
    simp [FG.ChainState.init]
  · intro c s B t _ ih ht
    obtain ⟨hs, _, fields⟩ := step_fields E ht
    have lift : ∀ r ∈ gp.genesis :: c.map (fun B => (E.block B).root),
        r ∈ gp.genesis :: (c ++ [B]).map (fun B => (E.block B).root) := by
      intro r hr
      simp only [List.mem_cons, List.map_append, List.map_singleton, List.mem_append] at hr ⊢
      tauto
    refine ⟨?_, fields _ (lift _ ih.2.1) (lift _ ih.2.2.1) (by simp)
      (fun p hp => lift _ (ih.2.2.2 p hp))⟩
    intro X hx
    rw [hs]
    rcases List.mem_append.mp hx with hx | hx
    · exact (ih.1 X hx).trans (E.step_sound _ _ _ ht).1.le
    · exact List.mem_singleton.mp hx ▸ le_rfl

/-- Finalization of an admitted block names a root strictly before that block. -/
theorem final_root_before {c : List E.Block} {s t : E.State} {B : E.Block}
    (hc : E.replay c = some s) (ht : E.step s B = some t) :
    (E.view t).F = gp.genesis ∨
      ∃ X ∈ c, (E.block X).root = (E.view t).F ∧ (E.block X).slot < (E.block B).slot := by
  have fields := replay_fields E hc
  have hf : (E.view t).F ∈ gp.genesis :: c.map (fun B => (E.block B).root) := by
    rcases (step_fields E ht).2.1 with h | ⟨p, hp, h⟩
    · exact h ▸ fields.2.2.1
    · exact h ▸ fields.2.2.2 p hp
  rcases List.mem_cons.mp hf with h | h
  · exact Or.inl h
  · obtain ⟨X, hx, hr⟩ := List.mem_map.mp h
    exact Or.inr ⟨X, hx, hr, (fields.1 X hx).trans_lt (E.step_sound _ _ _ ht).1⟩

end StrictReplay

namespace FGStoreExecution

variable {P : Goldilocks.Params} {ACP : Type} {ι : Type}
  {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {acp₀ : ACP}
  {st : Store P ACP} (C : FGStoreExecution E acp₀ st)

include C

/-- A non-genesis held block cannot be its own replay finalization. -/
theorem final_ne_self (hinj : Set.InjOn Block.root st.tree)
    (hg : P.genesisBlock acp₀ ∈ st.tree) {B : NodeBlock P ACP}
    (hb : B ∈ st.tree) (hne : B ≠ P.genesisBlock acp₀) :
    (st.σ B.root).F ≠ B.root := by
  intro he
  have hr := C.replay B hb
  rcases C.terminal B hb with ⟨_, h⟩ | hl
  · exact hne h
  obtain ⟨c, hc⟩ : ∃ c, C.chains B.root = c ++ [B] :=
    ⟨_, (List.dropLast_append_getLast? _ hl).symm⟩
  rw [hc, List.map_append, List.map_singleton, E.replay_append] at hr
  obtain ⟨s, hs, ht⟩ := Option.bind_eq_some_iff.mp hr
  rcases StrictReplay.final_root_before E hs ht with hf | ⟨X, hx, hxr, hxs⟩
  · rw [C.view_stateAt, he] at hf
    exact hne (hinj hb hg hf)
  · obtain ⟨Y, hy, rfl⟩ := List.mem_map.mp hx
    simp only [C.block_view, C.view_stateAt, he] at hxr hxs
    have hYB := hinj (C.held B hb Y (hc ▸ List.mem_append_left _ hy)) hb hxr
    subst Y
    exact hxs.false

/-- Cached finalization has a strict finalizer for any concrete replay law. -/
theorem F_lt_finalizer (hinj : Set.InjOn Block.root st.tree)
    (hg : P.genesisBlock acp₀ ∈ st.tree) (hF : st.F ∈ st.tree)
    (hcarrier : ∃ W ∈ st.tree, (st.σ W.root).F = st.F.root)
    (hcheckpoint : ∀ W ∈ st.tree,
      ∃ X ∈ st.tree, X.root = (st.σ W.root).F ∧ st.Anc X W)
    (hne : st.F ≠ P.genesisBlock acp₀) :
    ∃ W ∈ st.tree, (st.σ W.root).F = st.F.root ∧ st.Anc st.F W ∧ st.F ≠ W := by
  obtain ⟨W, hw, hr⟩ := hcarrier
  obtain ⟨X, hx, hxr, ha⟩ := hcheckpoint W hw
  have heX := hinj hx hF (hxr.trans hr)
  refine ⟨W, hw, hr, heX ▸ ha, ?_⟩
  rintro rfl
  exact C.final_ne_self hinj hg hF hne hr

end FGStoreExecution

end Consensus.ProtocolBlocks

end

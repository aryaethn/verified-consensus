module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Keys
public import ConsensusLean.ProtocolBlocks.Milestones.Statements.FGStore.Local

public section
namespace Consensus.Goldilocks.Dynasty.Store
variable {P : Params} {ACP : Type} {R : Registry P.n}

private theorem linked_append {c : List (NodeBlock P ACP)} {B : NodeBlock P ACP} :
    Goldilocks.Store.LinkedFromGenesis P ACP (c ++ [B]) ↔
      Goldilocks.Store.LinkedFromGenesis P ACP c ∧
        B.parent = (P.genesisRoot :: c.map Block.root).getLast? := by
  have key : ∀ l : List (NodeBlock P ACP), Goldilocks.Store.LinkedFromGenesis P ACP l ↔
      l.map Block.parent = ((P.genesisRoot :: l.map Block.root).dropLast).map some := by
    intro l
    simp [Goldilocks.Store.LinkedFromGenesis, List.dropLast_eq_take]
  have hne : P.genesisRoot :: c.map Block.root ≠ [] := List.cons_ne_nil _ _
  have hd : (P.genesisRoot :: (c ++ [B]).map Block.root).dropLast =
      P.genesisRoot :: c.map Block.root := by
    rw [List.map_append, ← List.cons_append, List.map_singleton, List.dropLast_concat]
  rw [key, key, hd, List.getLast?_eq_some_getLast hne]
  conv_lhs => rw [← List.dropLast_concat_getLast hne]
  simp only [List.map_append, List.map_cons, List.map_nil]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

private theorem lastRoot_eq (acp₀ : ACP) (c : List (NodeBlock P ACP)) :
    (P.genesisRoot :: c.map Block.root).getLast? =
      some ((c.getLast?).getD (P.genesisBlock acp₀)).root := by
  induction c using List.reverseRecOn with
  | nil => rfl
  | append_singleton c X _ =>
      simp only [List.map_append, List.map_cons, List.map_nil, ← List.cons_append,
        List.getLast?_append]
      simp

private theorem chains_good {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) :
    (∀ r, Goldilocks.Store.LinkedFromGenesis P ACP (st.chains r)) ∧
    (∀ r X, st.blocks r = some X →
      ((st.chains r).getLast?).getD (P.genesisBlock acp₀) = X) := by
  classical
  induction hs with
  | refl =>
      refine ⟨fun _ => rfl, ?_⟩
      intro r X hx
      change (if r = P.genesisRoot then some (P.genesisBlock acp₀) else none) = some X at hx
      split_ifs at hx
      · cases hx
        rfl
  | @tail pre post hr step ih =>
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · obtain ⟨pr, next, hp, hn, hpr, _, ht, rfl⟩ := onBlock_eq_some hb
        obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hpr
        have hroot := root_eq_key hr hx
        have hlast := ih.2 pr X hx
        have hlinked : Goldilocks.Store.LinkedFromGenesis P ACP (pre.chains pr ++ [B]) := by
          apply linked_append.mpr
          refine ⟨ih.1 pr, ?_⟩
          rw [lastRoot_eq acp₀, hlast, hroot]
          exact hp
        obtain ⟨atts, he⟩ := Goldilocks.Store.addAtts_eq
          (Goldilocks.Store.updateFinality
            { pre.toStore with
              blocks := Function.update pre.blocks B.root (some B)
              σ := Function.update pre.σ B.root next.toChainState } next.toChainState) B.fgPayload
        have hk := (Goldilocks.Store.updateFinality_spec
          { pre.toStore with
            blocks := Function.update pre.blocks B.root (some B)
            σ := Function.update pre.σ B.root next.toChainState } next.toChainState).1
        refine ⟨?_, ?_⟩
        · intro r
          change Goldilocks.Store.LinkedFromGenesis P ACP
            (Function.update pre.chains B.root (pre.chains pr ++ [B]) r)
          rw [Function.update_apply]
          split_ifs
          · exact hlinked
          · exact ih.1 r
        · intro r Y hy
          change ((Goldilocks.Store.updateFinality _ next.toChainState).addAtts
            B.fgPayload).blocks r = some Y at hy
          rw [he] at hy
          change (Goldilocks.Store.updateFinality _ next.toChainState).blocks r = some Y at hy
          rw [hk] at hy
          change Function.update pre.blocks B.root (some B) r = some Y at hy
          change ((Function.update pre.chains B.root (pre.chains pr ++ [B]) r).getLast?).getD _ = Y
          rw [Function.update_apply] at hy ⊢
          split_ifs at hy ⊢ with h
          · cases hy
            simp
          · exact ih.2 r Y hy
      · obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he]
        exact ih

/-- Stored ancestry retains outer optional parents, not merely their defaulted FG view. -/
theorem chains_linked {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) (r : Nat) :
    Goldilocks.Store.LinkedFromGenesis P ACP (st.chains r) :=
  (chains_good hs).1 r

/-- Optional outer linkage entails the replay interface's explicit parent roots. -/
theorem parentLinked_of_linked (encode : ACP → Nat) {c : List (NodeBlock P ACP)}
    (hc : Goldilocks.Store.LinkedFromGenesis P ACP c) :
    ParentLinked P.genesisRoot (c.map (blockView encode)) := by
  have convert : ∀ (root : Nat) (c : List (NodeBlock P ACP)),
      c.map Block.parent = ((root :: c.map Block.root).take c.length).map some →
      ParentLinked root (c.map (blockView encode)) := by
    intro root c
    induction c generalizing root with
    | nil => intro _; trivial
    | cons B c ih =>
        intro h
        simp only [List.map_cons, List.length_cons, List.take_succ_cons,
          List.cons.injEq] at h
        change (B.parent.getD P.genesisRoot = root) ∧ _
        exact ⟨by rw [h.1]; rfl, ih B.root h.2⟩
  exact convert P.genesisRoot c hc

/-- The stored ancestry ends at its lookup block, with genesis implicit for an empty list. -/
theorem chains_last {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) {r : Nat} {B : NodeBlock P ACP}
    (hb : st.blocks r = some B) :
    ((st.chains r).getLast?).getD (P.genesisBlock acp₀) = B :=
  (chains_good hs).2 r B hb

/-- Every block recorded in any stored ancestry is still held by the store. -/
theorem chains_mem {encode : ACP → Nat} {acp₀ : ACP} {st : Store P ACP R}
    (hs : Reachable encode acp₀ st) (r : Nat) :
    ∀ X ∈ st.chains r, X ∈ st.toStore.tree := by
  classical
  induction hs generalizing r with
  | refl => simp [init]
  | @tail pre post hr step ih =>
      rcases step with ⟨B, hb⟩ | ⟨a, rfl⟩
      · have htree := onBlock_tree hb
        obtain ⟨pr, next, _, _, _, _, _, hout⟩ := onBlock_eq_some hb
        intro X hx
        rw [htree]
        rw [hout] at hx
        change X ∈ Function.update pre.chains B.root (pre.chains pr ++ [B]) r at hx
        rw [Function.update_apply] at hx
        split_ifs at hx with h
        · rcases List.mem_append.mp hx with hx | hx
          · exact Or.inr (ih pr X hx)
          · exact Or.inl (List.mem_singleton.mp hx)
        · exact Or.inr (ih r X hx)
      · intro X hx
        obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq pre.toStore a
        rw [he]
        exact ih r X hx

/-- Outer linkage gives an ancestry path from genesis (or any chain member) to the tip. -/
theorem linked_anc {acp₀ : ACP} {st : Store P ACP R}
    (hg : P.genesisBlock acp₀ ∈ st.toStore.tree) {c : List (NodeBlock P ACP)}
    (hc : ∀ X ∈ c, X ∈ st.toStore.tree)
    (hl : Goldilocks.Store.LinkedFromGenesis P ACP c)
    {X : NodeBlock P ACP} (hX : X = P.genesisBlock acp₀ ∨ X ∈ c) :
    st.toStore.Anc X ((c.getLast?).getD (P.genesisBlock acp₀)) := by
  induction c using List.reverseRecOn with
  | nil =>
      rcases hX with rfl | hX
      · exact Relation.ReflTransGen.refl
      · cases hX
  | append_singleton c B ih =>
      obtain ⟨hl', hp⟩ := linked_append.mp hl
      rw [lastRoot_eq acp₀] at hp
      have hc' : ∀ Y ∈ c, Y ∈ st.toStore.tree :=
        fun Y hY => hc Y (List.mem_append_left _ hY)
      have hlast : (c.getLast?).getD (P.genesisBlock acp₀) ∈ st.toStore.tree := by
        cases he : c.getLast? with
        | none => exact hg
        | some Y => exact hc' Y (List.mem_of_getLast? he)
      simp only [List.getLast?_concat, Option.getD_some]
      rcases hX with rfl | hX
      · exact (ih hc' hl' (Or.inl rfl)).tail ⟨hlast, hc B (by simp), hp⟩
      · rcases List.mem_append.mp hX with hX | hX
        · exact (ih hc' hl' (Or.inr hX)).tail ⟨hlast, hc B (by simp), hp⟩
        · simp only [List.mem_singleton] at hX
          subst X
          exact Relation.ReflTransGen.refl

end Consensus.Goldilocks.Dynasty.Store
end

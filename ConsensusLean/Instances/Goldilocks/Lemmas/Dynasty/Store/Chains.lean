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

end Consensus.Goldilocks.Dynasty.Store
end

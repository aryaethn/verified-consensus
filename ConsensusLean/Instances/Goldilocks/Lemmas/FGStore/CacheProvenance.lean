module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants

public section

/-! # Attestation provenance of reachable finality caches -/

namespace Consensus.Goldilocks.Store.CacheProvenance

/-- Some `q` validators each have an attestation on the chain naming `T`. -/
def Quorum (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) (T : Nat) : Prop :=
  ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.T = T

/-- A chain quorum is witnessed by its validators and their carried attestations. -/
theorem quorum_iff (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) (T : Nat) :
    Quorum gp c T ↔ ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧
      ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.T = T := by rfl

/-- The justified and finalized roots of a chain state and its pending pairs are genesis or named
by a quorum of attestations on the chain; its progress bits by attestations on its entry. -/
structure Named (gp : FG.FGParams) (c : List (FG.FGBlock gp.n))
    (σ : FG.ChainState gp.n) : Prop where
  prog : ∀ v ∈ σ.prog, ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.T = σ.Th
  pending : ∀ p ∈ σ.pending, Quorum gp c p.2
  J : σ.J = gp.genesis ∨ Quorum gp c σ.J
  F : σ.F = gp.genesis ∨ Quorum gp c σ.F

/-- Appending an accepted block preserves quorum provenance. -/
theorem named_step (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)}
    {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n} (hc : gp.chainState c = some σ)
    (hN : Named gp c σ) (h : gp.stateTransition σ B = some σ') : Named gp (c ++ [B]) σ' := by
  have hatts : gp.chainAtts (c ++ [B]) = gp.chainAtts c ++ B.atts := by
    simp [FG.FGParams.chainAtts]
  have liftA : ∀ {a}, a ∈ gp.chainAtts c → a ∈ gp.chainAtts (c ++ [B]) := fun h => by
    rw [hatts]; exact List.mem_append_left _ h
  have liftQ : ∀ {T}, Quorum gp c T → Quorum gp (c ++ [B]) T := by
    intro T hQ
    obtain ⟨Q, hQ, hv⟩ := (quorum_iff gp c T).1 hQ
    exact (quorum_iff gp (c ++ [B]) T).2
      ⟨Q, hQ, fun v hv' => let ⟨a, ha, h1⟩ := hv v hv'; ⟨a, liftA ha, h1⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hts⟩ := FG.chain_invariants gp c σ hc
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  have hsub := FG.ChainState.foldl_processAtt_target_subset { σ with s := B.slot } B.atts hts
  have hP := fun v => @Store.mem_foldl_prog _ { σ with s := B.slot } B.atts v
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hsub hP ⊢
  dsimp only at hsub hP ⊢
  have hprog : ∀ v ∈ p, ∃ a ∈ gp.chainAtts (c ++ [B]), a.val = v ∧ a.T = σ.Th := by
    intro v hv
    rcases hP v hv with hv | ⟨a, ha, h1, h2⟩
    · obtain ⟨a, ha, h'⟩ := hN.prog v hv
      exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, by rw [hatts]; exact List.mem_append_right _ ha, h1, h2⟩
  obtain ⟨F, hF, σ₁, rfl, hFc, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hpend : ∀ r ∈ σ.pending.filter (fun p => hF < p.1), Quorum gp (c ++ [B]) r.2 :=
    fun r hr => liftQ (hN.pending r (List.mem_of_mem_filter hr))
  have hF₁ : F = gp.genesis ∨ Quorum gp (c ++ [B]) F := by
    rcases hFc with ⟨rfl, -⟩ | ⟨hm, -⟩
    · exact hN.F.imp_right liftQ
    · exact Or.inr (liftQ (hN.pending _ hm))
  rcases hcase with ⟨hj, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · have hQ : Quorum gp (c ++ [B]) σ.Th :=
      (quorum_iff gp (c ++ [B]) σ.Th).2 ⟨t, hj.1, fun v hv => hprog v (hsub hv)⟩
    refine ⟨by simp [FG.ChainState.advance], fun r hr => ?_, Or.inr hQ, hF₁⟩
    simp only [FG.ChainState.advance] at hr
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · exact hpend r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hQ
  · exact ⟨by simp [FG.ChainState.advance], hpend, hN.J.imp_right liftQ, hF₁⟩
  · exact ⟨hprog, hpend, hN.J.imp_right liftQ, hF₁⟩

/-- Every accepted chain has quorum provenance. -/
theorem named (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)} {σ : FG.ChainState gp.n}
    (h : gp.chainState c = some σ) : Named gp c σ :=
  gp.chainState_induction (P := fun c σ => Named gp c σ)
    ⟨by simp [FG.ChainState.init], by simp [FG.ChainState.init], Or.inl rfl, Or.inl rfl⟩
    (fun _ _ _ _ hc hN hB => named_step gp hc hN hB) h

/-- In a reachable store, `Σ.J` and `Σ.F` are genesis or named by a quorum of attestations that
blocks of the tree carry. -/
theorem cache_quorum {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    ∀ X ∈ ({st.J, st.F} : Set (NodeBlock P ACP)), X.root = P.genesisRoot ∨
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root := by
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hr
  have key : ∀ B ∈ st.tree, ∀ T, ((st.σ B.root).J = T ∨ (st.σ B.root).F = T) →
      T = P.genesisRoot ∨ ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
    intro B hB T hT
    obtain ⟨c, hc, -, -, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr B hB
    have hN := named P.fg hcs
    have lift : Quorum P.fg (c.map Block.fgView) T → ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧
        ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T := by
      intro hQ
      obtain ⟨Q, hQ, hv⟩ := (quorum_iff P.fg (c.map Block.fgView) T).1 hQ
      refine ⟨Q, hQ, fun v hv' => ?_⟩
      obtain ⟨a, ha, h1, h2⟩ := hv v hv'
      simp only [FG.FGParams.chainAtts, List.mem_flatMap] at ha
      obtain ⟨Z', hZ', ha⟩ := ha
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hZ'
      exact ⟨Z, hc Z hZ, a, ha, h1, h2⟩
    rcases hT with rfl | rfl
    · exact hN.J.imp_right lift
    · exact hN.F.imp_right lift
  rintro X (rfl | rfl)
  · exact key BJ hBJ _ (Or.inl hJ)
  · exact key BF hBF _ (Or.inr hF)

end Consensus.Goldilocks.Store.CacheProvenance
end

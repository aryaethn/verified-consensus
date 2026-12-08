module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.HeldChains
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants

public section

/-! # Target-vote provenance of the finality caches

Every pending pair, the justification and the finalization of a chain state are genesis or named
by a quorum of *target votes* on the chain: attestations that are not timeouts, at the pair's
height, naming its root (`targetNamed`). The quorum comes from the target bits of the block that
justified the pair (`mem_foldl_target`), never from the progress bits, so it does not use that
every progress voter names the entry (`CacheProvenance.Named.prog`), which fails once a timeout at
the chain's height counts whatever block it names. A finality pair `(h, F)` in an attestation is
not a vote naming `F`; the quorum here is of attestations with `a.T = F`.

`cache_target_quorum`: in a reachable store, `Σ.J` and `Σ.F` are genesis or named by a quorum of
target votes that blocks of the tree carry. -/

namespace Consensus.Goldilocks.Store.TargetProvenance

/-- Some `q` validators each have a target vote on the chain for the height pair `(h, T)`. -/
def TargetQuorum (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) (h T : Nat) : Prop :=
  ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ a ∈ gp.chainAtts c,
    a.val = v ∧ a.h = h ∧ a.T = T ∧ a.timeout = false

theorem targetQuorum_iff (gp : FG.FGParams) (c : List (FG.FGBlock gp.n)) (h T : Nat) :
    TargetQuorum gp c h T ↔ ∃ Q : Finset (Fin gp.n), gp.q ≤ Q.card ∧ ∀ v ∈ Q,
      ∃ a ∈ gp.chainAtts c, a.val = v ∧ a.h = h ∧ a.T = T ∧ a.timeout = false := Iff.rfl

/-- The target bits, pending pairs, justification and finalization of a chain state are named by
target votes on the chain. -/
structure TargetNamed (gp : FG.FGParams) (c : List (FG.FGBlock gp.n))
    (σ : FG.ChainState gp.n) : Prop where
  target : ∀ v ∈ σ.target, ∃ a ∈ gp.chainAtts c,
    a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false
  pending : ∀ p ∈ σ.pending, TargetQuorum gp c p.1 p.2
  J : σ.J = gp.genesis ∨ TargetQuorum gp c σ.hj σ.J
  F : σ.F = gp.genesis ∨ TargetQuorum gp c σ.hF σ.F

/-- Appending an accepted block preserves target provenance. -/
theorem targetNamed_step (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)}
    {σ σ' : FG.ChainState gp.n} {B : FG.FGBlock gp.n}
    (hN : TargetNamed gp c σ) (h : gp.stateTransition σ B = some σ') :
    TargetNamed gp (c ++ [B]) σ' := by
  have hatts : gp.chainAtts (c ++ [B]) = gp.chainAtts c ++ B.atts := by
    simp [FG.FGParams.chainAtts]
  have liftA : ∀ {a}, a ∈ gp.chainAtts c → a ∈ gp.chainAtts (c ++ [B]) := fun h => by
    rw [hatts]; exact List.mem_append_left _ h
  have liftQ : ∀ {h T}, TargetQuorum gp c h T → TargetQuorum gp (c ++ [B]) h T := by
    intro h T hQ
    obtain ⟨Q, hQ, hv⟩ := (targetQuorum_iff gp c h T).1 hQ
    exact (targetQuorum_iff gp (c ++ [B]) h T).2
      ⟨Q, hQ, fun v hv' => let ⟨a, ha, h1⟩ := hv v hv'; ⟨a, liftA ha, h1⟩⟩
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  have hT := fun v => @mem_foldl_target _ { σ with s := B.slot } B.atts v
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hT ⊢
  dsimp only at hT
  have ht₀ : ∀ v ∈ t, ∃ a ∈ gp.chainAtts (c ++ [B]),
      a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th ∧ a.timeout = false := by
    intro v hv
    rcases hT v hv with hv | ⟨a, ha, h'⟩
    · obtain ⟨a, ha, h'⟩ := hN.target v hv
      exact ⟨a, liftA ha, h'⟩
    · exact ⟨a, by rw [hatts]; exact List.mem_append_right _ ha, h'⟩
  obtain ⟨F, hF, σ₁, rfl, hFc, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  have hpend : ∀ r ∈ σ.pending.filter (fun p => hF < p.1), TargetQuorum gp (c ++ [B]) r.1 r.2 :=
    fun r hr => liftQ (hN.pending r (List.mem_of_mem_filter hr))
  have hF₁ : F = gp.genesis ∨ TargetQuorum gp (c ++ [B]) hF F := by
    rcases hFc with ⟨rfl, rfl⟩ | ⟨hm, -⟩
    · exact hN.F.imp_right liftQ
    · exact Or.inr (liftQ (hN.pending _ hm))
  rcases hcase with ⟨hj, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · have hQ : TargetQuorum gp (c ++ [B]) σ.h σ.Th :=
      (targetQuorum_iff gp (c ++ [B]) σ.h σ.Th).2 ⟨t, hj.1, ht₀⟩
    refine ⟨by simp [FG.ChainState.advance], fun r hr => ?_, Or.inr hQ, hF₁⟩
    simp only [FG.ChainState.advance] at hr
    rcases List.mem_append.1 (List.mem_of_mem_drop hr) with hr | hr
    · exact hpend r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact hQ
  · exact ⟨by simp [FG.ChainState.advance], hpend, hN.J.imp_right liftQ, hF₁⟩
  · exact ⟨ht₀, hpend, hN.J.imp_right liftQ, hF₁⟩

/-- **Every accepted chain has target provenance.** -/
theorem targetNamed (gp : FG.FGParams) {c : List (FG.FGBlock gp.n)} {σ : FG.ChainState gp.n}
    (h : gp.chainState c = some σ) : TargetNamed gp c σ :=
  gp.chainState_induction (P := fun c σ => TargetNamed gp c σ)
    ⟨by simp [FG.ChainState.init], by simp [FG.ChainState.init], Or.inl rfl, Or.inl rfl⟩
    (fun _ _ _ _ _ hN hB => targetNamed_step gp hN hB) h

/-- **The caches are genesis or named by target votes.** In a reachable store, `Σ.J` and `Σ.F`
are genesis or named by a quorum of target votes (not timeouts) that blocks of the tree carry. -/
theorem cache_target_quorum {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) :
    ∀ X ∈ ({st.J, st.F} : Set (NodeBlock P ACP)), X.root = P.genesisRoot ∨
      ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = X.root ∧ a.timeout = false := by
  obtain ⟨-, -, -, ⟨BJ, hBJ, hJ, -⟩, -, -, BF, hBF, hF⟩ := Store.cache_invariants _ _ _ _ hr
  have key : ∀ B ∈ st.tree, ∀ T, ((st.σ B.root).J = T ∨ (st.σ B.root).F = T) →
      T = P.genesisRoot ∨ ∃ Q : Finset (Fin P.n), P.fg.q ≤ Q.card ∧ ∀ v ∈ Q,
        ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload, a.val = v ∧ a.T = T ∧ a.timeout = false := by
    intro B hB T hT
    obtain ⟨c, hc, -, -, hcs⟩ := Store.chain_state_of_chain _ _ _ _ hr B hB
    have hN := targetNamed P.fg hcs
    have lift : ∀ {h}, TargetQuorum P.fg (c.map Block.fgView) h T → ∃ Q : Finset (Fin P.n),
        P.fg.q ≤ Q.card ∧ ∀ v ∈ Q, ∃ Z ∈ st.tree, ∃ a ∈ Z.fgPayload,
          a.val = v ∧ a.T = T ∧ a.timeout = false := by
      intro h hQ
      obtain ⟨Q, hQ, hv⟩ := (targetQuorum_iff P.fg (c.map Block.fgView) h T).1 hQ
      refine ⟨Q, hQ, fun v hv' => ?_⟩
      obtain ⟨a, ha, h1, -, h2, h3⟩ := hv v hv'
      simp only [FG.FGParams.chainAtts, List.mem_flatMap] at ha
      obtain ⟨Z', hZ', ha⟩ := ha
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hZ'
      exact ⟨Z, hc Z hZ, a, ha, h1, h2, h3⟩
    rcases hT with rfl | rfl
    · exact hN.J.imp_right lift
    · exact hN.F.imp_right lift
  rintro X (rfl | rfl)
  · exact key BJ hBJ _ (Or.inl hJ)
  · exact key BF hBF _ (Or.inr hF)

end Consensus.Goldilocks.Store.TargetProvenance

end

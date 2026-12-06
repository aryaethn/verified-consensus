module
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
public import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/HeldSafety.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

/-- A set of at least `k` validators meets every set whose complement has fewer than `k`
members. -/
private theorem exists_mem_of_ncard_compl_lt {n k : Nat} {S : Finset (Fin n)} {V : Set (Fin n)}
    (hS : k ≤ S.card) (hV : Vᶜ.ncard < k) : ∃ v ∈ S, v ∈ V := by
  by_contra! h
  have := Set.ncard_le_ncard (s := (S : Set (Fin n))) (t := Vᶜ) h
  rw [Set.ncard_coe_finset] at this
  omega

section

open Consensus.Goldilocks.Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}

/-- Conflicting held justifications select actual certificates whose compatibility and
fault budgets cannot all hold. Consumers discharge only these selected tests. -/
theorem FGStoreExecution.J_eq_or_budget_failure {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    (F : Finset (Fin P.n))
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) → a.val ∉ F → ¬ FG.slashable a b)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) :
    (st₁.σ B.root).J = (st₂.σ B'.root).J ∨
      ∃ i j Q₁ Q₂,
        E.CountedQuorum ((C₁.chains B.root).map C₁.embed) i Q₁ ∧
        E.CountedQuorum ((C₂.chains B'.root).map C₂.embed) j Q₂ ∧
        ¬ (K.Compat i j ∧ (K.model i).Ok F ∧ (K.model j).Ok F) := by
  classical
  by_cases heJ : (st₁.σ B.root).J = (st₂.σ B'.root).J
  · exact Or.inl heJ
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hw⟩ :=
    C₁.justified_crossing C₂ hg₁ hg₂ hB hB' he heJ
  refine Or.inr ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, ?_⟩
  rintro ⟨hc, hf₁, hf₂⟩
  have hq₁ := ((E.countedQuorum_iff _ _ _).1 hQ₁)
  have hq₂ := ((E.countedQuorum_iff _ _ _).1 hQ₂)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ := hq₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ := hq₂
  obtain ⟨v, hv, hvF⟩ := K.shareAcross i j F Q₁ Q₂ hc hf₁ hf₂ hq₁ hq₂
  obtain ⟨a, ⟨Y, hY, _, ha⟩, b, ⟨Y', hY', _, hb⟩, hav, hab⟩ := hw v hv
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ (hav ▸ hvF) hab

/-- A finalized block off a higher held chain selects actual incompatible or over-budget
certificates, rather than imposing a budget on every prefix of either chain. -/
theorem FGStoreExecution.finalized_anc_or_budget_failure {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} {st₁ st₂ : Store P ACP}
    (C₁ : FGStoreExecution E acp₀ st₁) (C₂ : FGStoreExecution E acp₀ st₂)
    (hg₁ : P.genesisBlock acp₀ ∈ st₁.tree) (hg₂ : P.genesisBlock acp₀ ∈ st₂.tree)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) (F : Finset (Fin P.n))
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) →
      (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) → a.val ∉ F → ¬ FG.slashable a b)
    {X Z W : NodeBlock P ACP} (hX : X ∈ st₁.tree) (hZ : Z ∈ st₁.tree)
    (hZr : Z.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h) :
    st₂.Anc Z W ∨ ∃ i j Q₁ Q₂,
      E.CountedQuorum ((C₁.chains X.root).map C₁.embed) i Q₁ ∧
      E.CountedQuorum ((C₂.chains W.root).map C₂.embed) j Q₂ ∧
      ¬ (K.Compat i j ∧ (K.model i).Ok F ∧ (K.model j).Ok F) := by
  classical
  by_cases hanc : st₂.Anc Z W
  · exact Or.inl hanc
  obtain ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, hw⟩ :=
    C₁.finalized_crossing C₂ hg₁ hg₂ hX hZr hW hlt fun Y hY hYW hYr =>
      hanc (hU.1 (hsub₂ hY) (hsub₁ hZ) hYr ▸ hYW)
  refine Or.inr ⟨i, j, Q₁, Q₂, hQ₁, hQ₂, ?_⟩
  rintro ⟨hc, hf₁, hf₂⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₁⟩ :=
    ((E.countedQuorum_iff _ _ _).1 hQ₁)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hq₂⟩ :=
    ((E.countedQuorum_iff _ _ _).1 hQ₂)
  obtain ⟨v, hv, hvF⟩ := K.shareAcross i j F Q₁ Q₂ hc hf₁ hf₂ hq₁ hq₂
  obtain ⟨a, ⟨Y, hY, _, ha⟩, b, ⟨Y', hY', _, hb⟩, hav, hab⟩ := hw v hv
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ (hav ▸ hvF) hab

/-- **Equal justified heights agree** (G1.1, G0.5 at the stores). Two justification quorums at
one height with different `J` meet in `2q − n` validators with E2 pairs, one of them in `V`. -/
theorem J_eq_of_hj_eq_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {V : Set (Fin P.n)} (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on held blocks of `st₁` and `st₂` with a signer in `V` are not
    -- slashable.
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {B B' : NodeBlock P ACP} (hB : B ∈ st₁.tree) (hB' : B' ∈ st₂.tree)
    (he : (st₁.σ B.root).hj = (st₂.σ B'.root).hj) :
    (st₁.σ B.root).J = (st₂.σ B'.root).J := by
  by_contra hne
  obtain ⟨W, hW, hw⟩ := justified_crossing hR₁ hR₂ hB hB' he hne
  obtain ⟨v, hvW, hv⟩ := exists_mem_of_ncard_compl_lt hW hV
  obtain ⟨a, ⟨Y, hY, -, ha⟩, b, ⟨Y', hY', -, hb⟩, rfl, hab⟩ := hw v hvW
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ hv hab

/-- **G1.2 at the stores.** A block `F` finalized by the state of a held `X` of `st₁` is a store
ancestor of every held `W` of `st₂` whose state height exceeds the finalized height: otherwise
`F` is not on `W`'s chain (roots are injective on the coherent `U`), and the finality and
crossing quorums meet in `2q − n` validators with slashable pairs, one of them in `V`. -/
theorem finalized_anc_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on held blocks of `st₁` and `st₂` with a signer in `V` are not
    -- slashable.
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {X F W : NodeBlock P ACP} (hX : X ∈ st₁.tree) (hF : F ∈ st₁.tree)
    (hFr : F.root = (st₁.σ X.root).F) (hW : W ∈ st₂.tree)
    (hlt : (st₁.σ X.root).hF < (st₂.σ W.root).h) : st₂.Anc F W := by
  by_contra hn
  obtain ⟨S, hS, hw⟩ := finalized_crossing hR₁ hR₂ hX hFr hW hlt fun Y hY hYW hYr =>
    hn (hU.1 (hsub₂ hY) (hsub₁ hF) hYr ▸ hYW)
  obtain ⟨v, hvS, hv⟩ := exists_mem_of_ncard_compl_lt hS hV
  obtain ⟨a, ⟨Y, hY, -, ha⟩, b, ⟨Y', hY', -, hb⟩, rfl, hab⟩ := hw v hvS
  exact hsafe a b ⟨Y, hY, ha⟩ ⟨Y', hY', hb⟩ hv hab

/-- **`Σ.F` below every block of state height `≥ h_max`** (G1.2 with `h_F ≤ h_j < h ≤ h_max`
on the chain of the block whose state finalizes `Σ.F`). -/
theorem F_anc_of_hmax_le_of_safe {st₁ st₂ : Store P ACP} (hR₁ : st₁.Reachable acp₀)
    (hR₂ : st₂.Reachable acp₀) {U : Set (NodeBlock P ACP)} (hU : Coherent U)
    (hsub₁ : st₁.tree ⊆ U) (hsub₂ : st₂.tree ⊆ U) {V : Set (Fin P.n)}
    (hV : Vᶜ.ncard < 2 * P.fg.q - P.n)
    -- Safety: attestations on held blocks of `st₁` and `st₂` with a signer in `V` are not
    -- slashable.
    (hsafe : ∀ a b, (∃ Y ∈ st₁.tree, a ∈ Y.fgPayload) → (∃ Y ∈ st₂.tree, b ∈ Y.fgPayload) →
      a.val ∈ V → ¬ FG.slashable a b)
    {B : NodeBlock P ACP} (hB : B ∈ st₂.tree) (hle : st₁.hmax ≤ (st₂.σ B.root).h) :
    st₂.Anc st₁.F B := by
  obtain ⟨hF, -, -, -, hge, -, X, hX, hXF⟩ := cache_invariants _ _ _ _ hR₁
  obtain ⟨c, -, -, -, hc⟩ := chain_state_of_chain _ _ _ _ hR₁ X hX
  have hinv := FG.chain_invariants _ _ _ hc
  have hXh := hge X hX
  have h1 := hinv.2.1
  have h2 := hinv.2.2.1
  exact finalized_anc_of_safe hR₁ hR₂ hU hsub₁ hsub₂ hV hsafe hX hF hXF.symm hB (by omega)

end

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {H : Set (Fin P.n)} {U : Set (NodeBlock P ACP)}
  {tr : FGTrace P ACP}

/-- An attestation on a block held by an honest store, with an honest signer, was signed before
the cut. -/
private theorem held_att_signed {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr) {y : Fin P.n} (hy : y ∈ H)
    {i : Nat} {a : FG.Att P.n} (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hav : a.val ∈ H) : ∃ k < i, tr.SignAt a.val k a := by
  obtain ⟨X, hX, haX⟩ := ha
  rcases Store.tree_accepted hr hy hX with rfl | ⟨k, hk, hacc⟩
  · cases haX
  · obtain ⟨k', hk', hs⟩ := hr.unforgeable y hy k a ⟨_, hacc, haX⟩ hav
    exact ⟨k', by omega, hs⟩

/-- Held-attestation safety uses the actual signing history, independently of the block law.
The serialized inputs must be certified by the concrete execution, not stock reachability. -/
theorem held_atts_safeWith {law : OnBlockLaw P ACP}
    (hr : FGLocalRunWith law acp₀ H U tr)
    (signed : ∀ v ∈ H, ∀ cut, ∃ inputs, FG.EntryInputs P.fg inputs ∧
      ∀ k < cut, ∀ a, tr.SignAt v k a → a ∈ (FG.Record.run v FG.Record.empty inputs).2)
    {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b := fun hab => by
  obtain ⟨inputs, hin, hrun⟩ := signed a.val hav (i + j)
  obtain ⟨k, hk, hka⟩ := held_att_signed hr hy ha hav
  obtain ⟨l, hl, hlb⟩ := held_att_signed hr hz hb (hab.1 ▸ hav)
  rw [← hab.1] at hlb
  exact FG.client_safety P.fg a.val inputs hin a (hrun k (by omega) a hka) b
    (hrun l (by omega) b hlb) hab

/-- **Honest held attestations are not slashable.** The stock execution supplies its serialized
client history; the structural provenance argument is shared with other block laws. -/
theorem held_atts_safe (hr : FGLocalRun acp₀ H U tr) {y z : Fin P.n} (hy : y ∈ H) (hz : z ∈ H)
    (i j : Nat) (a b : FG.Att P.n) (ha : ∃ Y ∈ (tr.store y i).tree, a ∈ Y.fgPayload)
    (hb : ∃ Y ∈ (tr.store z j).tree, b ∈ Y.fgPayload) (hav : a.val ∈ H) :
    ¬ FG.slashable a b :=
  held_atts_safeWith hr (fun _ hv cut => Store.signed_run hr hv cut) hy hz i j a b ha hb hav

end

end

end Consensus.ProtocolBlocks

end

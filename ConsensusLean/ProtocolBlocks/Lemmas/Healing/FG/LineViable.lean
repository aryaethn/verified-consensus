module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum

public section

/-! # A line whose high entries are honestly targeted stays viable

A chain leaves a height `h` only with a progress quorum of attestations at height `h` naming the
entry of `h`; with fewer than `q` faulty validators one of them is honest
(`entry_att_of_lt`). If every honest attestation above height `H` names a block compatible with
`P`, then the store's top height is reached through `P`'s line: a block `W ⪯ P` above the
finalized tip at height `≥ H + 1` has a viable descendant, at the top height, or `W` itself at
the top height less one under the justification (`mem_viableTree_of_line`). -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section Chain

variable {n : Nat}

/-- Counting attestations: every new bit is the signer of a counted attestation at the height,
naming the entry. -/
private theorem foldl_bits_entry (σ : FG.ChainState n) (atts : List (FG.Att n)) :
    ∀ v ∈ (atts.foldl FG.ChainState.processAtt σ).prog ∪
        (atts.foldl FG.ChainState.processAtt σ).target,
      v ∈ σ.prog ∪ σ.target ∨ ∃ a ∈ atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th := by
  induction atts generalizing σ with
  | nil => exact fun v hv => Or.inl hv
  | cons b l ih =>
    have hb : ∀ v ∈ (σ.processAtt b).prog ∪ (σ.processAtt b).target,
        v ∈ σ.prog ∪ σ.target ∨ (b.val = v ∧ b.h = σ.h ∧ b.T = σ.Th) := by
      intro v hv
      unfold FG.ChainState.processAtt at hv
      repeat' split at hv
      all_goals simp only [Finset.mem_union, Finset.mem_insert] at hv
      all_goals aesop
    obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq σ [b]
    have hh : (σ.processAtt b).h = σ.h := by simpa using congrArg FG.ChainState.h he
    have hT : (σ.processAtt b).Th = σ.Th := by simpa using congrArg FG.ChainState.Th he
    intro v hv
    rw [List.foldl_cons] at hv
    rcases ih (σ.processAtt b) v hv with hv | ⟨a, ha, rfl, hah, haT⟩
    · rcases hb _ hv with hv | ⟨rfl, hbh, hbT⟩
      · exact Or.inl hv
      · exact Or.inr ⟨b, List.mem_cons_self, rfl, hbh, hbT⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, rfl, hah.trans hh, haT.trans hT⟩

/-- One block keeps the height and entry, with bits from old bits and its attestations on the
entry; or it enters the next height after a quorum of such bits. -/
private theorem step_bits_entry {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') :
    (σ'.h = σ.h ∧ σ'.Th = σ.Th ∧ ∀ v ∈ σ'.prog ∪ σ'.target,
        v ∈ σ.prog ∪ σ.target ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) ∨
      (σ'.h = σ.h + 1 ∧ σ'.prog ∪ σ'.target = ∅ ∧ ∃ S : Finset (Fin gp.n), gp.q ≤ S.card ∧
        ∀ v ∈ S, v ∈ σ.prog ∪ σ.target ∨ ∃ a ∈ B.atts, a.val = v ∧ a.h = σ.h ∧ a.T = σ.Th) := by
  obtain ⟨-, rfl⟩ := (gp.stateTransition_eq_some).1 h
  have h2 := foldl_bits_entry { σ with s := B.slot } B.atts
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at h2 ⊢
  dsimp only at h2 ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hc⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  rcases hc with ⟨hj, he'⟩ | ⟨-, ht, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · exact Or.inr ⟨by simp [FG.ChainState.advance], by simp [FG.ChainState.advance], _,
      hj.1, fun v hv => h2 v (Finset.mem_union_right _ hv)⟩
  · exact Or.inr ⟨by simp [FG.ChainState.advance], by simp [FG.ChainState.advance], _,
      ht.1, fun v hv => h2 v (Finset.mem_union_left _ hv)⟩
  · exact Or.inl ⟨rfl, rfl, h2⟩

end Chain

section Store

variable {P : Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

/-- **Every height a held chain leaves has an honest attestation on its entry.** With fewer than
`q` faulty validators, for every `1 ≤ h < σ[X].h`, an ancestor `Z` of `X` has height `h`, and a
held block carries an honest attestation of height `h` naming `Z`'s entry. -/
theorem entry_att_of_lt (hr : st.Reachable acp₀) {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q)
    {X : NodeBlock P ACP} (hX : X ∈ st.tree) :
    ∀ h, 1 ≤ h → h < (st.σ X.root).h →
      ∃ Z ∈ st.tree, st.Anc Z X ∧ (st.σ Z.root).h = h ∧
        ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ a.h = h ∧ a.T = (st.σ Z.root).Th := by
  suffices key : (∀ v ∈ (st.σ X.root).prog ∪ (st.σ X.root).target,
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val = v ∧ a.h = (st.σ X.root).h ∧
        a.T = (st.σ X.root).Th) ∧
      ∀ h, 1 ≤ h → h < (st.σ X.root).h →
        ∃ Z ∈ st.tree, st.Anc Z X ∧ (st.σ Z.root).h = h ∧
          ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ a.h = h ∧ a.T = (st.σ Z.root).Th
    from key.2
  have hg := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.2.2 X hX
  clear hX
  induction hg with
  | refl =>
    change (∀ v ∈ (st.σ P.genesisRoot).prog ∪ (st.σ P.genesisRoot).target, _) ∧
      ∀ h, 1 ≤ h → h < (st.σ P.genesisRoot).h → _
    rw [σ_genesis hr]
    refine ⟨fun v hv => ?_, fun h h1 h2 => ?_⟩
    · rcases Finset.mem_union.1 hv with hv | hv <;> exact absurd hv (Finset.notMem_empty _)
    simp only [FG.ChainState.init] at h2
    omega
  | @tail W' W _ hpar ih =>
    obtain ⟨hW'₁, hW₁, hp⟩ := hpar
    obtain ⟨-, -, -, ht⟩ := step_σ hr hW₁ hp
    have hanc : st.Anc W' W := Relation.ReflTransGen.single ⟨hW'₁, hW₁, hp⟩
    have old : ∀ v, v ∈ (st.σ W'.root).prog ∪ (st.σ W'.root).target ∨
        (∃ a ∈ W.fgView.atts, a.val = v ∧ a.h = (st.σ W'.root).h ∧ a.T = (st.σ W'.root).Th) →
        ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val = v ∧ a.h = (st.σ W'.root).h ∧
          a.T = (st.σ W'.root).Th := by
      rintro v (hv | ⟨a, ha, hav, hah, haT⟩)
      · exact ih.1 v hv
      · exact ⟨W, hW₁, a, ha, hav, hah, haT⟩
    have lift : ∀ h, 1 ≤ h → h < (st.σ W'.root).h →
        ∃ Z ∈ st.tree, st.Anc Z W ∧ (st.σ Z.root).h = h ∧
          ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ H ∧ a.h = h ∧ a.T = (st.σ Z.root).Th := by
      intro h h1 h2
      obtain ⟨Z, hZ, hZW, hZh, hY⟩ := ih.2 h h1 h2
      exact ⟨Z, hZ, hZW.trans hanc, hZh, hY⟩
    rcases step_bits_entry ht with ⟨he, hTh, hbits⟩ | ⟨he, hnil, S, hS, hSv⟩
    · refine ⟨fun v hv => he ▸ hTh ▸ old v (hbits v hv), fun h h1 h2 => lift h h1 (he ▸ h2)⟩
    · obtain ⟨S, hS, hSv⟩ : ∃ S : Finset (Fin P.n), P.fg.q ≤ S.card ∧ ∀ v ∈ S,
          v ∈ (st.σ W'.root).prog ∪ (st.σ W'.root).target ∨ ∃ a ∈ W.fgView.atts,
            a.val = v ∧ a.h = (st.σ W'.root).h ∧ a.T = (st.σ W'.root).Th := ⟨S, hS, hSv⟩
      refine ⟨fun v hv => absurd hv (Finset.eq_empty_iff_forall_notMem.1 hnil v),
        fun h h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (he ▸ h2) with h2 | rfl
      · exact lift h h1 h2
      · obtain ⟨v, hvS, hvH⟩ : ∃ v ∈ S, v ∈ H := by
          by_contra hc
          have : (↑S : Set (Fin P.n)) ⊆ Hᶜ := fun v hv h => hc ⟨v, hv, h⟩
          have := Set.ncard_le_ncard this (Set.toFinite _)
          rw [Set.ncard_coe_finset] at this
          omega
        obtain ⟨Y, hY, a, ha, rfl, hah, haT⟩ := old v (hSv v hvS)
        exact ⟨W', hW'₁, hanc, rfl, Y, hY, a, ha, hvH, hah, haT⟩

/-- Ancestry above the finalized tip is ancestry in the FG frame's tree. -/
private theorem frame_anc {B C : NodeBlock P ACP} (hFB : st.Anc st.F B) (hBC : st.Anc B C) :
    st.toFrame.Anc B C := by
  induction hBC with
  | refl => exact .refl
  | @tail Y C hBY hYC ih =>
    exact ih.tail ⟨⟨hYC.1, hFB.trans hBY⟩, ⟨hYC.2.1, (hFB.trans hBY).tail hYC⟩, hYC.2.2⟩

/-- The entry of a height on a held chain names every block of that height below the chain's
top: two ancestors of `X` at the entry's height share its entry. -/
private theorem Th_eq_entry (hr : st.Reachable acp₀) {X Z E : NodeBlock P ACP}
    (hZX : st.Anc Z X) (hEX : st.Anc E X) (hh : (st.σ Z.root).h = (st.σ E.root).h)
    (hET : (st.σ E.root).Th = E.root) : (st.σ Z.root).Th = E.root := by
  rcases Anc.total (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1 hZX hEX with h | h
  · exact (Healing.Th_eq_of_anc hr h hh.symm).symm.trans hET
  · exact (Healing.Th_eq_of_anc hr h hh).trans hET

/-- **A line whose high entries are honestly targeted stays viable.** With fewer than `q` faulty
validators, if every honest attestation of a held block above height `H` names a block compatible
with `P`, then every `W ⪯ P` above the finalized tip with state height at least `H + 1` is in the
viable tree. -/
theorem mem_viableTree_of_line (hr : st.Reachable acp₀) {Hs : Set (Fin P.n)}
    (hq : Hsᶜ.ncard < P.fg.q) (H : Nat) {Pb : NodeBlock P ACP}
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.val ∈ Hs → H < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Pb ∨ st.Anc Pb E)
    {W : NodeBlock P ACP} (hW : W ∈ st.tree) (hF : st.Anc st.F W) (hWP : st.Anc W Pb)
    (hh : H + 1 ≤ (st.σ W.root).h) : W ∈ st.toFrame.viableTree st.tree := by
  suffices hs : ∃ W' ∈ st.tree, st.Anc W W' ∧ st.IsViable W' by
    obtain ⟨W', hW', hWW', hv⟩ := hs
    exact ⟨hW, frame_anc .refl hF, W', hW', ⟨hW', hF.trans hWW', hv⟩, frame_anc hF hWW'⟩
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  by_cases hWm : st.hmax ≤ (st.σ W.root).h
  · exact ⟨W, hW, .refl, Or.inl hWm⟩
  push Not at hWm
  -- the honest entry of the height below the top, on the top chain
  obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    entry_att_of_lt hr hq hX (st.hmax - 1) (by omega) (by omega)
  obtain ⟨E, hE, hEX, hEh, hET⟩ :=
    Goldilocks.Store.entry_at_height P ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
  have hZT := Th_eq_entry hr hZX hEX (hZh.trans hEh.symm) hET
  have hXv : st.IsViable X := Or.inl hXh.ge
  rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEP | hPE
  · rcases Anc.total hcoh hEP hWP with hEW | hWE
    · -- `W` is at the height below the top, entered at `E`
      have hWh : (st.σ W.root).h + 1 = st.hmax := by
        have := Healing.h_le_of_store_anc hr hEW
        omega
      have hjm := hj_lt_hmax_of_reachable hr
      by_cases hj : st.hj + 1 < st.hmax
      · exact ⟨W, hW, .refl, Or.inr ⟨hWh, Or.inl hj⟩⟩
      obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hK
      obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
      rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
      · omega
      have hKh := hj_lt_h hr hK
      obtain ⟨Z', -, hZK, hZh', Y', hY', a', ha', haH', hah', haT'⟩ :=
        entry_att_of_lt hr hq hK (st.hmax - 1) (by omega) (by omega)
      have hZT' := Th_eq_entry hr hZK hJK (by omega) hJT
      rcases hT Y' hY' a' ha' haH' (by omega) st.J hJt (hZT' ▸ haT').symm with hJP | hPJ
      · have hJW : st.Anc st.J W := by
          rcases Anc.total hcoh hJP hWP with hJW | hWJ
          · exact hJW
          · have h1 := Healing.Th_eq_of_anc hr hWJ (by omega)
            have h2 := Healing.Th_eq_of_anc hr hEW (by omega)
            obtain rfl : st.J = E := hcoh.1 hJt hE (by rw [← hJT, h1, h2, hET])
            exact hEW
        exact ⟨W, hW, .refl, Or.inr ⟨hWh, Or.inr hJW⟩⟩
      · exact ⟨K, hK, hWP.trans (hPJ.trans hJK), Or.inl (by omega)⟩
    · exact ⟨X, hX, hWE.trans hEX, hXv⟩
  · exact ⟨X, hX, hWP.trans (hPE.trans hEX), hXv⟩

/-- **A high justification is honestly attested.** With fewer than `q` faulty validators, when
the store's justified height exceeds `H`, a block of the store carries an attestation of a signer
in `Hs`, above height `H`, naming `Σ.J` (the entry attestation of `Σ.J`'s justifying height; the
step of stock's high case, Goldilocks/Lemmas/Growing/Healing/Kernel/VoteDomain.lean:138-160). -/
theorem J_honest_att (hr : st.Reachable acp₀) {Hs : Set (Fin P.n)}
    (hq : Hsᶜ.ncard < P.fg.q) {H : Nat} (hh : H + 1 ≤ st.hj) :
    ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, a.val ∈ Hs ∧ H < a.h ∧ a.T = st.J.root := by
  have hcoh := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
  obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hK
  obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
  rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
  · omega
  have hKh := hj_lt_h hr hK
  obtain ⟨Z, -, hZK, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
    entry_att_of_lt hr hq hK st.hj (by omega) (by omega)
  have hZT := Th_eq_entry hr hZK hJK (by omega) hJT
  exact ⟨Y, hY, a, ha, haH, by omega, haT.trans hZT⟩

end Store

end Consensus.ProtocolBlocks

end

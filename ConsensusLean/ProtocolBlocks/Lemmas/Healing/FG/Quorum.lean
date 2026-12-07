module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.HeldChains
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Invariants
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Healing/Retention/Quorum.lean`
-/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section

section

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}

private theorem replay_prog {ι : Type} {gp : FG.FGParams} {K : QuorumFamily ι gp.n}
    (E : FGExecution gp K) {c : List E.Block} {s : E.State}
    (hc : E.replay c = some s) :
    ∀ v ∈ (E.view s).prog, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.T = (E.view s).Th := by
  classical
  refine E.replay_induction (P := fun c s =>
    ∀ v ∈ (E.view s).prog, ∃ a ∈ gp.chainAtts (c.map E.block),
      a.val = v ∧ a.T = (E.view s).Th) ?_ ?_ hc
  · rw [E.initial_view]
    simp [FG.ChainState.init]
  intro c s b t _ ih ht
  rw [(E.step_sound s b t ht).2.2]
  have hp := fun v => @Store.mem_foldl_prog _
    { E.view s with s := (E.block b).slot } (E.block b).atts v
  obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block b).slot } (E.block b).atts
  rw [he] at hp ⊢
  let σ₀ := E.view s
  let B := E.block b
  obtain ⟨F, hF, σ, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he']
  · simp [FG.ChainState.advance]
  · simp [FG.ChainState.advance]
  intro v hv
  rcases hp v hv with hv | ⟨a, ha, hav, haT⟩
  · obtain ⟨a, ha, hav, haT⟩ := ih v hv
    exact ⟨a, by simpa [FG.FGParams.chainAtts] using List.mem_append_left (E.block b).atts ha,
      hav, haT⟩
  · exact ⟨a, by simpa [FG.FGParams.chainAtts] using
      List.mem_append_right (gp.chainAtts (c.map E.block)) ha, hav, haT⟩

/-- Leaving an entry along held ancestry selects an actual crossing test at the entry's
height naming it, with every signer's attestation held on the ancestry. -/
theorem FGStoreExecution.entry_change_counted {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hg : P.genesisBlock acp₀ ∈ st.tree)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A X T : NodeBlock P ACP} (hAX : st.Anc A X) (hAT : (st.σ A.root).Th = T.root)
    (hne : ¬ ((st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = T.root)) :
    ∃ Y Z i Q, st.Anc A Y ∧ st.Anc Z X ∧ Y ∈ st.tree ∧ Z ∈ st.tree ∧
      Z.parent = some Y.root ∧
      E.CountedAtHeight (((C.chains Y.root).map C.embed) ++ [C.embed Z]) i
        (st.σ A.root).h T.root Q ∧
      ∀ v ∈ Q, ∃ a, (∃ W ∈ st.tree, st.Anc W Z ∧ a ∈ W.fgPayload) ∧
        a.val = v ∧ a.T = T.root := by
  classical
  induction hAX with
  | refl => exact (hne ⟨rfl, hAT⟩).elim
  | @tail X Z hAX hXZ ih =>
    by_cases hsame : (st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = T.root
    · obtain ⟨hX, hZ, hp⟩ := hXZ
      have ht := hstep X Z hX hZ hp
      have hr := C.replay X hX
      have hI := E.invariant hr
      have hs := (E.step_sound _ _ _ ht).2.2
      have hsub := FG.ChainState.foldl_processAtt_target_subset
        { E.view (C.stateAt X.root) with s := (E.block (C.embed Z)).slot }
        (E.block (C.embed Z)).atts hI.target_subset
      have hprog := fun v => @Store.mem_foldl_prog _
        { E.view (C.stateAt X.root) with s := (E.block (C.embed Z)).slot }
        (E.block (C.embed Z)).atts v
      obtain ⟨f, p, q, he⟩ := FG.ChainState.foldl_processAtt_eq
        { E.view (C.stateAt X.root) with s := (E.block (C.embed Z)).slot }
        (E.block (C.embed Z)).atts
      rw [he] at hs hsub hprog
      dsimp only at hs hsub hprog
      let σ₀ := E.view (C.stateAt X.root)
      let B := E.block (C.embed Z)
      obtain ⟨F, hF, σ, rfl, -, hcase⟩ := FG.QuorumStep.heightEvents_cases
        (K.model (E.index (C.stateAt X.root))).Q P.fg.δt
        { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }
      have hcross : (FG.QuorumStep.heightEvents
          (K.model (E.index (C.stateAt X.root))).Q P.fg.δt
          { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }).h = σ₀.h + 1 := by
        rcases hcase with ⟨_, he'⟩ | ⟨_, _, he'⟩ | ⟨-, -, he'⟩
        · rw [he']; rfl
        · rw [he']; rfl
        · have hs' := hs.trans he'
          have hh := congrArg FG.ChainState.h hs'
          have hT := congrArg FG.ChainState.Th hs'
          change (E.view (C.stateAt Z.root)).h = (E.view (C.stateAt X.root)).h at hh
          change (E.view (C.stateAt Z.root)).Th = (E.view (C.stateAt X.root)).Th at hT
          rw [C.view_stateAt, C.view_stateAt] at hh hT
          exact (hne ⟨hh.trans hsame.1, hT.trans hsame.2⟩).elim
      have hh := C.view_stateAt X.root
      have hb := FG.QuorumStep.finalizePrune_bits (K.model (E.index (C.stateAt X.root))).Q
        { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }
      have hfh := FG.QuorumStep.finalizePrune_height (K.model (E.index (C.stateAt X.root))).Q
        { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }
      have hσh : σ₀.h = (st.σ A.root).h := (congrArg FG.ChainState.h hh).trans hsame.1
      have hσT : σ₀.Th = T.root := (congrArg FG.ChainState.Th hh).trans hsame.2
      obtain ⟨votes, htest, hvp⟩ : ∃ votes, (votes =
            ({ σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q } :
              FG.ChainState P.n).target ∧
            (K.model (E.index (C.stateAt X.root))).Q votes ∧
            FG.QuorumStep.justifies (K.model (E.index (C.stateAt X.root))).Q
              (FG.QuorumStep.finalizePrune (K.model (E.index (C.stateAt X.root))).Q
                { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }) ∨
          ¬ FG.QuorumStep.justifies (K.model (E.index (C.stateAt X.root))).Q
              (FG.QuorumStep.finalizePrune (K.model (E.index (C.stateAt X.root))).Q
                { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q }) ∧
            votes = ({ σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q } :
              FG.ChainState P.n).prog ∧
            (K.model (E.index (C.stateAt X.root))).Q votes ∧
            FG.QuorumStep.timesOut (K.model (E.index (C.stateAt X.root))).Q P.fg.δt
              (FG.QuorumStep.finalizePrune (K.model (E.index (C.stateAt X.root))).Q
                { σ₀ with s := B.slot, L := B.root, fin := f, prog := p, target := q })) ∧
          votes ⊆ p := by
        rw [FG.QuorumStep.heightEvents_eq] at hcross
        dsimp only at hcross
        split_ifs at hcross with hj ht
        · have hq := ((FG.QuorumStep.justifies_iff _ _).1 hj).1
          rw [hb.1] at hq
          exact ⟨q, Or.inl ⟨rfl, hq, hj⟩, hsub⟩
        · have hq := ((FG.QuorumStep.timesOut_iff _ _ _).1 ht).1
          rw [hb.2] at hq
          exact ⟨p, Or.inr ⟨hj, rfl, hq, ht⟩, Finset.Subset.refl _⟩
        · exact absurd (hcross.symm.trans hfh) (Nat.succ_ne_self _)
      refine ⟨X, Z, E.index (C.stateAt X.root), votes, hAX, .refl, hX, hZ, hp,
        (E.countedAtHeight_iff _ _ _ _ _).2
          ⟨(C.chains X.root).map C.embed, C.embed Z, [], C.stateAt X.root,
            C.stateAt Z.root, by simp, hr, ht, rfl, by
              rw [he]
              exact Or.inr ⟨hσh, hσT, htest⟩⟩,
        fun v hv => ?_⟩
      rcases hprog v (hvp hv) with hv | ⟨a, ha, hav, haT⟩
      · obtain ⟨a, ha, hav, haT⟩ := replay_prog E hr v hv
        obtain ⟨W, hW, hWX, haW⟩ := (C.held_chain hg hX).2 a ha
        refine ⟨a, ⟨W, hW, hWX.tail ⟨hX, hZ, hp⟩, haW⟩, hav, ?_⟩
        rw [C.view_stateAt] at haT
        exact haT.trans hsame.2
      · rw [C.block_view] at ha
        refine ⟨a, ⟨Z, hZ, .refl, ha⟩, hav, ?_⟩
        rw [C.view_stateAt] at haT
        exact haT.trans hsame.2
    · obtain ⟨Y, W, i, Q, hAY, hWX, hY, hW, hp, hQ, hv⟩ := ih hsame
      exact ⟨Y, W, i, Q, hAY, hWX.tail hXZ, hY, hW, hp, hQ, hv⟩

/-- Leaving an entry along held ancestry selects an actual progress quorum naming it.
The caller can discharge its budget at this witness, rather than at all prefixes
(`entry_change_counted` without the height). -/
theorem FGStoreExecution.entry_change_quorum {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hg : P.genesisBlock acp₀ ∈ st.tree)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A X T : NodeBlock P ACP} (hAX : st.Anc A X) (hAT : (st.σ A.root).Th = T.root)
    (hne : ¬ ((st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = T.root)) :
    ∃ Y Z i Q, st.Anc A Y ∧ st.Anc Z X ∧ Y ∈ st.tree ∧ Z ∈ st.tree ∧
      Z.parent = some Y.root ∧
      E.CountedQuorum (((C.chains Y.root).map C.embed) ++ [C.embed Z]) i Q ∧
      ∀ v ∈ Q, ∃ a, (∃ W ∈ st.tree, st.Anc W Z ∧ a ∈ W.fgPayload) ∧
        a.val = v ∧ a.T = T.root := by
  obtain ⟨Y, Z, i, Q, hAY, hZX, hY, hZ, hp, hQ, hv⟩ := C.entry_change_counted hg hstep hAX hAT hne
  exact ⟨Y, Z, i, Q, hAY, hZX, hY, hZ, hp, hQ.forget, hv⟩

/-- Entry retention follows by discharging only the selected contrary certificate. -/
theorem FGStoreExecution.entry_kept {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hg : P.genesisBlock acp₀ ∈ st.tree)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {H : Set (Fin P.n)} {A X T : NodeBlock P ACP}
    (hAX : st.Anc A X) (hAT : (st.σ A.root).Th = T.root)
    (hE : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = T.root → a.val ∉ H)
    (hmeet : ∀ Y Z i Q, st.Anc A Y → st.Anc Z X → Y ∈ st.tree → Z ∈ st.tree →
      Z.parent = some Y.root →
      E.CountedQuorum (((C.chains Y.root).map C.embed) ++ [C.embed Z]) i Q →
      (∀ v ∈ Q, ∃ a, (∃ W ∈ st.tree, st.Anc W Z ∧ a ∈ W.fgPayload) ∧
        a.val = v ∧ a.T = T.root) → ∃ v ∈ Q, v ∈ H) :
    (st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = T.root := by
  by_contra hn
  obtain ⟨Y, Z, i, Q, hAY, hZX, hY, hZ, hp, hQ, hv⟩ :=
    C.entry_change_quorum hg hstep hAX hAT hn
  obtain ⟨v, hvQ, hvH⟩ := hmeet Y Z i Q hAY hZX hY hZ hp hQ hv
  obtain ⟨a, ⟨W, hW, -, ha⟩, hav, haT⟩ := hv v hvQ
  exact hE W hW a ha haT (hav ▸ hvH)

/-- A high held justification is compatible, or leaving its entry selects an actual
counted certificate whose fault budget fails. Only that selected budget is needed. -/
theorem FGStoreExecution.J_compatible_or_budget_failure {ι : Type}
    {K : QuorumFamily ι P.n} {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hg : P.genesisBlock acp₀ ∈ st.tree)
    (hgen : st.σ P.genesisRoot = FG.ChainState.init P.fg)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hentry : ∀ Y ∈ st.tree, ∃ A ∈ st.tree,
      A.root = (st.σ Y.root).Th ∧ st.Anc A Y ∧
      (st.σ A.root).h = (st.σ Y.root).h ∧ (st.σ A.root).Th = A.root)
    {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U)
    (F : Finset (Fin P.n)) {B J W : NodeBlock P ACP} {Hz : Nat}
    (hW : W ∈ st.tree) (hJ : J ∈ st.tree)
    (hanc : Goldilocks.Anc st.tree (P.genesisBlock acp₀) W)
    (hJr : J.root = (st.σ W.root).J) (hj : Hz + 1 ≤ (st.σ W.root).hj)
    (hrow : ∀ A ∈ st.tree, Hz + 1 ≤ (st.σ A.root).h → (st.σ A.root).Th = A.root →
      ¬ Goldilocks.Compatible U A B →
      ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, a.T = A.root → a.val ∈ F) :
    Goldilocks.Compatible U J B ∨
      ∃ Y Z i Q, st.Anc J Y ∧ st.Anc Z W ∧ Y ∈ st.tree ∧ Z ∈ st.tree ∧
        Z.parent = some Y.root ∧
        E.CountedQuorum (((C.chains Y.root).map C.embed) ++ [C.embed Z]) i Q ∧
        ¬ (K.model i).Ok F := by
  classical
  by_cases hc : Goldilocks.Compatible U J B
  · exact Or.inl hc
  obtain ⟨A, hA, hAW, hAr, hAh, hAT⟩ :=
    (C.chain_pairs_entry hgen hstep hentry hanc).1 (by omega)
  obtain rfl : A = J := hU.1 (hsub hA) (hsub hJ) (hAr.trans hJr.symm)
  have hI := E.invariant (C.replay W hW)
  have hlt := hI.hj_lt_h
  rw [C.view_stateAt] at hlt
  obtain ⟨Y, Z, i, Q, hJY, hZW, hY, hZ, hp, hQ, hv⟩ :=
    C.entry_change_quorum hg hstep hAW hAT (by rintro ⟨hh, -⟩; omega)
  refine Or.inr ⟨Y, Z, i, Q, hJY, hZW, hY, hZ, hp, hQ, ?_⟩
  intro hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hq⟩ := (E.countedQuorum_iff _ _ _).1 hQ
  obtain ⟨v, hvQ, hvF⟩ := (K.model i).share F Q Q hf hq hq
  obtain ⟨a, ⟨X, hX, -, ha⟩, hav, haT⟩ := hv v (Finset.mem_inter.1 hvQ).1
  exact hvF (hav ▸ hrow _ hA (by omega) hAT hc X hX a ha haT)

/-- The state of a held block is above its justification: `h_j < h`. -/
theorem hj_lt_h (hr : st.Reachable acp₀) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    (st.σ B.root).hj < (st.σ B.root).h := by
  obtain ⟨c, -, -, -, hc⟩ := Goldilocks.Store.chain_state_of_chain P ACP acp₀ _ hr B hB
  exact (FG.chain_invariants P.fg _ _ hc).2.2.1

/-- The justification of a held block's state names a held ancestor: genesis, or the entry of
the justified height. -/
theorem J_entry_of_reachable (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).J ∧ st.Anc E W ∧ (E = P.genesisBlock acp₀ ∨
      ((st.σ E.root).h = (st.σ W.root).hj ∧ (st.σ E.root).Th = E.root)) := by
  obtain ⟨E, hE, hEr, hEW, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  exact ⟨E, hE, hEr, hEW, hcase.imp And.left id⟩

/-- The block named by a justification has at least its recorded height, including genesis. -/
theorem J_height_le (hr : st.Reachable acp₀) {W J : NodeBlock P ACP}
    (hW : W ∈ st.tree) (hJ : J ∈ st.tree) (hJr : J.root = (st.σ W.root).J) :
    (st.σ W.root).hj ≤ (st.σ J.root).h := by
  obtain ⟨E, hE, hEr, -, hcase⟩ := Goldilocks.Store.J_entry_hj P ACP hr hW
  obtain rfl : E = J := (Goldilocks.Store.accepted_tree P ACP acp₀ _ hr).2.1.1
    hE hJ (hEr.trans hJr.symm)
  rcases hcase with ⟨-, hh⟩ | ⟨hh, -⟩
  · rw [hh]; exact Nat.zero_le _
  · exact hh.ge

/-- **The prefix-local quorum-free core** (the counting of
`Store.quorum_free_entries` at one store). If no honest signer has an attestation naming `E` on a
block of the store and the faulty validators are fewer than `q`, then every block above an
ancestor with entry `E` keeps that ancestor's height and the entry `E`. -/
theorem entry_kept (hr : st.Reachable acp₀) {H : Set (Fin P.n)} (hq : Hᶜ.ncard < P.fg.q)
    {E : NodeBlock P ACP}
    (hE : ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = E.root → a.val ∉ H)
    {A X : NodeBlock P ACP} (hAX : st.Anc A X) (hATh : (st.σ A.root).Th = E.root) :
    (st.σ X.root).h = (st.σ A.root).h ∧ (st.σ X.root).Th = E.root := by
  obtain ⟨-, -, hg, -⟩ := Goldilocks.Store.accepted_tree P ACP acp₀ st hr
  let C := FGStoreExecution.stock hr
  have hs : ∀ r, C.stateAt r = st.σ r := C.view_stateAt
  have hb : ∀ B, C.embed B = B.fgView := C.block_view
  refine C.entry_kept hg (fun Y Z hY hZ hp => ?_) hAX hATh hE ?_
  · rw [hs, hs, hb]
    obtain ⟨Y', hY', hYr, ht⟩ := hr.step_σ hZ hp
    have he : Y' = Y := Option.some.inj
      ((hY' : st.blocks Y'.root = some Y').symm.trans
        (hYr ▸ (hY : st.blocks Y.root = some Y)))
    subst Y'
    exact ht
  · intro Y Z i Q _ _ _ _ _ hQ _
    obtain ⟨-, -, -, -, -, -, -, -, -, _, hqQ⟩ :=
      ((FGExecution.stock P.fg).countedQuorum_iff _ _ _).1 hQ
    rw [QuorumFamily.stock_model, QuorumModel.stock_quorum] at hqQ
    by_contra! hn
    have hcard := Set.ncard_le_ncard (s := (↑Q : Set (Fin P.fg.n))) (t := Hᶜ) hn
    rw [Set.ncard_coe_finset] at hcard
    change Q.card ≤ (Hᶜ : Set (Fin P.n)).ncard at hcard
    omega

/-- **A high `Σ.J` is compatible with `B`** when, for every high entry of
the store that conflicts with `B`, no honest signer has an attestation naming it on a block of
the store: otherwise its entry is kept above it (`entry_kept`), against `h_j < h` at the block
whose state justifies it. A genesis `Σ.J` is below `B`. -/
theorem J_compatible_of_rows (hr : st.Reachable acp₀) {H : Set (Fin P.n)}
    (hq : Hᶜ.ncard < P.fg.q) {U : Set (NodeBlock P ACP)} (hU : Coherent U) (hsub : st.tree ⊆ U)
    {B : NodeBlock P ACP} (hgB : Goldilocks.Anc U (P.genesisBlock acp₀) B) {Hz : Nat}
    (hrow : ∀ E ∈ st.tree, Hz + 1 ≤ (st.σ E.root).h → (st.σ E.root).Th = E.root →
      ¬ Goldilocks.Compatible U E B → ∀ W ∈ st.tree, ∀ a ∈ W.fgPayload, a.T = E.root → a.val ∉ H)
    (hj : Hz + 1 ≤ st.hj) : Goldilocks.Compatible U st.J B := by
  obtain ⟨-, hJ, -, ⟨Bj, hBj, hBjJ, hBjhj⟩, -⟩ :=
    Goldilocks.Store.cache_invariants P ACP acp₀ st hr
  obtain ⟨E, hE, hEr, hEBj, hcase⟩ := J_entry_of_reachable hr hBj
  obtain rfl : E = st.J := hU.1 (hsub hE) (hsub hJ) (hEr.trans hBjJ)
  rcases hcase with he | ⟨hEh, hETh⟩
  · rw [he]
    exact Or.inl hgB
  · by_contra hc
    have h₁ := (entry_kept hr hq (hrow _ hE (by omega) hETh hc) hEBj hETh).1
    have h₂ := hj_lt_h hr hBj
    omega

end

end

end Consensus.ProtocolBlocks

end

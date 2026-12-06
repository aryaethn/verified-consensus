module
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Records
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Transition
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.StepBits

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Obligations/FinPair.lean`
-/

public section

/-! # Goldilocks Obligations: the finality pair of an entry state (the fin-pair link)

The premise `hsig` of `window_justifies_of_lock` asks that each honest target attestation for
`(h, T)` carries, as its finality pair, `(σ.h_j, σ.J)` of every held honest state `σ` with
`σ.T_h = T` that has its previous height justified with that pair pending. The attestation from
`awake_signs_target` carries `Λ.finality_pair(σe)` of the entry state `σe = σ[T]`. These agree
exactly when the record permits `(σ.h_j, σ.J)`:

* `J_hj_eq_of_anc`: along ancestry at one height, `J` and `h_j` stay (only a justification, which
  advances the height, sets them). `pending` is not constant within a height (the prune of
  `finalize` drops pairs), but `finality_pair` at an entry whose previous height is justified does
  not read it.
* `entry_J_hj`: the entry block of a held block has the same `h`, `T_h`, `J`, `h_j`.
* `finalityPair_eq_iff_of_previousHeightJustified`: for two states with the same `h`, `h_j`, `J`,
  previous height justified, `finality_pair(σe) = (σ.h_j, σ.J)` iff the record permits `(σ.h_j,
  σ.J)`.
* `finalityPair_entry_iff`: the trace form (honest `y`, `p`, any cuts); the pending premise of
  `hsig` is not needed.
* `finalityPair_entry_healed`: under `HealedRecords`, with `h₀ ≤ σ.h_j` and `σ.J = E σ.h_j`.
* `J_eq_entry_of_healed`: under `HealedRecords` and `f < q`, `σ.J = E σ.h_j` when
  `h₀ ≤ σ.h_j` and `1 ≤ σ.h_j` (an honest attestation of the target quorum names `E σ.h_j`).
* `finalityPair_entry_healed'`: `finalityPair_entry_healed` without the `J` premise.

Counterexample shape for dropping `permits`: `y`'s record has `target[σ.h_j] = some T' ≠ σ.J`
(an own target attestation at `h_j` for another block, possible below `h₀`), so `finality_pair(σe)`
is `⊥` while `σ` has its previous height justified. -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Healing (h_le_of_store_anc Th_eq_of_anc stateTransition_bits)

/-- An actual selected step at unchanged height preserves its justification. -/
private theorem selected_step_J_of_h {gp : FG.FGParams} {ι : Type}
    {K : QuorumFamily ι gp.n} (E : FGExecution gp K) {s t : E.State} {B : E.Block}
    (ht : E.step s B = some t) (hh : (E.view t).h = (E.view s).h) :
    (E.view t).J = (E.view s).J ∧ (E.view t).hj = (E.view s).hj := by
  classical
  have he := (E.step_sound _ _ _ ht).2.2
  rw [he] at hh ⊢
  obtain ⟨f, p, q, hf⟩ := FG.ChainState.foldl_processAtt_eq
    { E.view s with s := (E.block B).slot } (E.block B).atts
  rw [hf] at hh ⊢
  dsimp only at hh ⊢
  let σ₀ := E.view s
  let b := E.block B
  obtain ⟨F, hF, σ, rfl, _, hc⟩ := FG.QuorumStep.heightEvents_cases
    (K.model (E.index s)).Q gp.δt
    { σ₀ with s := b.slot, L := b.root, fin := f, prog := p, target := q }
  rcases hc with ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> rw [hc] at hh ⊢
  · simp [FG.ChainState.advance, σ₀] at hh
  · simp [FG.ChainState.advance, σ₀] at hh
  · exact ⟨rfl, rfl⟩

/-- Equal endpoint heights preserve justification along an actual selected trajectory. -/
theorem FGStoreExecution.J_hj_eq_of_anc {P : Goldilocks.Params} {ACP : Type}
    {acp₀ : ACP} {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail hAY hp ih =>
    have ht := hstep _ _ hp.1 hp.2.1 hp.2.2
    have h₁ := (C.entry_eq_of_anc hstep hAY).1
    have h₂ := (C.entry_eq_of_anc hstep (.single hp)).1
    have hj := selected_step_J_of_h E ht
      (by simp only [C.view_stateAt]; omega)
    rw [C.view_stateAt, C.view_stateAt] at hj
    exact ⟨hj.1.trans (ih (by omega)).1, hj.2.trans (ih (by omega)).2⟩

/-- Primitive held-entry geometry supplies the complete selected entry witness. -/
theorem FGStoreExecution.entry_J_hj {P : Goldilocks.Params} {ACP : Type}
    {acp₀ : ACP} {st : Store P ACP} {ι : Type} {K : QuorumFamily ι P.n}
    {E : FGExecution P.fg K} (C : FGStoreExecution E acp₀ st)
    (hstep : ∀ Y Z, Y ∈ st.tree → Z ∈ st.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hentry : ∀ W ∈ st.tree, ∃ T ∈ st.tree,
      T.root = (st.σ W.root).Th ∧ st.Anc T W ∧
      (st.σ T.root).h = (st.σ W.root).h ∧ (st.σ T.root).Th = (st.σ W.root).Th)
    {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ T ∈ st.tree, T.root = (st.σ W.root).Th ∧ st.Anc T W ∧
      (st.σ T.root).h = (st.σ W.root).h ∧ (st.σ T.root).Th = (st.σ W.root).Th ∧
      (st.σ T.root).J = (st.σ W.root).J ∧ (st.σ T.root).hj = (st.σ W.root).hj := by
  obtain ⟨T, hT, hr, ha, hh, ht⟩ := hentry W hW
  obtain ⟨hJ, hj⟩ := C.J_hj_eq_of_anc hstep ha hh.symm
  exact ⟨T, hT, hr, ha, hh, ht, hJ.symm, hj.symm⟩

/-- One accepted block that keeps the height keeps `J` and `h_j`. -/
private theorem step_J_of_h {gp : FG.FGParams} {σ σ' : FG.ChainState gp.n}
    {B : FG.FGBlock gp.n} (h : gp.stateTransition σ B = some σ') (hh : σ'.h = σ.h) :
    σ'.J = σ.J ∧ σ'.hj = σ.hj := by
  obtain ⟨-, rfl⟩ := gp.stateTransition_eq_some.1 h
  obtain ⟨f, p, t, he⟩ := FG.ChainState.foldl_processAtt_eq { σ with s := B.slot } B.atts
  rw [he] at hh ⊢
  dsimp only at hh ⊢
  obtain ⟨F, hF, σ₁, rfl, -, hcase⟩ := gp.heightEvents_cases
    { σ with s := B.slot, L := B.root, fin := f, prog := p, target := t }
  rcases hcase with ⟨-, he'⟩ | ⟨-, -, he'⟩ | ⟨-, -, he'⟩ <;> rw [he'] at hh ⊢
  · simp [FG.ChainState.advance] at hh
  · simp [FG.ChainState.advance] at hh
  · exact ⟨rfl, rfl⟩

/-- **Along ancestry at one height, `J` and `h_j` stay.** -/
theorem J_hj_eq_of_anc {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {A W : NodeBlock P ACP} (h : st.Anc A W)
    (hh : (st.σ W.root).h = (st.σ A.root).h) :
    (st.σ W.root).J = (st.σ A.root).J ∧ (st.σ W.root).hj = (st.σ A.root).hj := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail hAY hYW ih =>
    obtain ⟨-, -, -, ht⟩ := hr.step_σ hYW.2.1 hYW.2.2
    have h₁ := h_le_of_store_anc hr hAY
    rcases stateTransition_bits ht with ⟨hh', -⟩ | ⟨hh', -⟩
    · obtain ⟨hJ, hj⟩ := step_J_of_h ht hh'
      rw [hJ, hj]
      exact ih (by omega)
    · omega

/-- **The entry block of a held block** has its height, entry, `J` and `h_j`. -/
theorem entry_J_hj {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st : Store P ACP}
    (hr : st.Reachable acp₀) {W : NodeBlock P ACP} (hW : W ∈ st.tree) :
    ∃ E ∈ st.tree, E.root = (st.σ W.root).Th ∧ st.Anc E W ∧
      (st.σ E.root).h = (st.σ W.root).h ∧ (st.σ E.root).Th = (st.σ W.root).Th ∧
      (st.σ E.root).J = (st.σ W.root).J ∧ (st.σ E.root).hj = (st.σ W.root).hj := by
  obtain ⟨⟨E, hE, hEr, hEW, hEh, hET⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hr _ hW
  obtain ⟨hJ, hj⟩ := J_hj_eq_of_anc hr hEW hEh.symm
  exact ⟨E, hE, hEr, hEW, hEh, hET, hJ.symm, hj.symm⟩

end Consensus.ProtocolBlocks

end

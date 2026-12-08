module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Targets
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.History
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape

variable {sp : AC.ACParams} {st : Goldilocks.Store sp.toParams (AC.Payload sp.n)}
  {acp₀ : AC.Payload sp.n}
  (hc : Coherent st.tree) (hg : sp.toParams.genesisBlock acp₀ ∈ st.tree)
  (ha : ∀ B ∈ st.tree, st.Anc (sp.toParams.genesisBlock acp₀) B)

include hc ha in
/-- Genesis ancestry identifies the actual lookup parent, without a key invariant. -/
private theorem chainTo_fuel {B : Blk sp} (hB : B ∈ st.tree)
    {f k : Nat} (hf : B.slot < f) (hk : B.slot < k) :
    chainTo st.blocks f B = chainTo st.blocks k B := by
  induction f generalizing B k with
  | zero => omega
  | succ f ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [chainTo_succ_eq]
      split_ifs with hgen
      · rfl
      · obtain he | ⟨P, _, e⟩ :=
          (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
        · exact (hgen (congrArg Block.root he)).elim
        · have hp : B.parent.bind st.blocks = some P := by
            rw [e.2.2, Option.bind_some]; exact e.1
          rw [hp]
          have hlt := hc.2 P e.1 B hB e.2.2
          exact congrArg (· ++ [headerOf sp B]) (ih e.1 (by omega) (by omega))

include hc hg ha in
/-- Ancestry gives prefix inclusion for a genesis-rooted coherent held tree. -/
theorem chainTo_prefix {B C : Blk sp} (h : st.Anc B C) :
    (chainTo st.blocks (B.slot + 1) B).IsPrefix
      (chainTo st.blocks (C.slot + 1) C) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @tail P C h e ih =>
    have hCg : C.root ≠ sp.genesisRoot := by
      intro he
      have hEq := hc.1 e.2.1 hg he
      have hlt := hc.2 P e.1 C e.2.1 e.2.2
      rw [hEq] at hlt
      change P.slot < 0 at hlt
      omega
    have hlt := hc.2 P e.1 C e.2.1 e.2.2
    have hp : C.parent.bind st.blocks = some P := by
      rw [e.2.2, Option.bind_some]; exact e.1
    conv_rhs => rw [chainTo_succ_eq, ite_eq_right hCg, hp]
    dsimp only
    rw [chainTo_fuel hc ha e.1 hlt (Nat.lt_succ_self _)]
    exact ih.trans (List.prefix_append _ _)

include ha in
/-- Extending the held tree preserves the parent walk of every block already held. -/
theorem chainTo_mono {st' : Goldilocks.Store sp.toParams (AC.Payload sp.n)}
    (hsub : st.tree ⊆ st'.tree) {B : Blk sp} (hB : B ∈ st.tree) (fuel : Nat) :
    chainTo st.blocks fuel B = chainTo st'.blocks fuel B := by
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
    simp only [chainTo_succ_eq]
    split_ifs with hgen
    · rfl
    · obtain he | ⟨P, _, e⟩ :=
        (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
      · exact (hgen (congrArg Block.root he)).elim
      · have hp : B.parent.bind st.blocks = some P := by
          rw [e.2.2, Option.bind_some]; exact e.1
        have hp' : B.parent.bind st'.blocks = some P := by
          rw [e.2.2, Option.bind_some]; exact hsub e.1
        simp only [hp, hp']
        rw [ih e.1]

omit hc hg ha in
/-- Two genesis-rooted held trees inside one coherent universe walk the same parent
chain from every block they share. -/
theorem chainTo_congr {st' : Goldilocks.Store sp.toParams (AC.Payload sp.n)}
    {acp₀' : AC.Payload sp.n} {U : Set (Blk sp)} (hU : Coherent U)
    (hsub : st.tree ⊆ U) (hsub' : st'.tree ⊆ U)
    (ha : ∀ B ∈ st.tree, st.Anc (sp.toParams.genesisBlock acp₀) B)
    (ha' : ∀ B ∈ st'.tree, st'.Anc (sp.toParams.genesisBlock acp₀') B)
    {B : Blk sp} (hB : B ∈ st.tree) (hB' : B ∈ st'.tree) (fuel : Nat) :
    chainTo st.blocks fuel B = chainTo st'.blocks fuel B := by
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
    simp only [chainTo_succ_eq]
    split_ifs with hgen
    · rfl
    · obtain he | ⟨P, _, e⟩ :=
        (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
      · exact (hgen (congrArg Block.root he)).elim
      obtain he' | ⟨P', _, e'⟩ :=
        (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha' B hB')
      · exact (hgen (congrArg Block.root he')).elim
      have hPP : P = P' := hU.1 (hsub e.1) (hsub' e'.1)
        (Option.some.inj (e.2.2.symm.trans e'.2.2))
      subst hPP
      have hp : B.parent.bind st.blocks = some P := by
        rw [e.2.2, Option.bind_some]; exact e.1
      have hp' : B.parent.bind st'.blocks = some P := by
        rw [e'.2.2, Option.bind_some]; exact e'.1
      simp only [hp, hp']
      rw [ih e.1 e'.1]

omit hc hg ha in
/-- Dynasty reads are nested already from local reachability and the AC frame law. -/
theorem engine_nested {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (Shape.compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :
    (Shape.chainTrace rho).Nested .finalized .confirmed := by
  intro v i _ _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hr := engine_reachable S epochOf rho hn v i
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, hc, hg, ha, _, _, _, _, _, _, _, _, hframe, _⟩ := hs
  have hC := (AC.acConfirmed_lower hframe
    (stateAt S epochOf rho hn v i).envelope.node.ac
    (stateAt S epochOf rho hn v i).envelope.now).1
  rw [read_eq_out S epochOf rho hn, read_eq_out S epochOf rho hn]
  simp only [outOf]
  exact chainTo_prefix hc hg ha hC.2

omit hc hg ha in
/-- Every dynasty block step preserves the already finalized header prefix. -/
theorem block_final_prefix {R : Registry sp.n}
    {st st' : Store sp.toParams (AC.Payload sp.n) R} {B : Blk sp}
    (hr : Store.Reachable AsChainShape.encodeAC acp₀ st)
    (hb : Store.onBlock AsChainShape.encodeAC st B = some st') :
    (chainTo st.blocks (st.F.slot + 1) st.F).IsPrefix
      (chainTo st'.blocks (st'.F.slot + 1) st'.F) := by
  have hs := store_local _ _ _ _ _ _ hr
  obtain ⟨_, _, _, ha, _, hF, _, _, _, _, _, _, _, hstep, _⟩ := hs
  obtain ⟨htree, hframe⟩ := hstep B st' hb
  have hsub : st.toStore.tree ⊆ st'.toStore.tree := by
    rw [htree]
    exact Set.subset_insert _ _
  have hr' := hr.tail (Or.inl ⟨B, hb⟩)
  obtain ⟨_, hc', hg', ha', _⟩ := store_local _ _ _ _ _ _ hr'
  rw [chainTo_mono ha hsub hF]
  apply chainTo_prefix hc' hg' ha'
  exact hframe.F_anc_F'.mono (by
    intro X hX
    rw [htree]
    exact hX.imp id (fun h => h.1))

omit hc hg ha in
/-- Finalized chains extend between all engine cuts, independently of fault or clock laws. -/
theorem engine_final_monotone {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (Shape.compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :
    (Shape.chainTrace rho).Monotone .finalized 0 := by
  intro v i j _ hij _ _ _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let sp := S.params (Model.pubOf E) hn
  let acp₀ := (goldilocksNode sp).genesisPayload
  let first := (stateAt S epochOf rho hn v i).fg
  let Q := fun st : Store sp.toParams (AC.Payload sp.n) (canonicalRegistry sp.n epochOf) =>
    Store.Reachable AsChainShape.encodeAC acp₀ st ∧
      (chainTo first.blocks (first.F.slot + 1) first.F).IsPrefix
        (chainTo st.blocks (st.F.slot + 1) st.F)
  have hinit : Q first := ⟨engine_reachable S epochOf rho hn v i, ⟨[], by simp⟩⟩
  have hb : ∀ st st' B, Q st →
      Store.onBlock AsChainShape.encodeAC st B = some st' → Q st' := by
    intro st st' B h he
    exact ⟨h.1.tail (Or.inl ⟨B, he⟩), h.2.trans (block_final_prefix h.1 he)⟩
  have hat : ∀ st a, Q st → Q {st with toStore := st.toStore.onAttestation a} := by
    intro st a h
    refine ⟨h.1.tail (Or.inr ⟨a, rfl⟩), ?_⟩
    unfold Goldilocks.Store.onAttestation
    split <;> exact h.2
  have hlast := cuts_keep S epochOf rho hn Q hb hat v hij hinit
  rw [read_eq_out S epochOf rho hn, read_eq_out S epochOf rho hn]
  exact hlast.2

end Consensus.Goldilocks.Dynasty.Simulation

end

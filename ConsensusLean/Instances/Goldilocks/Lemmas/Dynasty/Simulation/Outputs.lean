module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Chains
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.View
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Authentication
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Requirements

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Goldilocks.AsChainShape Blocks Shape

variable {sp : AC.ACParams} {st : Goldilocks.Store sp.toParams (AC.Payload sp.n)}
  {acp₀ : AC.Payload sp.n}

/-- A coherent genesis-rooted held tree emits linked, increasing parent walks. -/
theorem chainTo_append_valid (hc : Coherent st.tree)
    (hg : sp.toParams.genesisBlock acp₀ ∈ st.tree)
    (ha : ∀ B ∈ st.tree, st.Anc (sp.toParams.genesisBlock acp₀) B)
    (hash : Header Info → Nat)
    (hhash : ∀ X ∈ st.tree, X.root ≠ sp.genesisRoot →
      parentRef sp.genesisRoot (some X.root) = .digest (hash (headerOf sp X)))
    {B : Blk sp} (hB : B ∈ st.tree) {fuel : Nat} (hf : B.slot < fuel)
    (tail : Chain Info)
    (hl : Chain.LinkedFrom hash (parentRef sp.genesisRoot (some B.root)) tail)
    (hp : Chain.PosFrom B.slot tail) :
    Chain.Linked hash (chainTo st.blocks fuel B ++ tail) ∧
      Chain.PosIncreasing (chainTo st.blocks fuel B ++ tail) := by
  induction fuel generalizing B tail with
  | zero => omega
  | succ fuel ih =>
    by_cases hgen : B.root = sp.genesisRoot
    · have he := hc.1 hB hg hgen
      have hslot : B.slot = 0 := congrArg Block.slot he
      simpa [chainTo_succ_eq, hgen, parentRef_eq, Chain.Linked,
        Chain.PosIncreasing, hslot] using And.intro hl hp
    · obtain he | ⟨P, _, e⟩ :=
        (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
      · exact (hgen (congrArg Block.root he)).elim
      have hlt := hc.2 P e.1 B hB e.2.2
      have hpar : B.parent.bind st.blocks = some P := by
        rw [e.2.2, Option.bind_some]; exact e.1
      have hl' : Chain.LinkedFrom hash (parentRef sp.genesisRoot (some P.root))
          (headerOf sp B :: tail) := by
        refine ⟨?_, ?_⟩
        · change parentRef sp.genesisRoot B.parent = _
          rw [e.2.2]
        · rwa [hhash B hB hgen] at hl
      have hp' : Chain.PosFrom P.slot (headerOf sp B :: tail) := ⟨hlt, hp⟩
      simpa only [chainTo_succ_eq, ite_eq_right hgen, hpar, List.append_assoc,
        List.singleton_append] using ih e.1 (by omega) (headerOf sp B :: tail) hl' hp'

/-- Every header emitted by a held tip comes from a non-genesis held block. -/
theorem mem_chainTo
    (ha : ∀ B ∈ st.tree, st.Anc (sp.toParams.genesisBlock acp₀) B)
    {B : Blk sp} (hB : B ∈ st.tree) {fuel : Nat} {h : Header Info}
    (hh : h ∈ chainTo st.blocks fuel B) :
    ∃ X ∈ st.tree, X.root ≠ sp.genesisRoot ∧ h = headerOf sp X := by
  induction fuel generalizing B with
  | zero => simp [chainTo_zero_eq] at hh
  | succ fuel ih =>
    rw [chainTo_succ_eq] at hh
    split_ifs at hh with hg
    · simp at hh
    · rcases List.mem_append.mp hh with hh | hh
      · obtain he | ⟨P, _, e⟩ :=
          (Relation.ReflTransGen.cases_tail_iff _ _ _).1 (ha B hB)
        · exact (hg (congrArg Block.root he)).elim
        · have hp : B.parent.bind st.blocks = some P := by
            rw [e.2.2, Option.bind_some]; exact e.1
          rw [hp] at hh
          exact ih e.1 hh
      · exact ⟨B, hB, hg, List.mem_singleton.mp hh⟩

omit sp st acp₀ in
/-- Every actual dynasty read has linkage, increasing positions and proposal provenance. -/
theorem engine_output_valid {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
    (S : Setup) (epochOf : Nat → Nat)
    (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
    (g : Out) :
    Shape.OutputValid rho g := by
  intro v i _ _
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hr := engine_reachable S epochOf rho hn v i
  obtain ⟨_, hc, hg, ha, _, hF, _, _, _, _, _, _, hframe, _⟩ :=
    store_local _ _ _ _ _ _ hr
  have hvalid : ∀ B ∈ (stateAt S epochOf rho hn v i).fg.tree,
      Chain.Linked rho.hash (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) ∧
      Chain.PosIncreasing (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) ∧
      Chain.Provenant (rho.ViewIdx v i) ProposalRole
        (chainTo (stateAt S epochOf rho hn v i).fg.blocks (B.slot + 1) B) := by
    intro B hB
    have hhash : ∀ X ∈ (stateAt S epochOf rho hn v i).fg.tree,
        X.root ≠ (S.params (Model.pubOf E) hn).genesisRoot →
        parentRef (S.params (Model.pubOf E) hn).genesisRoot (some X.root) =
          .digest (rho.hash (headerOf (S.params (Model.pubOf E) hn) X)) := by
      intro X hX hgen
      have he := (held_root_auth S epochOf rho hn v i hX hgen).1
      simp only [parentRef_eq, he, Goldilocks.Simulation.rawRoot_taggedRoot,
        Goldilocks.Simulation.taggedRoot_ne, ite_false]
    have hs := chainTo_append_valid hc hg ha rho.hash hhash hB
      (Nat.lt_succ_self _) [] trivial trivial
    simp only [List.append_nil] at hs
    refine ⟨hs.1, hs.2, ?_⟩
    intro h hh
    obtain ⟨X, hX, hgen, rfl⟩ := mem_chainTo ha hB hh
    exact ⟨X.proposer, .proposer X.slot, _, rfl, held_in_view_at S epochOf rho hn v i hX hgen⟩
  rw [read_eq_out S epochOf rho hn]
  cases g with
  | finalized => exact hvalid _ hF
  | confirmed =>
    exact hvalid _ (AC.acConfirmed_lower hframe
      (stateAt S epochOf rho hn v i).envelope.node.ac
      (stateAt S epochOf rho hn v i).envelope.now).1.1

end Consensus.Goldilocks.Dynasty.Simulation

end

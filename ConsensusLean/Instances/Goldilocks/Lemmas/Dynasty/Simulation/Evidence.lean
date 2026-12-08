module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Coherence
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Shape

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Carried attestations of every actual held block are in the reader's view.
Genesis carries no attestations; the other blocks have native publication provenance. -/
theorem held_att_in_view_at (v : V) (i : Nat) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) :
    attObj a ∈ rho.ViewIdx v i := by
  by_cases hg : B.root = (S.params (pubOf E) hn).genesisRoot
  · have he := held_genesis_eq S epochOf rho hn v i hB hg
    rw [he] at ha
    cases ha
  · have hb := held_in_view_at S epochOf rho hn v i hB hg
    obtain ⟨j, o, hj, ho, hc⟩ := rho.mem_viewIdx_iff.mp hb
    refine rho.mem_viewIdx_iff.mpr ⟨j, o, hj, ho, hc.trans (.step ?_ (.refl _))⟩
    change attObj a ∈ payloadObjs B.fgPayload B.acPayload
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

omit [DecidableEq V] in
/-- Slashable pairs in actual engine views convict at least their distinct signer keys. -/
theorem convicted_count
    {A : Set
        (Model.protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (W : Finset (Fin (Fintype.card V)))
    (hw : ∀ k ∈ W, ∃ a b : FG.Att (Fintype.card V),
      attObj a ∈ A ∧ attObj b ∈ A ∧ a.val = k ∧ FG.slashable a b) :
    W.card ≤ (convicted rho.Slashable A).card := by
  classical
  have hsub : W.image rho.key ⊆ convicted rho.Slashable A := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, b, ha, hb, hak, hab⟩ := hw k hk
    have hbk : b.val = k := hab.1.symm.trans hak
    simp only [convicted, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨attObj a, ha, attObj b, hb, ?_, ?_, ?_⟩
    · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth, hak]
    · simp [Model.Run.signerOf, attObj, Model.Obj.signer?, Model.Obj.auth, hbk]
    · exact (Goldilocks.Simulation.conflictsIff_iff.mp
        Goldilocks.Simulation.conflicts_iff S.vote _ _ _).mpr
        ⟨a, b, rfl, rfl, hab⟩
  simpa only [Finset.card_image_of_injective W rho.key.injective] using
    Finset.card_le_card hsub

/-- Any held block list exposes its carried attestation evidence in the actual reader view. -/
theorem held_chain_att_evidence (v : V) (i : Nat)
    (c : List (Blk (S.params (pubOf E) hn)))
    (hc : ∀ B ∈ c, B ∈ (stateAt S epochOf rho hn v i).fg.tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ c.flatMap Block.fgPayload) :
    attObj a ∈ rho.ViewIdx v i := by
  obtain ⟨B, hB, ha⟩ := List.mem_flatMap.mp ha
  exact held_att_in_view_at S epochOf rho hn v i (hc B hB) ha

end Consensus.Goldilocks.Dynasty.Simulation

end

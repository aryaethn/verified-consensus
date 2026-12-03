module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # The honest blocks of an ePBS run are coherent

Every block a node holds while honest is genesis or a wire proposal of the run
(`honest_block_prov`): the node's final tree contains it, and the provenance invariant ties it to
a seen item object, a part of a communicated object. Without an observed hash collision, wire
proposals are determined by their roots (`Family.wire_proposal_unique`), so roots are injective
on the honest blocks; slots increase along their parent edges because each tree is coherent. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
  (r : (epbsSystem ep V).Run) (hn : 0 < (pubOf r.1).n)

/-- A block of a node's final tree is genesis or a wire proposal of the run. -/
theorem final_block_prov {v : V} {B : Beacon (Fintype.card V)}
    (hB : B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree) :
    B = (sp ep r.1 hn).toParams.genesisBlock (epbsAC (sp ep r.1 hn)).genesisPayload ∨
      WireProposal ep r B := by
  have hv : r.2.key (r.2.ownKey v) = v := r.2.key.apply_symm_apply v
  rw [← hv] at hB
  rcases ((treeFrom_stateBefore r.2 (hn' := hn) r.2.events.length
      (r.2.key (r.2.ownKey v))).prov hB).cases with h | ⟨o, ho, i, hm, ha, hb⟩
  · exact Or.inl h
  · obtain ⟨w, τ, outer, hc, hp⟩ :=
      seen_communicated r (r.2.key (r.2.ownKey v)) r.2.events.length ho
    exact Or.inr ⟨w, τ, outer, hc, o, hp, i, hm, ha, hb⟩

/-- Roots are injective on the blocks of the nodes' final trees. -/
theorem final_root_injOn (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Set.InjOn Block.root
      {B : Beacon (Fintype.card V) |
        ∃ v, B ∈ (r.2.stateBefore r.2.events.length v).st.node.fg.tree} := by
  intro B ⟨v, hB⟩ C ⟨w, hC⟩ he
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hg : ∀ (X : Beacon (Fintype.card V)), WireProposal ep r X →
      X.root ≠ ep.genesisRoot := by
    rintro X ⟨-, -, -, -, -, -, i, -, -, hX⟩
    rw [hX]
    change Wire.taggedRoot ep.genesisRoot (r.2.hash i) ≠ ep.genesisRoot
    unfold Wire.taggedRoot
    split_ifs <;> omega
  rcases final_block_prov r hn hB with hB' | hB' <;>
    rcases final_block_prov r hn hC with hC' | hC'
  · rw [hB', hC']
  · exact absurd (he.symm.trans (by rw [hB']; rfl)) (hg C hC')
  · exact absurd (he.trans (by rw [hC']; rfl)) (hg B hB')
  · exact wire_proposal_unique r hv hnc hB' hC' he

/-- A block of the honest trees is genesis or a wire proposal of the run. -/
theorem honest_block_prov {B : Beacon (Fintype.card V)}
    (hB : B ∈ (runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) :
    B = (sp ep r.1 hn).toParams.genesisBlock (epbsAC (sp ep r.1 hn)).genesisPayload ∨
      WireProposal ep r B := by
  obtain ⟨y, i, t, -, -, -, hB⟩ := hB
  have hB' : B ∈ ((runTrace r.2 hn).projFG.store y i).tree := by
    change B ∈ ((runTrace r.2 hn).projFG.state y i).1.tree
    rw [projFG_state r.2 hn y i]
    exact hB
  exact final_block_prov r hn (fg_tree_final r.2 hn y i hB')

/-- **Coherence.** Roots are injective on the honest blocks, and slots increase along their
parent edges. -/
theorem fg_coherent (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Coherent ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) := by
  have hroot : Set.InjOn Block.root ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) := by
    refine (final_root_injOn r hv hnc).mono fun B hB => ?_
    obtain ⟨y, i, t, -, -, -, hB⟩ := hB
    have hB' : B ∈ ((runTrace r.2 hn).projFG.store y i).tree := by
      change B ∈ ((runTrace r.2 hn).projFG.state y i).1.tree
      rw [projFG_state r.2 hn y i]
      exact hB
    exact ⟨_, fg_tree_final r.2 hn y i hB'⟩
  refine ⟨hroot, fun B hB C hC hp => ?_⟩
  obtain ⟨y, i, t, ht, hk, hy, hCt⟩ := hC
  have hS : C ∈ ((runTrace r.2 hn).projFG.store y i).tree := by
    change C ∈ ((runTrace r.2 hn).projFG.state y i).1.tree
    rw [projFG_state r.2 hn y i]
    exact hCt
  obtain ⟨-, hcoh, -, hanc⟩ := Store.accepted_tree _ _ _ _ (fg_reachable r.2 hn y i)
  rcases Relation.ReflTransGen.cases_tail (hanc C hS) with hG | ⟨X, -, hX, -, hXC⟩
  · rw [hG] at hp; cases hp
  · have hXr : X.root = B.root := Option.some.inj (hXC.symm.trans hp)
    have hXU : X ∈ (runTrace r.2 hn).HonestBlocksAt (honestAt r.2) := by
      refine ⟨y, i, t, ht, hk, hy, ?_⟩
      have h := congrArg Prod.fst (projFG_state r.2 hn y i)
      change X ∈ ((runTrace r.2 hn).projFG.state y i).1.tree at hX
      rw [h] at hX
      exact hX
    have hXB := hroot hXU hB hXr
    subst hXB
    exact hcoh.2 X hX C hS hXC

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end

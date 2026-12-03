module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.LocalRun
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
  have hF := fg_tree_final r.2 hn y i hB'
  rcases ((treeFrom_stateBefore r.2 (hn' := hn) r.2.events.length (r.2.key y)).prov hF).cases with
    h | ⟨o, ho, i, hm, ha, hb⟩
  · exact Or.inl h
  · obtain ⟨w, τ, outer, hc, hp⟩ := seen_communicated r (r.2.key y) r.2.events.length ho
    exact Or.inr ⟨w, τ, outer, hc, o, hp, i, hm, ha, hb⟩

/-- **Coherence.** Roots are injective on the honest blocks, and slots increase along their
parent edges. -/
theorem fg_coherent (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r) :
    Coherent ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) := by
  have hroot : Set.InjOn Block.root ((runTrace r.2 hn).HonestBlocksAt (honestAt r.2)) := by
    intro B hB C hC he
    have hg : ∀ (X : Beacon (Fintype.card V)), WireProposal ep r X →
        X.root ≠ ep.genesisRoot := by
      rintro X ⟨-, -, -, -, -, -, i, -, -, hX⟩
      rw [hX]
      change Wire.taggedRoot ep.genesisRoot (r.2.hash i) ≠ ep.genesisRoot
      unfold Wire.taggedRoot
      split_ifs <;> omega
    rcases honest_block_prov r hn hB with hB' | hB' <;>
      rcases honest_block_prov r hn hC with hC' | hC'
    · rw [hB', hC']
    · exact absurd (he.symm.trans (by rw [hB']; rfl)) (hg C hC')
    · exact absurd (he.trans (by rw [hC']; rfl)) (hg B hB')
    · exact wire_proposal_unique r hv hnc hB' hC' he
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

module
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Common.Tree
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined

/-! # Refined ancestry from the honest tree into a node's erased frame

A refined path of the honest tree between two nodes rooted in the erased frame of a reachable
store of honest blocks is a path of that frame (`runExtends_to_frame`): its blocks are ancestors
of the upper block, held by the store above its finalized block, and erasure keeps refined
edges. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {n : Nat}

/-- **Erasure keeps refined paths** in the erased frame. -/
theorem extends_erase_map {Φ : Frame n} {x y : Node} (h : Extends Φ x y) :
    Extends (eraseFrame Φ) x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    refine ih.tail ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · refine Or.inr ⟨hp, eraseBlock C, ⟨C, hC, rfl⟩, hCr, ?_⟩
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨h1, h2, h3⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Ancestry among coherent honest blocks down to a block of a reachable store of honest blocks
is store ancestry.** -/
theorem Store.anc_of_honest {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
    {T : Set (NodeBlock P ACP)} (hcoh : Goldilocks.Coherent T) {st : Goldilocks.Store P ACP}
    (hr : st.Reachable acp₀) (hsub : st.tree ⊆ T) {X Y : NodeBlock P ACP}
    (h : Goldilocks.Anc T X Y) (hY : Y ∈ st.tree) : st.Anc X Y := by
  induction h with
  | refl => exact .refl
  | tail _ hYC ih =>
    rcases ((Goldilocks.Store.accepted_tree _ _ _ _ hr).2.2.2 _ hY).cases_tail with
      hg | ⟨Z, -, hZ⟩
    · exact absurd hYC.2.2 (by rw [hg]; simp [Goldilocks.Params.genesisBlock])
    · obtain rfl : Z = _ :=
        hcoh.1 (hsub hZ.1) hYC.1 (Option.some.inj (hZ.2.2.symm.trans hYC.2.2))
      exact (ih hZ.1).tail hZ

/-- An ancestor of a held block is held. -/
theorem anc_mem_left {S : Set (Beacon n)} {X Y : Beacon n} (h : Goldilocks.Anc S X Y)
    (hY : Y ∈ S) : X ∈ S := by
  rcases h.cases_head with rfl | ⟨Z, hXZ, -⟩
  · exact hY
  · exact hXZ.1

/-- **A path of the honest tree between nodes rooted in a store's frame is a path of its erased
frame**, for a reachable store of honest blocks. -/
theorem runExtends_to_frame (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {L : Family.Local ep (Model.pubOf r.1)}
    {st : Goldilocks.Store (Family.params L).toParams (Header (Fintype.card V))}
    {acp₀ : Header (Fintype.card V)} (hr : st.Reachable acp₀) (hsub : st.tree ⊆ HonestBlocks r)
    {x y : Node} (hx : ∃ X ∈ st.toFrame.tree, X.root = x.root)
    (hy : ∃ Y ∈ st.toFrame.tree, Y.root = y.root) (h : RunExtends r x y) :
    Extends (eraseFrame st.toFrame) x y := by
  have hcoh : Goldilocks.Coherent (HonestBlocks r) := by
    obtain ⟨h1, h2⟩ := heldBlocks_coherent hv hnc
    exact ⟨h1.mono honestBlocks_subset_held,
      fun B hB C hC => h2 B (honestBlocks_subset_held hB) C (honestBlocks_subset_held hC)⟩
  obtain ⟨R, -, hΓ⟩ := runExtends_iff.mp h
  obtain ⟨X, ⟨hXs, hFX⟩, hXr⟩ := hx
  obtain ⟨Y, ⟨hYs, -⟩, hYr⟩ := hy
  refine extends_erase_map (extends_transport_between (Ψ := st.toFrame) ?_ hΓ)
  intro Z hZ i hxz hzy
  obtain ⟨C, hC, hCr, hZC⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hcoh.1 hZ hzy
  obtain rfl : C = Y := hcoh.1 hC (hsub hYs) (hCr.trans hYr.symm)
  have hZY : st.Anc Z C := Store.anc_of_honest hcoh hr hsub hZC hYs
  have hZs : Z ∈ st.tree := anc_mem_left hZY hYs
  have hxz' : Extends ⟨HonestBlocks r, R, ∅⟩ ⟨X.root, x.status⟩ ⟨Z.root, i⟩ := by
    rw [hXr]; exact hxz
  obtain ⟨D, hD, hDr, hXD⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, R, ∅⟩) hcoh.1
    (hsub hXs) hxz'
  obtain rfl : D = Z := hcoh.1 hD hZ hDr
  exact ⟨hZs, hFX.trans (Store.anc_of_honest hcoh hr hsub hXD hZs)⟩

end Consensus.EpbsGoldilocks

end

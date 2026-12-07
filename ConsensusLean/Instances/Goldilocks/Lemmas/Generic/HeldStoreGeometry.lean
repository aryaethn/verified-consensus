module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model

public section

/-! # Bounded honest held-store geometry

Primitive store invariants shared by selected healing and outage kernels.
No execution, quorum budget, candidate, protection or reader result is assumed.
-/

namespace Consensus.Goldilocks.Generic

/-- Store geometry at observations bounded by `horizon`. Prefix transport needs
honesty only at the terminal observation; cross-store equality bounds both cuts. -/
structure HeldStoreGeometry {P : Params} {A : NodeAC P}
    (horizon : Time) (tr : RunTrace A) (H : Time → Set (Fin P.n)) : Prop where
  height : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ B W : A.Blk, st.Anc B W →
      (st.σ B.root).h ≤ (st.σ W.root).h ∧
        ((st.σ W.root).h = (st.σ B.root).h → (st.σ W.root).Th = (st.σ B.root).Th)
  chain : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ B ∈ st.tree, 1 ≤ (st.σ B.root).h ∧ (st.σ B.root).hj < (st.σ B.root).h ∧
      ((st.σ B.root).hj = 0 → (st.σ B.root).J = P.genesisRoot) ∧
      ((st.σ B.root).hF = 0 → (st.σ B.root).F = P.genesisRoot)
  genesis : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    P.genesisBlock A.genesisPayload ∈ st.tree ∧
      (st.σ P.genesisRoot).h = 1 ∧ (st.σ P.genesisRoot).hj = 0 ∧
      (st.σ P.genesisRoot).hF = 0 ∧
      ∀ B ∈ st.tree, st.Anc (P.genesisBlock A.genesisPayload) B
  cache : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    st.F ∈ st.tree ∧ st.J ∈ st.tree ∧ st.Anc st.F st.J ∧
      (∃ B ∈ st.tree, (st.σ B.root).J = st.J.root ∧ (st.σ B.root).hj = st.hj) ∧
      (∀ B ∈ st.tree, (st.σ B.root).h ≤ st.hmax) ∧
      (∃ B ∈ st.tree, (st.σ B.root).h = st.hmax) ∧
      ∃ B ∈ st.tree, (st.σ B.root).F = st.F.root ∧ (st.σ B.root).hF ≤ st.hj
  hj_lt_hmax : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    (tr.state y i).fg.hj < (tr.state y i).fg.hmax
  J_self_entry : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    (st.J = P.genesisBlock A.genesisPayload ∧ st.hj = 0) ∨
      ((st.σ st.J.root).h = st.hj ∧ (st.σ st.J.root).Th = st.J.root)
  entry : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ B ∈ st.tree,
      (∃ E ∈ st.tree, E.root = (st.σ B.root).Th ∧ st.Anc E B ∧
        (st.σ E.root).h = (st.σ B.root).h ∧ (st.σ E.root).Th = (st.σ B.root).Th) ∧
      (∃ X ∈ st.tree, X.root = (st.σ B.root).F ∧ st.Anc X B) ∧
      (∃ X ∈ st.tree, X.root = (st.σ B.root).J ∧ st.Anc X B)
  entry_at_height : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ C ∈ st.tree, ∀ h, 1 ≤ h → h ≤ (st.σ C.root).h →
      ∃ B ∈ st.tree, st.Anc B C ∧ (st.σ B.root).h = h ∧ (st.σ B.root).Th = B.root
  lift_anc : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ B W : A.Blk, Anc (tr.HonestBlocksAt H) B W → W ∈ (tr.state y i).fg.tree →
      (tr.state y i).fg.Anc B W
  shared_state : ∀ y i t z k u,
    0 ≤ t → t ≤ horizon → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
    0 ≤ u → u ≤ horizon → (∀ q < k, tr.time q ≤ u) → z ∈ H u →
    ∀ B ∈ (tr.state y i).fg.tree, B ∈ (tr.state z k).fg.tree →
      (tr.state y i).fg.σ B.root = (tr.state z k).fg.σ B.root
  tree_mono : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ k ≤ i, (tr.state y k).fg.tree ⊆ (tr.state y i).fg.tree
  F_mono : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ k ≤ i, Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F (tr.state y i).fg.F
  frameOK : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    FrameOK (Node.frame (tr.state y i))
  pending_justified : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ W ∈ st.tree, ∀ p ∈ (st.σ W.root).pending,
      ∃ D ∈ st.tree, st.Anc D W ∧ (st.σ D.root).hj = p.1 ∧ (st.σ D.root).J = p.2
  hj_mono : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    ∀ k ≤ i, (tr.state y k).fg.hj ≤ (tr.state y i).fg.hj
  jmax : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ D ∈ st.tree, ∀ X ∈ st.tree,
      X.root = (st.σ D.root).J → st.Anc st.F X → (st.σ D.root).hj ≤ st.hj
  J_entry : ∀ y i t, 0 ≤ t → t ≤ horizon → (∀ k < i, tr.time k ≤ t) → y ∈ H t →
    let st := (tr.state y i).fg
    ∀ D ∈ st.tree, ∃ X ∈ st.tree, X.root = (st.σ D.root).J ∧ st.Anc X D ∧
      ((X = P.genesisBlock A.genesisPayload ∧ (st.σ D.root).hj = 0) ∨
        ((st.σ X.root).h = (st.σ D.root).hj ∧ (st.σ X.root).Th = X.root))

end Consensus.Goldilocks.Generic

end

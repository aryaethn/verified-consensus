module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun

/-! # The optimistic window: paths of the store above the finalized tip

A refined path of a node's store from a node whose beacon is above the finalized tip is a path of
the node's erased AC frame (`extends_erase_of_local`): every block on it descends from that
beacon. The window invariant of G4(b) conjunct 2 is stated on store paths, which survive the
store's growth, and read in the frame of each AC call through this lemma. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {p : Model.Public}

/-- **A store path above the finalized tip is a frame path.** -/
theorem extends_erase_of_local {L : Family.Local ep p}
    (hr : L.node.fg.Reachable (epbsAC (Family.params L)).genesisPayload) {x y : Node}
    (h : LocalExtends L x y) {X : Beacon p.n} (hX : X ∈ L.node.fg.tree) (hXr : X.root = x.root)
    (hFX : L.node.fg.Anc L.node.fg.F X) :
    Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y := by
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ L.node.fg hr).2.1
  suffices key : Extends (eraseFrame (Goldilocks.Node.frame L.node)) x y ∧
      ∃ Y ∈ L.node.fg.tree, Y.root = y.root ∧ L.node.fg.Anc L.node.fg.F Y from key.1
  rw [localExtends_iff] at h
  induction h with
  | refl => exact ⟨.refl, X, hX, hXr, hFX⟩
  | @tail z w _ he ih =>
    obtain ⟨hp, Y, hY, hYr, hFY⟩ := ih
    obtain ⟨B, hB, hBr, he⟩ := he
    obtain rfl : B = Y := hcoh.1 hB hY (hBr.trans hYr.symm)
    have hBΦ : eraseBlock B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
      ⟨B, ⟨hB, hFY⟩, rfl⟩
    rcases he with he | ⟨hst, C, hC, hCr, hb⟩
    · exact ⟨hp.tail ⟨eraseBlock B, hBΦ, hBr, Or.inl he⟩, B, hB, he.2.1.symm, hFY⟩
    · have hFC : L.node.fg.Anc L.node.fg.F C := hFY.tail ⟨hB, hC, hb.1⟩
      have hCΦ : eraseBlock C ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree :=
        ⟨C, ⟨hC, hFC⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨hp.tail ⟨eraseBlock B, hBΦ, hBr, Or.inr ⟨hst, eraseBlock C, hCΦ, hCr, h1, h2, h3⟩⟩,
        C, hC, hCr, hFC⟩

end Consensus.EpbsGoldilocks

end

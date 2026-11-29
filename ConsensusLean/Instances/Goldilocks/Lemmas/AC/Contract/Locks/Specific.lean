module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame.Specific

public section

/-! # Locks contract: the stock fallback to the finalized root -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type} {Φ : Frm sp.n FGP}

theorem viableAncestor_candidate {B : Blk sp.n FGP} (hΦ : FrameOK Φ) (hB : B ∈ Φ.tree) :
    Φ.AncestorCandidate (Φ.viableAncestor B) :=
  viableAncestor_candidate_of_forkRoot_mem hΦ (Frame.forkRoot_mem hΦ) hB

theorem liveLockBlock_ancestorCandidate (hΦ : FrameOK Φ) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) : Φ.AncestorCandidate B :=
  liveLockBlock_ancestorCandidate_of_forkRoot_mem hΦ (Frame.forkRoot_mem hΦ) hB

theorem anc_viableAncestor_of_ancestorCandidate (hΦ : FrameOK Φ) {B₀ B : Blk sp.n FGP}
    (hc : Φ.AncestorCandidate B₀) (hB : B ∈ Φ.tree) (h : Φ.Anc B₀ B) :
    Φ.Anc B₀ (Φ.viableAncestor B) :=
  anc_viableAncestor_of_ancestorCandidate_of_forkRoot_mem hΦ (Frame.forkRoot_mem hΦ) hc hB h

theorem getAnchor_mem_liveLockBlocks_union_finalized {sp : ACParams} {FGP : Type}
    {Φ : Frm sp.n FGP} (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t ∈ liveLockBlocks sp A.locks Φ t ∪ {Φ.F} := by
  rw [← Frame.forkRoot_eq_F Φ]
  exact getAnchor_mem_union A t

/-- The anchor is the deepest live lock block or finalised root, on a well-formed frame. -/
theorem getAnchor_eq_deepest_union (hΦ : FrameOK Φ) (A : ACState sp.n) (t : Time) :
    getAnchor sp A Φ t =
      (deepest Φ (liveLockBlocks sp A.locks Φ t ∪ {Φ.F})).getD Φ.F := by
  simpa only [Frame.forkRoot_eq_F] using
    getAnchor_eq_deepest_union_of_forkRoot_mem hΦ (Frame.forkRoot_mem hΦ) A t

/-- A live lock block is viable or at or below `F`. -/
theorem liveLockBlock_candidate {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {L : Set Lock} {t : Time}
    {B : Blk sp.n FGP} (hB : B ∈ liveLockBlocks sp L Φ t) :
    B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F := by
  rw [← Frame.forkRoot_eq_F Φ]
  exact (Frame.ancestorCandidate_iff.mp (liveLockBlock_ancestorCandidate hΦ hB)).symm

end Consensus.Goldilocks.AC

end

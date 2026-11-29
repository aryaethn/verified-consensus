module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame.Stable
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.Order

public section

/-! # Frame contract: the single-root rule -/

namespace Consensus.Goldilocks.Frame

theorem forkRoot_eq_F {n : Nat} {FGP ACP : Type} (Φ : Frame n FGP ACP) :
    Φ.forkRoot = Φ.F := by rfl

theorem forkRoot_mem {n : Nat} {FGP ACP : Type} {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) :
    Φ.forkRoot ∈ Φ.tree := by rw [forkRoot_eq_F]; exact hΦ.rooted.1

end Consensus.Goldilocks.Frame

namespace Consensus.Goldilocks.AC

variable {n : Nat} {FGP ACP : Type}

/-- `viableAncestor` returns the viable ancestor of a block of a well-formed frame. -/
theorem viableAncestor_spec {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) {B : Block n FGP ACP}
    (hB : B ∈ Φ.tree) :
    Φ.IsViableAncestor B (Φ.viableAncestor B) :=
  Frame.viableAncestor_spec_of_forkRoot_mem hΦ (Frame.forkRoot_mem hΦ) hB

/-- **G0.4 (frame), self.** A block of the tree that is viable or at or below `F` is its own
viable ancestor. -/
theorem viableAncestor_self {Φ : Frame n FGP ACP} (hΦ : FrameOK Φ) {B : Block n FGP ACP}
    (hB : B ∈ Φ.tree)
    (hc : B ∈ Φ.viableTree Φ.tree ∨ Φ.Anc B Φ.F) : Φ.viableAncestor B = B := by
  have hCand := hc.elim (fun h => Frame.ancestorCandidate_iff.mpr (Or.inr h))
    (Frame.ancestorCandidate_of_anc_finalized hΦ (Frame.forkRoot_mem hΦ))
  obtain ⟨hAB, -, hmax⟩ := Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB)
  exact Anc.antisymm hΦ.coherent hAB (hmax B .refl hCand)

end Consensus.Goldilocks.AC

end

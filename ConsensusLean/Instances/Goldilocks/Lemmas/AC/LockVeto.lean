module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Highest
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry

public section

namespace Consensus.Goldilocks.AC

/-- Compatible historical lock roots cannot veto a block in the current frame. -/
theorem no_veto_of_lock_roots_compatible {sp : ACParams} {FGP : Type}
    {U : Set (Blk sp.n FGP)} {Φ : Frm sp.n FGP} {locks : Set Lock} {t : Time}
    (hΦ : FrameOK Φ) (hU : Coherent U) (hsub : Φ.tree ⊆ U)
    {P : Blk sp.n FGP} (hPt : P ∈ Φ.tree)
    (hlocks : ∀ l ∈ locks, ∀ L ∈ U, L.root = l.block → Compatible U L P) :
    ¬ conflictsWithLock sp locks Φ t P := by
  have down : ∀ {X Y}, Anc U X Y → Compatible U Y P → Compatible U X P := by
    rintro X Y hXY (h | h)
    · exact Or.inl (hXY.trans h)
    · exact anc_total hU hXY h
  intro hconf
  obtain ⟨L, hLive, hconflict⟩ := exists_of_conflictsWithLock hconf
  obtain ⟨hLt, l', ⟨l, hl, B, hB, hBr, _, rfl⟩, hLr⟩ := hLive
  have hanc := anc_viableAncestor Φ B
  have hLva : L = Φ.viableAncestor B :=
    hΦ.coherent.1 hLt (mem_of_anc hanc hB) hLr.symm
  have hcomp := down (hLva ▸ hanc.mono hsub) (hlocks l hl B (hsub hB) hBr)
  apply hconflict
  rcases hcomp with h | h
  · exact Or.inr (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hLt h hPt)
  · exact Or.inl (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hsub hPt h hLt)

end Consensus.Goldilocks.AC

end

module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Events
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Update

public section

namespace Consensus.Goldilocks.AC

/-- The deepest unvetoed fast block extends any unvetoed fast ancestor
on the confirmation path. Only the actual AC update and its frame are used. -/
theorem fast_update_of_unvetoed {sp : ACParams} {FGP : Type}
    {tr : GTrace sp FGP} {U : Set (Blk sp.n FGP)}
    {y : Fin sp.n} {k s : Nat} {ell : ACLabel (goldilocksAC sp FGP)}
    (hPhi : (goldilocksAC sp FGP).FrameIn U ell.frame)
    (hu : UpdateAt tr y k s ell) {C P : Blk sp.n FGP}
    (hconf : getConfirmation sp (tr.state y k) ell.frame s = some C)
    (hPt : P ∈ ell.frame.tree) (hPg : P.root ≠ sp.genesisRoot) (hPC : ell.frame.Anc P C)
    (hnv : ¬ conflictsWithLock sp (tr.state y k).locks ell.frame (tr.time k) P)
    (hfast : FastTest sp (tr.state y k) ell.frame s P) :
    ∃ D CV, FastUpdateAt tr y k s D CV ∧ Anc U P D := by
  set S := {X | X ∈ confirmationPath sp ell.frame C ∧
    ¬ conflictsWithLock sp (tr.state y k).locks ell.frame (tr.time k) X ∧
    FastTest sp (tr.state y k) ell.frame s X}
  have hPS : P ∈ S := ⟨⟨hPt, hPg, hPC⟩, hnv, hfast⟩
  obtain ⟨D, hD⟩ := exists_deepest hPhi.1 (fun X hX => hX.1.1) ⟨P, hPS⟩
  have hDd := deepest_mem hD
  have hPD : ell.frame.Anc P D := anc_of_isDeepest hPhi.1 hDd hPS hPt
    (anc_total hPhi.1.coherent hPC hDd.1.1.2.2)
  exact ⟨D, _, ⟨ell, C, hu, hconf, hD, rfl⟩, hPD.mono hPhi.2⟩

end Consensus.Goldilocks.AC

end

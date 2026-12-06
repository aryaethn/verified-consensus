module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.FinalWindowDefs
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreExecution
import ConsensusLean.ProtocolBlocks.Lemmas.FinalWindow.WindowAnchorRoute

public section

/-! # Selected current-entry anchor steps at actual admission cuts -/

namespace Consensus.Goldilocks.Obligations.Growing

open AsChainShape Simulation

variable {sp : AC.ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Selected current-entry rows give an anchor step at the actual admission cuts.
Placement retains the whole row, including its non-timeout and finality fields;
progress membership alone would not justify the selected target test. -/
theorem anchorStep_of_or_crossed_atWith {ι : Type}
    {K : QuorumFamily ι sp.n} {E : FGExecution sp.toParams.fg K}
    {p : Fin sp.n} {kX : Nat} {A X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (C : ProtocolBlocks.FGStoreExecution E (goldilocksNode sp).genesisPayload
      (tr.state p (kX + 1)).fg)
    (hstep : ∀ Y Z, Y ∈ (tr.state p (kX + 1)).fg.tree →
      Z ∈ (tr.state p (kX + 1)).fg.tree → Z.parent = some Y.root →
      E.step (C.stateAt Y.root) (C.embed Z) = some (C.stateAt Z.root))
    (hp : p ∈ H (tr.time kX)) (hp' : p ∈ H (tr.time (kX + 1)))
    (hA : A ∈ (tr.state p kX).fg.tree)
    (hPr : Pr ∈ (tr.state p (kX + 1)).fg.tree)
    (hX : X ∈ (tr.state p (kX + 1)).fg.tree) (hpar : X.parent = some Pr.root)
    (hAPr : (tr.state p (kX + 1)).fg.Anc A Pr)
    (hgenPr : (tr.state p (kX + 1)).fg.Anc
      (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) Pr)
    (hAeq : (tr.state p kX).fg.σ A.root = (tr.state p (kX + 1)).fg.σ A.root)
    (hplaced : ∀ a, (∃ i < kX, tr.ProcessAttAt p i a) →
      a.h = ((tr.state p (kX + 1)).fg.σ Pr.root).h →
      a.T = ((tr.state p (kX + 1)).fg.σ Pr.root).Th →
      a ∈ X.fgPayload ∨ (tr.state p (kX + 1)).fg.OnChain Pr a)
    (hrows : ((tr.state p (kX + 1)).fg.σ Pr.root).h =
        ((tr.state p (kX + 1)).fg.σ A.root).h →
      ∃ S : Finset (Fin sp.n), (K.model (E.index (C.stateAt Pr.root))).Q S ∧
        ∀ v ∈ S, ∃ a : FG.Att sp.n, a.val = v ∧
          (∃ i < kX, tr.ProcessAttAt p i a) ∧
          a.h = ((tr.state p (kX + 1)).fg.σ Pr.root).h ∧
          a.T = ((tr.state p (kX + 1)).fg.σ Pr.root).Th ∧ a.timeout = false ∧
          (((tr.state p (kX + 1)).fg.σ Pr.root).previousHeightJustified →
            (((tr.state p (kX + 1)).fg.σ Pr.root).hj,
              ((tr.state p (kX + 1)).fg.σ Pr.root).J) ∈
                ((tr.state p (kX + 1)).fg.σ Pr.root).pending →
            a.fin = some (((tr.state p (kX + 1)).fg.σ Pr.root).hj,
              ((tr.state p (kX + 1)).fg.σ Pr.root).J))) :
    AnchorStepAt tr H A X := by
  apply anchorStepAt_iff.mpr
  refine ⟨p, kX, kX + 1, hp, hp', hA, hX, ?_⟩
  rw [hAeq]
  apply C.anchor_height_step_or_crossed hstep hPr hX hpar hAPr hgenPr
  intro hh
  obtain ⟨S, hS, hrow⟩ := hrows hh
  refine ⟨S, hS, ?_⟩
  intro v hv
  obtain ⟨a, hav, ha, hah, haT, hat, haf⟩ := hrow v hv
  exact ⟨a, hav, hah, haT, hat, haf, hplaced a ha hah haT⟩

end Consensus.Goldilocks.Obligations.Growing

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.ProposalStart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLock

public section

/-! # Proposal start support from local AC provenance

The run law supplies root support, proposal lock chronology and clean-source votes.
The remaining start-to-head argument uses only the AC run contract.
-/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

/-- Root support and clean lock-source support place the proposal start below a cast head. -/
theorem proposal_start_supported_of_sources
    {sp : ACParams} {proposer : Nat → Fin sp.n}
    {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    {U : Set (AC.Blk sp.n (List (FG.Att sp.n)))}
    (hac : AC.Growing.ACRun proposer tr.projAC H U ini) (hU : Coherent U)
    {a : Time} {p : Fin sp.n} {u i : Nat} (hpH : p ∈ H (tr.time i))
    (hR : drainTime sp a ≤ sp.ts u)
    {ellp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state p i) ellp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts u)
    (hPhi : FrameOK ellp.frame) (hPhiU : ellp.frame.tree ⊆ U)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {elly : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = u)
    (hPsi : FrameOK elly.frame) (hPsiU : elly.frame.tree ⊆ U)
    (hroot : Anc U ellp.frame.F
      (AC.getHead sp e.readPoint elly.frame (tr.time j)
        (elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
        (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1)))
    (hlabels : ∀ l ∈ (tr.projAC.state p i).locks, l.slot < u)
    (hsources : ∀ r < i, ∀ s D,
      ((∃ CV, AC.FastLockAt tr.projAC p r s D CV) ∨ AC.SlowLockAt tr.projAC p r s D) →
      cleanLabel sp a + sp.k + 2 ≤ s → s < u → AC.VoteExtends U e.msg D) :
    Anc U d.start
      (AC.getHead sp e.readPoint elly.frame (tr.time j)
        (elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
        (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1)) := by
  have hm := hac.localRun.time_mono
  have hr := hac.localRun.upTo (hac.localRun.time_nonneg i)
  have hrj := hac.localRun.upTo (hac.localRun.time_nonneg j)
  have hstate : (tr.projAC.upTo (tr.time i)).state p i = tr.projAC.state p i :=
    Trace.upTo_state tr.projAC p fun _ hq => hm hq.le
  have hhead := AC.getHead_mem hPsi
    (T := elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
    (fun _ h => AC.voteDomain_subset_tree h.1) e.readPoint (tr.time j)
    (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1)
  have hheadr := (AC.castAt_specU hrj.toU hy ((AC.upTo_castAt).mpr ⟨le_rfl, hcy⟩)).2.2.2
  rw [hes] at hheadr
  have extend : ∀ B, AC.VoteExtends U e.msg B →
      Anc U B (AC.getHead sp e.readPoint elly.frame (tr.time j)
        (elly.frame.viableTree (AC.voteDomain sp e.readPoint elly.frame u))
        (AC.mergedVoteView sp e.readPoint elly.frame u) ((u : Int) - 1)) := by
    rintro B ⟨W, hW, hWr, hBW⟩
    obtain rfl := hU.1 hW (hPsiU hhead) (hWr.trans hheadr)
    exact hBW
  rcases proposal_start_root_or_clean_lock hPhi
      (hstate ▸ AC.locksWF_stateU (hr := hr.toU) hac.vstart hpH i) hR hti hd
    with heq | ⟨l, hl, hlo, B, hB, hBr, hsB⟩
  · exact heq ▸ hroot
  obtain ⟨r, hri, D, horig, L, hLU, hLr, hLD⟩ :
      ∃ r < i, ∃ D,
        ((∃ CV, AC.FastLockAt tr.projAC p r l.slot D CV) ∨
          AC.SlowLockAt tr.projAC p r l.slot D) ∧
        ∃ L ∈ U, L.root = l.block ∧ Anc U L D := by
    cases hf : l.fast with
    | false =>
      obtain ⟨r, hri, D, hsl, hL⟩ := AC.slow_lock_provenance hr hac.vstart hpH i l
        (hstate ▸ hl) hf
      obtain ⟨ell, C, hu, hconf, hdeep⟩ := hsl
      have hs₀ := Trace.upTo_state tr.projAC p (fun _ hq => (hm hq.le).trans (hm hri.le))
      rw [hs₀] at hconf hdeep
      exact ⟨r, hri, D, Or.inr ⟨ell, C,
        ((AC.upTo_updateAt hm).mp hu).2, hconf, hdeep⟩, hL⟩
    | true =>
      obtain ⟨r, hri, D, CV, hfl, hL⟩ := AC.fast_lock_provenance hr hac.vstart hpH i l
        (hstate ▸ hl) hf
      exact ⟨r, hri, D, Or.inl ⟨CV, ((AC.upTo_fastLockAt hm).mp hfl).2⟩, hL⟩
  obtain rfl : L = B := hU.1 hLU (hPhiU hB) (hLr.trans hBr.symm)
  exact (Anc.mono hPhiU hsB).trans (hLD.trans (extend D
    (hsources r hri l.slot D horig hlo (hlabels l hl))))

end Consensus.Goldilocks.Healing.Growing

end

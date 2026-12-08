module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SelectedSources
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Trace.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection

public section

/-! # Strictly higher reports before a signature, from held-store geometry

Shared by the stock and native finality alternatives. A signature naming an honest block `E`
is preceded, at the same time, by its signer's report of a held block above `E`; a block `O`
strictly below `E` is strictly lower than that report in the signer's store, since `E` is
its own entry there. The selected source calls of a run follow from its cut law and its
signing sources, and its reports are the `ac_to_fg` calls of its AC projection. -/

namespace Consensus.Goldilocks.Generic

variable {sp : AC.ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {horizon : Time} {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {ownOrigin : Fin sp.n → Nat → AC.Blk sp.n (List (FG.Att sp.n)) → Prop}

/-- Selected execution reports are the actual available-chain source calls. -/
theorem reportAt_iff_toFGAtWith
    (hrun : Growing.GoldilocksRunWith law labels proposer dg H tr ini ownOrigin)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {R : AC.Blk sp.n (List (FG.Att sp.n))} :
    ReportAt tr y i R ↔ ∃ ℓ, AC.ToFGAt tr.projAC y i ℓ R := by
  have hr := hrun.upTo (hrun.time_nonneg i)
  have hs := Compose.projAC_stateWith hr.toLocalRun hy i
  rw [RunTrace.upTo_projAC, Trace.upTo_state tr.projAC y
    (fun _ hk => hrun.time_mono hk.le), Trace.upTo_state tr y
    (fun _ hk => hrun.time_mono hk.le)] at hs
  unfold ReportAt AC.ToFGAt
  rw [hs]
  refine exists_congr fun ℓ => ?_
  rw [Compose.projAC_callAt]
  rfl

/-- The cut law of a run and its signing sources give its selected source calls. -/
theorem selected_source_calls_of_signing
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (sources : ∀ d, 0 ≤ d → Compose.AttestSources (H d) (tr.upTo d)) :
    SelectedSourceCalls tr H horizon := by
  refine ⟨fun y i ell hy _ hc => (hrun.cutLaw y i _ hc hy).1, ?_⟩
  intro y k C att hy _ hc
  have hd := hrun.time_nonneg k
  have hs := (Trace.upTo_callAt tr).mpr ⟨le_rfl, hc⟩
  obtain ⟨i, hik, ell, hi, hcall, htime, hC, hfg⟩ :=
    Compose.attest_sourceWith (sources (tr.time k) hd) hy hs
  obtain ⟨hit, hi⟩ := (Trace.upTo_callAt tr).mp hi
  have before : ∀ q < i, tr.time q ≤ tr.time k :=
    fun q hq => (hrun.time_mono hq.le).trans hit
  have beforek : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hrun.time_mono hq.le
  rw [Trace.upTo_state tr y before] at hC
  rw [Trace.upTo_state tr y beforek, Trace.upTo_state tr y before] at hfg
  exact ⟨i, hik, ⟨ell, hi, hcall, hC⟩, htime, hfg⟩

/-- **A signature naming an honest block is preceded by a strictly higher report.** A
bounded honest signature whose target is the root of an honest block `E` is preceded, at the
same time, by its signer's report of a held block above `E`; every block strictly below `E`
is strictly lower than that report in the signer's store. -/
theorem selected_report_above_signed_target
    (G : HeldStoreGeometry horizon tr H) (S : SelectedSourceCalls tr H horizon)
    (hrun : Growing.LocalRunWith law labels proposer dg H (fun v => v.val) tr ini ownOrigin)
    (hU : Coherent (tr.HonestBlocksAt H))
    {z : Fin sp.n} {q : Nat} {att : FG.Att sp.n} (hz : z ∈ H (tr.time q))
    (hqh : tr.time q ≤ horizon) (hs : tr.SignAt z q att)
    {O E : AC.Blk sp.n (List (FG.Att sp.n))} (hE : E ∈ tr.HonestBlocksAt H)
    (haT : att.T = E.root) (hOE : Anc (tr.HonestBlocksAt H) O E) (hne : O ≠ E) :
    ∃ i, i < q ∧ tr.time i = tr.time q ∧ ∃ C, ReportAt tr z i C ∧
      C ∈ (tr.state z i).fg.tree ∧ Anc (tr.HonestBlocksAt H) O C ∧
      ((tr.state z i).fg.σ O.root).h < ((tr.state z i).fg.σ C.root).h := by
  obtain ⟨D, hc⟩ := hs
  obtain ⟨i, hiq, hrep, hti, B, hB, hBr, hBD, -, hBT⟩ :=
    selected_sign_from_report_of_geometry G S hrun hz hqh hc
  have hzi : z ∈ H (tr.time i) := hti ▸ hz
  have hih : tr.time i ≤ horizon := hti ▸ hqh
  have hi0 := hrun.time_nonneg i
  have hile : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => hrun.time_mono hk.le
  have hsub : (tr.state z i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun _ h => ⟨z, i, _, hi0, hile, hzi, h⟩
  obtain rfl : B = E := hU.1 (hsub hB) hE (hBr.trans haT)
  have hDt := selected_report_held_of_geometry G S hi0 hih hile hzi hrep
  have hOBs : (tr.state z i).fg.Anc O B := G.lift_anc z i _ hi0 hih hile hzi O B hOE hB
  have hOt : O ∈ (tr.state z i).fg.tree := (Anc.mem hOBs hne).1
  have hht := G.height z i _ hi0 hih hile hzi
  -- an equal height would make the entry `B` an ancestor of `O`
  have hlt : ((tr.state z i).fg.σ O.root).h < ((tr.state z i).fg.σ B.root).h := by
    refine lt_of_le_of_ne (hht O B hOBs).1 fun heq => hne ?_
    have hTh := (hht O B hOBs).2 heq.symm
    obtain ⟨⟨X, hX, hXr, hXO, -, -⟩, -⟩ := G.entry z i _ hi0 hih hile hzi O hOt
    obtain rfl : X = B := hU.1 (hsub hX) (hsub hB) (hXr.trans (hTh.symm.trans hBT))
    exact hOE.antisymm hU (hXO.mono hsub)
  exact ⟨i, hiq, hti, D, hrep, hDt, hOE.trans (hBD.mono hsub), hlt.trans_le (hht B D hBD).1⟩

end Consensus.Goldilocks.Generic

end

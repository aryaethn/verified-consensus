module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport

public section

/-! # Receiving witnesses from native store geometry

An earlier full-frame viable head supplies the receiving root witness. Together with
stored-lock persistence this discharges the witnesses used by vote classification.
-/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- Full-frame geometry supplies an earlier viable head and transports it to the vote. -/
theorem root_witness_of_earlier_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    {y : Fin sp.n} {a i : Nat} (hy : y ∈ H (tr.time i)) (hai : a ≤ i)
    (halo : lo ≤ tr.time a) (hihi : tr.time i ≤ hi)
    {ell₀ ell : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt y a ell₀)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hat : tr.time a < AC.freeze sp e.msg.slot)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot) :
    ∃ Q ∈ AC.voterBlockTree sp e.readPoint ell.frame e.msg.slot,
      Q ∈ ell.frame.viableHeads ∧ ell.frame.Anc ell.frame.F Q := by
  have hahi := (hrun.time_mono hai).trans hihi
  have hya := hrun.antitone (hrun.time_mono hai) hy
  have hfr := (hrun.cutLaw y a _ (Compose.projAC_callAt.mp ha) hya).1
  obtain ⟨hF, _, _, _, _, hmax, hcarrier⟩ := geometry.cache y a (tr.time a)
    (hrun.time_nonneg a) hahi (fun k hk => hrun.time_mono hk.le) hya
  have hj := geometry.hj_lt_hmax y a (tr.time a) (hrun.time_nonneg a) hahi
    (fun k hk => hrun.time_mono hk.le) hya
  obtain ⟨Q, _, hv, _⟩ := Growing.full_frame_viable_witness_atWith facts crossing hrun hinput
    hcoh hya (fun horizon hh => hahi.trans (hhorizon horizon hh))
    (hbudget y a hya halo hahi) hF hcarrier hj hmax
  rw [← hfr] at hv
  exact ⟨Q, root_witness_of_earlier_viable_call_atWith facts crossing hrun hac hinput
    hcoh hframe geometry hhorizon hbudget hy hai halo hihi ha hc hat hrs hv⟩

/-- Receiving root and old-lock witnesses follow from the window and stored history,
not from ancestry assumptions about the vote's selected head. -/
theorem PU.vote_head_classification_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {s₀ : Nat} {hi : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → sp.ts s₀ ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg (tr.time j))
    {y : Fin sp.n} {a i : Nat} (hy : y ∈ H (tr.time i)) (hai : a ≤ i)
    (halo : sp.ts s₀ ≤ tr.time a) (hihi : tr.time i ≤ hi)
    {ell₀ ell : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt y a ell₀)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hat : tr.time a < AC.freeze sp e.msg.slot)
    (hrs : ∀ r ≤ i, tr.projAC.RestartAt y r → tr.time r < AC.freeze sp e.msg.slot)
    (hwarm : s₀ + sp.k ≤ e.msg.slot) (hpos : 0 < e.msg.slot) :
    ∃ Hd ∈ ell.frame.tree, Hd.root = e.msg.head ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame e.msg.slot ∧
        Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time i) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = e.msg.slot ∧
        ∃ c ≤ i, ∃ D CV, y ∈ H (tr.time c) ∧
          AC.OptimisticLockAt tr.projAC y c e.msg.slot D CV ∧
          sp.ts e.msg.slot ≤ tr.time c ∧
          ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc (tr.HonestBlocksAt H) L D)) := by
  apply PU.vote_head_classification_withWitness_atWith hac hy hc hpos
  · exact root_witness_of_earlier_call_atWith facts crossing hrun hac hinput hcoh
      hframe geometry hhorizon hbudget hy hai halo hihi ha hc hat hrs
  · intro l hl hold L hL hLr hstrict
    exact live_old_lock_witness_of_window_atWith facts crossing hrun hac hinput hcoh
      hframe geometry hhorizon hbudget hy hc hihi hrs hwarm hpos hl hold hL hLr hstrict

end Consensus.Goldilocks.Healing

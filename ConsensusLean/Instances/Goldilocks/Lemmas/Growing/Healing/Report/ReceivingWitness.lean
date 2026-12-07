module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularSupport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.OptimisticWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.RegularTransfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.UnanimousStep
import ConsensusLean.Lemmas.Tactic.Linarith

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

private theorem early_viable_receiving_geometry
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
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
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    {w y : Fin sp.n} {a i : Nat} (hw : w ∈ H (tr.time a)) (hy : y ∈ H (tr.time i))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    {ellw ell : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ellw.frame.viableHeads)
    (hc : tr.projAC.CallAt y i ell) :
    Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
      (Q ∈ ell.frame.tree → Q ∈ ell.frame.viableHeads) := by
  have hfra := (hrun.cutLaw w a _ (Compose.projAC_callAt.mp ha) hw).1
  have hfri := (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc) hy).1
  have hQa : Q ∈ (tr.state w a).fg.tree := by
    have h := hv
    rw [hfra, Node.frame_eq, Store.toFrame_viableHeads] at h
    exact h.1
  have hwit := Growing.early_witness_viable_atWith hrun.time_mono hrun.time_nonneg
    hframe hw halo hahi hfra hv
  obtain ⟨hF, _, hFJ, _, _, _, hcarrier⟩ := geometry.cache y i (tr.time i)
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy
  have hj := geometry.hj_lt_hmax y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy
  have hroota := (geometry.genesis w a (tr.time a) (hrun.time_nonneg a) hahi
    (fun k hk => hrun.time_mono hk.le) hw).2.2.2.2
  have hheighta := fun B C hBC => (geometry.height w a (tr.time a)
    (hrun.time_nonneg a) hahi (fun k hk => hrun.time_mono hk.le) hw B C hBC).1
  have hFQ := hframe.finalized_below_descendant_atWith facts crossing hrun hinput hcoh
    hy hw (fun horizon hh => hihi.trans (hhorizon horizon hh))
    (fun horizon hh => hahi.trans (hhorizon horizon hh))
    (fun cfg S root k hcount => facts.live_mono cfg hi _
      (hbudget y i hy hilo hihi cfg S root k hcount) (max_le hihi hahi))
    (fun cfg S root k hcount => facts.live_mono cfg hi _
      (hbudget w a hw halo hahi cfg S root k hcount) (max_le hihi hahi))
    hilo hihi hF hFJ hj hcarrier hroota hheighta (fun _ => rfl) hwit hQa .refl
  have hFQ' : Anc (tr.HonestBlocksAt H) ell.frame.F Q := by
    simpa only [hfri, Node.frame_eq, Store.toFrame_F] using hFQ
  refine ⟨hFQ', fun hQt => ?_⟩
  have hQi : Q ∈ (tr.state y i).fg.tree := by
    rw [hfri, Node.frame_eq, Store.toFrame_tree] at hQt
    exact hQt.1
  have hshared := geometry.shared_state w a (tr.time a) y i (tr.time i)
    (hrun.time_nonneg a) hahi (fun k hk => hrun.time_mono hk.le) hw
    (hrun.time_nonneg i) hihi (fun k hk => hrun.time_mono hk.le) hy Q hQa hQi
  rw [hshared] at hwit
  have hvi : (tr.state y i).fg.IsViable Q := by
    rw [Store.isViable_iff, hframe.M_eq y i hy hilo hihi]
    rcases Nat.lt_or_ge ((tr.state y i).fg.σ Q.root).h M with hlt | hge
    · have he : ((tr.state y i).fg.σ Q.root).h = M - 1 := by omega
      refine Or.inr ⟨by omega, ?_⟩
      by_cases ht : isTop
      · right
        rw [hframe.root_eq y i hy hilo hihi ht]
        exact geometry.lift_anc y i (tr.time i) (hrun.time_nonneg i) hihi
          (fun k hk => hrun.time_mono hk.le) hy J Q (hwit.2 ht he) hQi
      · left
        have := mt (hframe.top_iff y i hy hilo hihi).1 ht
        have := hframe.M_eq y i hy hilo hihi
        omega
    · exact Or.inl hge
  rw [hfri, Node.frame_eq, Store.toFrame_viableHeads]
  exact ⟨hQi, geometry.lift_anc y i (tr.time i) (hrun.time_nonneg i) hihi
    (fun k hk => hrun.time_mono hk.le) hy _ _ hFQ hQi, hvi⟩

/-- An actual early viable head reaches an independently honest next-slot voter.
Selected crossing derives receiving finality before service supplies membership. -/
theorem viableHead_receives_atWith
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
    {lo hi g : Time} {M s : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s)
    {w y : Fin sp.n} {a i : Nat} (hw : w ∈ H (tr.time a)) (hy : y ∈ H (tr.time i))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    {ellw ell : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))} (hv : Q ∈ ellw.frame.viableHeads)
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ell e)
    (hs : e.msg.slot = s + 1) :
    Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) ell.frame.F Q ∧
      e.readPoint.blockStamp Q.root < AC.ETime.of (AC.freeze sp (s + 1)) := by
  obtain ⟨hFQ, hvi⟩ := early_viable_receiving_geometry facts crossing hrun hinput hcoh
    hframe geometry hhorizon hbudget hw hy halo hahi hilo hihi ha hv hc.1
  have hPhi := (AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a)).localRun hw
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)).1
  obtain ⟨hQt, hstamp⟩ := Growing.witness_stamp_atWith hac hsync hcatch hg hw hy ha hat
    (hPhi.viableHeads_subset hv) hc hs hFQ
  exact ⟨hvi hQt, hFQ, hstamp⟩

/-- An actual optimistic write and early viable call supply the first vote transfer.
Receiving viability, finality and stamps are derived, not propagation premises. -/
theorem Growing.optimistic_next_votes_of_early_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H) (hTK : AC.CommitteeTAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi g : Time} {M s : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s) (hlo : lo ≤ sp.ts (s + 1 : Nat))
    {X Q D : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c)) {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hXD : Anc (tr.HonestBlocksAt H) X D) (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    (hf : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      2 * (CK.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize ∧
        2 * (CK.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X := by
  apply Growing.optimistic_next_votes_of_windowWitness_atWith hac hPK hTK hsize
    hsync hcatch hg hx hopt hXD hXQ ?_ hf
  intro y i ell e hy hc hs hib
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hslot := (AC.castAt_specU hr.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  change e.msg.slot = sp.slot (tr.time i) at hslot
  have hti : sp.ts (s + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).mpr (by rw [← hslot, hs])
  exact viableHead_receives_atWith facts crossing hrun hac hinput hcoh hframe geometry
    hhorizon hbudget hsync hcatch hg hw hy halo hahi (hlo.trans hti) hib ha hat hv hc hs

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

/-- An actual regular write and early viable call supply the first vote transfer.
Synchrony is needed only through the finite receiving horizon. -/
theorem Growing.regular_next_votes_of_early_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H) (hTK : AC.CommitteeTAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi g : Time} {M s : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) a b tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s)
    (hslow : AC.gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    (hlo : lo ≤ sp.ts (s + 1 : Nat))
    {D Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D)
    (hchi : tr.time c ≤ hi) (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    (hf : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      AC.FaultBoundK CK s tr.projAC (H (tr.time i)) (tr.time i) ∧
        2 * (CK.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
  have hwriter : tr.time c = sp.ts s + 6 * sp.Δ := by
    rcases horigin with ⟨CV, ell, C, hu, _⟩ | ⟨ell, C, hu, _⟩
    · exact hu.2.2.1
    · exact hu.2.2.1
  have hsync0 := hsync g (sp.ts s + 2 * sp.Δ) le_rfl (by
    linarith [sp.toParams.hΔ])
  apply PU.regular_next_votes_of_windowWitness_atWith hac hPK hTK hsize
    hsync hcatch hg hslow hx horigin hchi hDQ ?_ hf
  intro y i ell e hy hc hs hib
  have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
  have hslot := (AC.castAt_specU hr.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
  change e.msg.slot = sp.slot (tr.time i) at hslot
  have hti : sp.ts (s + 1 : Nat) ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).mpr (by rw [← hslot, hs])
  exact viableHead_receives_atWith facts crossing hrun hac hinput hcoh hframe geometry
    hhorizon hbudget hsync0 hcatch hg hw hy halo hahi (hlo.trans hti) hib ha hat hv hc hs

/-- An early viable head reaches a successful proposal without a propagated-head premise. -/
theorem viableHead_receives_at_proposal_atWith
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
    {lo hi g : Time} {M s : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s)
    {Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (s + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay)) :
    Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) ell.frame.F Q := by
  obtain ⟨hFQ, hvi⟩ := early_viable_receiving_geometry facts crossing hrun hinput hcoh
    hframe geometry hhorizon hbudget hw hy halo hahi hilo hihi ha hv hc
  have hPhi := AC.frameIn_of_callAt (hac.upTo (hac.localRun.time_nonneg a)).localRun hw
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, ha⟩)
  have hslot : sp.slot (tr.time i) = s + 1 :=
    AC.proposal_slot (tr := tr.projAC) hti
  have hrs : ∀ k ≤ i, tr.projAC.RestartAt y k → tr.time k ≤ sp.ts s := by
    intro k hk hr
    have ht := Growing.UnanimousStep.proposal_call_restarts_atWith hac hy hc hcall hd k hk hr
    rw [hslot, show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at ht
    exact ht
  obtain ⟨hQt, _⟩ := Growing.UnanimousStep.relay_before_freeze_atWith hac hsync hcatch hg
    hy hc hti.ge hrs (hPhi.2 (hPhi.1.viableHeads_subset hv))
    (Growing.early_frame_source_atWith hac hw ha hat (hPhi.1.viableHeads_subset hv)) hFQ
  exact ⟨hvi hQt, hFQ⟩

/-- An actual optimistic write propagates to a successful next-slot proposal.
The early viable call supplies the proposal's receiving witness internally. -/
theorem Growing.optimistic_next_proposal_of_early_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {lo hi g : Time} {M s : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s)
    {X Q D : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c)) {CV : Set (AC.Vote sp.n)}
    (hopt : AC.OptimisticLockAt tr.projAC x c s D CV)
    (hXD : Anc (tr.HonestBlocksAt H) X D) (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    (hilo : lo ≤ tr.time i) (hihi : tr.time i ≤ hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hcall : ell.call = .proposal) (hti : tr.time i = sp.ts (s + 1 : Nat))
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay))
    (hno : ∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (s + 1) C CV)
    (hf : 2 * (CK.committee s ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize) :
    Anc (tr.HonestBlocksAt H) X d.head := by
  obtain ⟨hvQ, hFQ⟩ := viableHead_receives_at_proposal_atWith facts crossing hrun hac
    hinput hcoh hframe geometry hhorizon hbudget hsync hcatch hg hw halo hahi ha hat hv
    hy hilo hihi hc hcall hti hd
  exact Shadow.PU.Growing.optimistic_next_proposal_of_windowWitness_atWith hac hPK hsize
    hsync hcatch hg hx hopt hXD hXQ hy hc hcall hti hd hvQ hFQ hno hf

/-- Later vote batches and successful proposals retain the prefix of an actual
early viable call. Selected crossing and service derive each receiving witness;
the induction does not assume propagated viability or finalized ancestry. -/
theorem Growing.later_heads_of_early_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H) (hTK : AC.CommitteeTAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s N : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : ∀ m, s + 1 ≤ m → m + 1 ≤ N →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
        g (sp.ts m + 2 * sp.Δ) tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s) (hlo : lo ≤ sp.ts (s + 1 : Nat))
    {X Q : AC.Blk sp.n (List (FG.Att sp.n))}
    (hXQ : Anc (tr.HonestBlocksAt H) X Q)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    (hbase : ∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
      e.msg.slot = s + 1 → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e → e.msg.slot = m + 1 →
      tr.time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H (tr.time i), ∃ q e',
        AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ) ∧
      AC.FaultBoundK CK m tr.projAC (H (tr.time i)) (tr.time i) ∧
      2 * (CK.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
      tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ hi →
      (∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (m + 1) C CV) ∧
      2 * (CK.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize ∧
      sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e,
        AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ (tr.projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
        ∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt tr.projAC x j e →
        tr.time j ≤ tr.time i → e.msg.slot = m →
        ∀ head ∈ tr.HonestBlocksAt H, head.root = e.msg.head →
        Anc (tr.HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal (tr.projAC.state y i) ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → tr.time i ≤ hi → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) X d.head) := by
  apply Growing.UnanimousStep.later_heads_of_step hbase
  intro m hsm hmN hprior
  have hsm' : sp.ts s ≤ sp.ts m := (AC.ts_le_iff sp).mpr (by omega)
  have hgm := hg.trans hsm'
  have hatm : tr.time a < sp.ts m + 2 * sp.Δ := by linarith
  have hlom : lo ≤ sp.ts (m + 1 : Nat) :=
    hlo.trans ((AC.ts_le_iff sp).mpr (by omega))
  have hvotes := Growing.unanimous_next_votes_of_windowWitness_atWith hac
    (hsync m hsm hmN) hcatch hgm hPK hTK hsize hXQ (hG := hprior)
    (hbatch := hbatch m hsm hmN) (hheld := fun y i ell e hy hc hs hib => by
      have hr := (hac.upTo (hac.localRun.time_nonneg i)).localRun
      have hslot := (AC.castAt_specU hr.toU hy (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩)).2.1
      change e.msg.slot = sp.slot (tr.time i) at hslot
      have hti : sp.ts (m + 1 : Nat) ≤ tr.time i :=
        (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).mpr (by rw [← hslot, hs])
      exact viableHead_receives_atWith facts crossing hrun hac hinput hac.localRun.coherent
        hframe geometry hhorizon hbudget (hsync m hsm hmN) hcatch hgm hw hy halo hahi
        (hlom.trans hti) hib ha hatm hv hc hs)
  refine ⟨hvotes, ?_⟩
  intro y i ell hy hc hcall hti hib d pay hd
  obtain ⟨hvQ, hFQ⟩ := viableHead_receives_at_proposal_atWith facts crossing hrun hac
    hinput hac.localRun.coherent hframe geometry hhorizon hbudget (hsync m hsm hmN) hcatch
    hgm hw halo hahi ha hatm hv hy (hti ▸ hlom) hib hc hcall hti hd
  obtain ⟨hno, hf, hhalf, hpool, hP⟩ := hproposal m hsm hmN y i ell hy hc hcall hti hib
  have hG : ∀ x j e, x ∈ H (tr.time j) → AC.VoteAt tr.projAC x j e →
      tr.time j ≤ tr.time i → e.msg.slot = m → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X :=
    fun x j e hx hv hj hs => hprior x j e hx hv (hj.trans hib) hs
  exact Shadow.PU.Growing.unanimous_next_proposal_of_windowWitness_atWith hac hXQ hy hc hti
    hd hvQ hFQ hf hhalf hG hpool (hP d pay hd)
    (Growing.UnanimousStep.proposal_high_locks_compatible_atWith hac hPK hy hti hno hf hG)

/-- An actual regular update or slow lock supplies the first vote batch of
early-call propagation. Later proposals need no assumed base-vote conclusion. -/
theorem Growing.regular_later_heads_of_early_call_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H) (hTK : AC.CommitteeTAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {lo hi g : Time} {M s N : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H lo hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → lo ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg S root k, facts.Counted y j cfg S root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) a b tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hg : AC.gbar g ≤ sp.ts s)
    (hslow : AC.gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    (hlo : lo ≤ sp.ts (s + 1 : Nat)) (hN : sp.ts N + sp.Δ ≤ hi)
    {D Q : AC.Blk sp.n (List (FG.Att sp.n))}
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D)
    (hchi : tr.time c ≤ hi) (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    {w : Fin sp.n} {a : Nat} (hw : w ∈ H (tr.time a))
    (halo : lo ≤ tr.time a) (hahi : tr.time a ≤ hi)
    {ellw : ACLabel (goldilocksNode sp)} (ha : tr.projAC.CallAt w a ellw)
    (hat : tr.time a < sp.ts s + 2 * sp.Δ) (hv : Q ∈ ellw.frame.viableHeads)
    (hfirst : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      AC.FaultBoundK CK s tr.projAC (H (tr.time i)) (tr.time i) ∧
        2 * (CK.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e → e.msg.slot = m + 1 →
      tr.time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H (tr.time i), ∃ q e',
        AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ) ∧
      AC.FaultBoundK CK m tr.projAC (H (tr.time i)) (tr.time i) ∧
      2 * (CK.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
      tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ hi →
      (∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (m + 1) C CV) ∧
      2 * (CK.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize ∧
      sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e,
        AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ (tr.projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
        ∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt tr.projAC x j e →
        tr.time j ≤ tr.time i → e.msg.slot = m →
        ∀ head ∈ tr.HonestBlocksAt H, head.root = e.msg.head →
        Anc (tr.HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal (tr.projAC.state y i) ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → tr.time i ≤ hi → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) D d.head) := by
  have hbase := Growing.regular_next_votes_of_early_call_atWith facts crossing hrun hac
    hPK hTK hsize hinput hac.localRun.coherent hframe geometry hhorizon hbudget
    hsync hcatch hg hslow hlo hx horigin hchi hDQ hw halo hahi ha hat hv hfirst
  apply Growing.later_heads_of_early_call_atWith facts crossing hrun hac hPK hTK hsize
    hinput hframe geometry hhorizon hbudget ?_ hcatch hg hlo hDQ hw halo hahi ha hat hv
    hbase hbatch hproposal
  intro m _ hmN
  apply hsync g _ le_rfl
  have ht := (AC.ts_le_iff sp).mpr (show (m + 1 : Nat) ≤ (N : Int) by exact_mod_cast hmN)
  have hstep := AC.ts_succ m (sp := sp)
  linarith [sp.toParams.hΔ]

/-- An actual result supplies an honest earlier vote whose head is classified
from the window. Scheduled calls supply the pre-freeze witness, not viability. -/
theorem PU.regular_result_classification_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ s : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → sp.ts s₀ ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + sp.Δ) tr.projAC)
    (hm : AC.gbar g + 4 * sp.Δ ≤ sp.ts ((s - 1 : Nat) : Int))
    (hwarm : s₀ + sp.k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hticks : ∀ y t, y ∈ H t → 0 ≤ t → sp.toParams.IsPublic t → tr.awake y t →
      ∃ a ell, tr.projAC.CallAt y a ell ∧ tr.time a = t)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi → tr.awake y t)
    (hnr : ∀ y j, y ∈ H (tr.time j) → tr.projAC.RestartAt y j →
      tr.time j ≤ hi → tr.time j ≤ AC.gbar g)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV) (hchi : tr.time c ≤ hi)
    (hbatch : ∀ y ∈ CK.committee s ∩ H (tr.time c), ∃ q e,
      AC.VoteAt tr.projAC y q e ∧ e.msg.slot = s ∧ tr.time q ≤ sp.ts s + sp.Δ)
    (hpool : ∀ v ∈ (tr.projAC.state x c).pool s, v.val ∈ CK.committee s)
    (hf : 2 * (CK.committee s ∩ (H (tr.time c))ᶜ).ncard < (CK.committee s).ncard) :
    ∃ z q ell e Hd, z ∈ H (tr.time q) ∧ q < c ∧
      AC.CastAt tr.projAC z q ell e ∧ e.msg ∈ CV ∧ e.msg.slot = s ∧
      Hd ∈ ell.frame.tree ∧ Hd.root = e.msg.head ∧
      Anc (tr.HonestBlocksAt H) C Hd ∧
      ((Hd ∈ AC.voteDomain sp e.readPoint ell.frame s ∧ Hd ∈ ell.frame.viableHeads) ∨
      (Hd = AC.getAnchor sp e.readPoint ell.frame (tr.time q) ∧
        ∃ l ∈ e.readPoint.locks, l.slot = s ∧
        ∃ a ≤ q, ∃ D CV', z ∈ H (tr.time a) ∧
          AC.OptimisticLockAt tr.projAC z a s D CV' ∧ sp.ts s ≤ tr.time a ∧
          ∃ L ∈ tr.HonestBlocksAt H, L.root = l.block ∧
            ell.frame.Anc Hd L ∧ Anc (tr.HonestBlocksAt H) L D)) := by
  have hΔ := sp.toParams.hΔ
  have hp : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have hstep : sp.ts ((s - 1 : Nat) : Int) = sp.ts s - 4 * sp.Δ := by
    rw [hp, AC.ts_sub_one]
  have hg : g ≤ sp.ts s := by linarith [AC.le_gbar g]
  obtain ⟨z, q, hz, hqc, e, ⟨ell, hc, he⟩, hmem, hes, Q, hQ, hQr, hCQ⟩ :=
    Growing.KernelProof.result_honest_supporter_before_atWith hac hsync hg hx hres
      hbatch hpool hf
  have hcast : AC.CastAt tr.projAC z q ell e := ⟨hc, he⟩
  have hqhi := (hrun.time_mono hqc.le).trans hchi
  have hspec := AC.castAt_specU (hac.upTo (hrun.time_nonneg q)).localRun.toU hz
    (AC.upTo_castAt.mpr ⟨le_rfl, hcast⟩)
  have hslot : sp.slot (tr.time q) = s := hspec.2.1.symm.trans hes
  have hqt : sp.ts s ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).mpr (by rw [hslot])
  have hpre : sp.ts ((s - 1 : Nat) : Int) + sp.Δ ≤ tr.time q := by linarith
  have hpre0 : 0 ≤ sp.ts ((s - 1 : Nat) : Int) + sp.Δ := by
    linarith [AC.gbar_nonneg g]
  have hpreG : AC.gbar g ≤ sp.ts ((s - 1 : Nat) : Int) + sp.Δ := by linarith
  obtain ⟨a, ell₀, ha, hat⟩ := hticks z _ (hrun.antitone hpre hz) hpre0
    ⟨4 * ((s - 1 : Nat) : Int) + 1, by simp only [AC.ACParams.ts]; ring⟩
    (hawake z _ (hrun.antitone hpre hz) hpreG (hpre.trans hqhi))
  have haq : a ≤ q := by
    by_contra hn
    have ht := hrun.time_mono (show q ≤ a by omega)
    linarith
  have halo : sp.ts s₀ ≤ tr.time a := by
    have ht := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ ((s - 1 : Nat) : Int) by
      exact_mod_cast hs₀)
    linarith
  have hfreeze : tr.time a < AC.freeze sp e.msg.slot := by
    rw [hes]; unfold AC.freeze; rw [← hp]; linarith
  obtain ⟨Hd, hHd, hHdr, hclass⟩ := PU.vote_head_classification_of_window_atWith facts crossing
    hrun hac hinput hac.localRun.coherent hframe geometry hhorizon
    (fun y j hy hlo hhi cfg Q root k hcount =>
      facts.live_mono cfg hi (tr.time j) (hbudget y j hy hlo hhi cfg Q root k hcount) hhi)
    hz haq halo hqhi ha hcast hfreeze
    (fun j hj hrs => by
      have ht := hnr z j (hrun.antitone (hrun.time_mono hj) hz) hrs
        ((hrun.time_mono hj).trans hqhi)
      rw [hes]; unfold AC.freeze; rw [← hp]; linarith)
    (hes ▸ hwarm) (hes ▸ hpos)
  have hframeQ := AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg q)).localRun hz
    ((Trace.upTo_callAt _).mpr ⟨le_rfl, hc⟩)
  have heq : Hd = Q := hac.localRun.coherent.1 (hframeQ.2 hHd) hQ
    (hHdr.trans hQr.symm)
  refine ⟨z, q, ell, e, Hd, hz, hqc, hcast, hmem, hes, hHd, hHdr, ?_, ?_⟩
  · exact heq.symm ▸ hCQ
  · simpa only [hes] using hclass

/-- The actual anchor at a bounded honest call lies below a viable head.
Selected full-frame geometry supplies nonemptiness for the AC anchor law. -/
theorem Growing.anchor_viable_head_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    (hcoh : Coherent (tr.HonestBlocksAt H))
    {hi : Time} (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hihi : tr.time i ≤ hi)
    (hbudget : ∀ cfg Q root k, facts.Counted y i cfg Q root k → facts.LiveBudget cfg hi)
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (A : AC.ACState sp.n) :
    ∃ Q ∈ ell.frame.tree, Q ∈ ell.frame.viableHeads ∧
      Anc (tr.HonestBlocksAt H) (AC.getAnchor sp A ell.frame (tr.time i)) Q := by
  have ht := hrun.time_nonneg i
  have hle : ∀ k < i, tr.time k ≤ tr.time i := fun k hk => hrun.time_mono hk.le
  have hfr := (hrun.cutLaw y i _ (Compose.projAC_callAt.mp hc) hy).1
  obtain ⟨hF, _, _, _, _, hmax, hcarrier⟩ := geometry.cache y i (tr.time i) ht hihi hle hy
  obtain ⟨W, hW, hvW, hFW⟩ := Growing.full_frame_viable_witness_atWith facts crossing hrun
    hinput hcoh hy (fun horizon hh => hihi.trans (hhorizon horizon hh))
    (fun cfg Q root k hcount => facts.live_mono cfg hi (tr.time i)
      (hbudget cfg Q root k hcount) hihi)
    hF hcarrier (geometry.hj_lt_hmax y i (tr.time i) ht hihi hle hy) hmax
  rw [← hfr] at hW hvW hFW
  have hPhi := geometry.frameOK y i (tr.time i) ht hihi hle hy
  rw [← hfr] at hPhi
  have hnonempty : (ell.frame.viableTree ell.frame.tree).Nonempty :=
    ⟨W, Frame.mem_viableTree_iff.mpr ⟨hW, hFW, W, hW, hvW, .refl⟩⟩
  obtain ⟨Q, hQ, hvQ, hAQ⟩ := Frame.viableTree_witness
    (AC.getAnchor_viable hPhi hnonempty A (tr.time i))
  refine ⟨Q, hQ, hvQ, hAQ.mono ?_⟩
  intro B hB
  have hb : B ∈ (tr.state y i).fg.tree := by
    rw [hfr, Node.frame_eq, Store.toFrame_tree] at hB
    exact hB.1
  exact ⟨y, i, tr.time i, ht, hle, hy, hb⟩

/-- Both supporter classifications supply an actual early viable head above
the regular result. The anchor alternative uses the full-frame anchor law. -/
theorem PU.regular_result_viable_head_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ s : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → sp.ts s₀ ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H)
      g (sp.ts s + sp.Δ) tr.projAC)
    (hm : AC.gbar g + 4 * sp.Δ ≤ sp.ts ((s - 1 : Nat) : Int))
    (hwarm : s₀ + sp.k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hticks : ∀ y t, y ∈ H t → 0 ≤ t → sp.toParams.IsPublic t → tr.awake y t →
      ∃ a ell, tr.projAC.CallAt y a ell ∧ tr.time a = t)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi → tr.awake y t)
    (hnr : ∀ y j, y ∈ H (tr.time j) → tr.projAC.RestartAt y j →
      tr.time j ≤ hi → tr.time j ≤ AC.gbar g)
    {x : Fin sp.n} {c : Nat} (hx : x ∈ H (tr.time c))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (AC.Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x c s C CV) (hchi : tr.time c ≤ hi)
    (hbatch : ∀ y ∈ CK.committee s ∩ H (tr.time c), ∃ q e,
      AC.VoteAt tr.projAC y q e ∧ e.msg.slot = s ∧ tr.time q ≤ sp.ts s + sp.Δ)
    (hpool : ∀ v ∈ (tr.projAC.state x c).pool s, v.val ∈ CK.committee s)
    (hf : 2 * (CK.committee s ∩ (H (tr.time c))ᶜ).ncard < (CK.committee s).ncard) :
    ∃ z q ell Q, z ∈ H (tr.time q) ∧ q < c ∧ tr.projAC.CallAt z q ell ∧
      sp.ts s ≤ tr.time q ∧ tr.time q ≤ sp.ts s + sp.Δ ∧
      Q ∈ ell.frame.viableHeads ∧ Anc (tr.HonestBlocksAt H) C Q := by
  obtain ⟨z, q, ell, e, Hd, hz, hqc, hc, _, hes, hHd, _, hCH, hclass⟩ :=
    PU.regular_result_classification_of_window_atWith facts crossing hrun hac hinput
      hframe geometry hhorizon hbudget hsync hm hwarm hpos hs₀ hticks hawake hnr
      hx hres hchi hbatch hpool hf
  have hr := (hac.upTo (hrun.time_nonneg q)).localRun
  have hc' := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hslot : sp.slot (tr.time q) = s := (AC.castAt_specU hr.toU hz hc').2.1.symm.trans hes
  have hlo : sp.ts s ≤ tr.time q :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg q) _).mpr (by rw [hslot])
  have hhi : tr.time q ≤ sp.ts s + sp.Δ := by
    have ht := AC.vote_time_leU hr.toU hz ⟨ell, hc'⟩
    change tr.time q ≤ sp.ts (sp.slot (tr.time q)) + sp.Δ at ht
    rwa [hslot] at ht
  refine ⟨z, q, ell, ?_⟩
  rcases hclass with hv | ⟨hanchor, _⟩
  · exact ⟨Hd, hz, hqc, hc.1, hlo, hhi, hv.2, hCH⟩
  · have hqhi := (hrun.time_mono hqc.le).trans hchi
    have hqlo : sp.ts s₀ ≤ tr.time q := by
      have ht := (AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ (s : Int) by omega)
      exact ht.trans hlo
    obtain ⟨Q, _, hvQ, hAQ⟩ := Growing.anchor_viable_head_atWith facts crossing hrun hinput
      hac.localRun.coherent geometry hhorizon hz hqhi (hbudget z q hz hqlo hqhi) hc.1
      e.readPoint
    exact ⟨Q, hz, hqc, hc.1, hlo, hhi, hvQ, hCH.trans (hanchor ▸ hAQ)⟩

/-- Regular report propagation derives its early viable witness from the actual
result, for both the viable-vote and optimistic-anchor supporter branches. -/
theorem Growing.regular_later_heads_of_window_atWith
    {ι : Type} {K : QuorumFamily ι sp.n}
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {ownOrigin : Fin sp.n → Nat → (goldilocksNode sp).Blk → Prop}
    (facts : Generic.SelectedQuorumFacts K tr H)
    (crossing : Generic.SelectedCrossingFacts facts)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRunWith
      law labels proposer dg H tr ini ownOrigin)
    {acini : Fin sp.n → AC.ACState sp.n} {CK : AC.CommitteeDict sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    (hPK : AC.CommitteePAt CK tr.projAC H) (hTK : AC.CommitteeTAt CK tr.projAC H)
    (hsize : ∀ s, (CK.committee s).ncard = sp.committeeSize)
    (hinput : ∀ v j src a, v ∈ H (tr.time j) →
      tr.CallAt v j (.fg (.attest src (some a))) →
      let σ := (tr.state v j).fg.σ ((tr.state v j).fg.σ src.root).Th
      1 ≤ σ.h ∧ σ.hj < σ.h ∧ ∀ p ∈ σ.pending, p.1 < σ.h)
    {s₀ s N : Nat} {hi g : Time} {M : Nat} {isTop : Prop}
    {J : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) hi M isTop J)
    (geometry : Generic.HeldStoreGeometry hi tr H)
    (hhorizon : ∀ horizon ∈ tr.observationHorizon, hi ≤ horizon)
    (hbudget : ∀ y j, y ∈ H (tr.time j) → sp.ts s₀ ≤ tr.time j → tr.time j ≤ hi →
      ∀ cfg Q root k, facts.Counted y j cfg Q root k → facts.LiveBudget cfg hi)
    (hsync : ∀ a b, g ≤ a → b ≤ hi →
      SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) a b tr.projAC)
    (hcatch : ∀ w kw B, w ∈ H (tr.time kw) → tr.projAC.AcceptAt w kw B →
      tr.time kw < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F B →
      ∃ k ≤ i, tr.projAC.AcceptAt y k B ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    (hm : AC.gbar g + 4 * sp.Δ ≤ sp.ts ((s - 1 : Nat) : Int))
    (hwarm : s₀ + sp.k ≤ s) (hpos : 0 < s) (hs₀ : s₀ ≤ s - 1)
    (hslow : AC.gbar g ≤ sp.ts ((s : Int) - sp.k + 1))
    (hN : sp.ts N + sp.Δ ≤ hi) (hsN : s ≤ N)
    (hticks : ∀ y t, y ∈ H t → 0 ≤ t → sp.toParams.IsPublic t → tr.awake y t →
      ∃ a ell, tr.projAC.CallAt y a ell ∧ tr.time a = t)
    (hawake : ∀ y t, y ∈ H t → AC.gbar g ≤ t → t ≤ hi → tr.awake y t)
    (hnr : ∀ y j, y ∈ H (tr.time j) → tr.projAC.RestartAt y j →
      tr.time j ≤ hi → tr.time j ≤ AC.gbar g)
    {D : AC.Blk sp.n (List (FG.Att sp.n))} {x : Fin sp.n} {c : Nat}
    (hx : x ∈ H (tr.time c))
    (horigin : (∃ CV, AC.FastUpdateAt tr.projAC x c s D CV) ∨
      AC.SlowLockAt tr.projAC x c s D)
    (hchi : tr.time c ≤ hi)
    (hresultBatch : ∀ y ∈ CK.committee s ∩ H (tr.time c), ∃ q e,
      AC.VoteAt tr.projAC y q e ∧ e.msg.slot = s ∧ tr.time q ≤ sp.ts s + sp.Δ)
    (hresultPool : ∀ v ∈ (tr.projAC.state x c).pool s, v.val ∈ CK.committee s)
    (hresultHalf : 2 * (CK.committee s ∩ (H (tr.time c))ᶜ).ncard < (CK.committee s).ncard)
    (hfirst : ∀ y i ell e, y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e →
      e.msg.slot = s + 1 → tr.time i ≤ hi →
      AC.FaultBoundK CK s tr.projAC (H (tr.time i)) (tr.time i) ∧
        2 * (CK.committee (s + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hbatch : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell e,
      y ∈ H (tr.time i) → AC.CastAt tr.projAC y i ell e → e.msg.slot = m + 1 →
      tr.time i ≤ hi →
      (∀ x ∈ CK.committee m ∩ H (tr.time i), ∃ q e',
        AC.VoteAt tr.projAC x q e' ∧ e'.msg.slot = m ∧ tr.time q ≤ sp.ts m + sp.Δ) ∧
      AC.FaultBoundK CK m tr.projAC (H (tr.time i)) (tr.time i) ∧
      2 * (CK.committee (m + 1) ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize)
    (hproposal : ∀ m, s + 1 ≤ m → m + 1 ≤ N → ∀ y i ell,
      y ∈ H (tr.time i) → tr.projAC.CallAt y i ell → ell.call = .proposal →
      tr.time i = sp.ts (m + 1 : Nat) → tr.time i ≤ hi →
      (∀ k < i, ∀ C CV, ¬ AC.OptimisticLockAt tr.projAC y k (m + 1) C CV) ∧
      2 * (CK.committee m ∩ (H (tr.time i))ᶜ).ncard < sp.committeeSize ∧
      sp.committeeSize ≤ 2 * {x | x ∈ H (tr.time i) ∧ ∃ j e,
        AC.VoteAt (tr.projAC.upTo (tr.time i)) x j e ∧ e.msg.slot = m}.ncard ∧
      (∀ v ∈ (tr.projAC.state y i).pool m, v.val ∈ CK.committee m) ∧
      (∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
        ∀ x ∈ H (tr.time i), ∀ j e, AC.VoteAt tr.projAC x j e →
        tr.time j ≤ tr.time i → e.msg.slot = m →
        ∀ head ∈ tr.HonestBlocksAt H, head.root = e.msg.head →
        Anc (tr.HonestBlocksAt H) ell.frame.F head →
        AC.HeldAtProposal (tr.projAC.state y i) ell.frame m e.msg)) :
    ∀ r, s + 1 ≤ r → r ≤ N →
      (∀ y i e, y ∈ H (tr.time i) → AC.VoteAt tr.projAC y i e → tr.time i ≤ hi →
        e.msg.slot = r → AC.VoteExtends (tr.HonestBlocksAt H) e.msg D) ∧
      (s + 2 ≤ r → ∀ y i ell, y ∈ H (tr.time i) → tr.projAC.CallAt y i ell →
        ell.call = .proposal → tr.time i = sp.ts r → tr.time i ≤ hi → ∀ d pay,
        (AC.acProposal sp (tr.projAC.state y i) ell.frame (tr.time i)).2 = some (d, pay) →
          Anc (tr.HonestBlocksAt H) D d.head) := by
  have hΔ := sp.toParams.hΔ
  have hg : AC.gbar g ≤ sp.ts s := by
    have ht := (AC.ts_le_iff sp).mpr (show ((s - 1 : Nat) : Int) ≤ (s : Int) by omega)
    linarith
  have hs : sp.ts s + sp.Δ ≤ hi := by
    have ht := (AC.ts_le_iff sp).mpr (show (s : Int) ≤ (N : Int) by exact_mod_cast hsN)
    linarith
  obtain ⟨C, CV, hres, hDC⟩ : ∃ C CV, AC.ResultAt tr.projAC x c s C CV ∧
      Anc (tr.HonestBlocksAt H) D C := by
    rcases horigin with ⟨CV, ell, C, hu, hconf, hsel, _⟩ | ⟨ell, C, hu, hconf, hsel⟩
    all_goals
      refine ⟨C, _, ⟨ell, hu, hconf, rfl⟩, ?_⟩
      exact ((AC.deepest_mem hsel).1.1.2.2).mono
        (AC.frameIn_of_callAt (hac.upTo (hrun.time_nonneg c)).localRun hx
          ((Trace.upTo_callAt _).mpr ⟨le_rfl, hu.1⟩)).2
  obtain ⟨z, q, ell, Q, hz, hqc, hc, hqt, hqhi, hvQ, hCQ⟩ :=
    PU.regular_result_viable_head_of_window_atWith facts crossing hrun hac hinput
      hframe geometry hhorizon hbudget (hsync g _ le_rfl hs) hm hwarm hpos hs₀
      hticks hawake hnr hx hres hchi hresultBatch hresultPool hresultHalf
  have hqlo : sp.ts s₀ ≤ tr.time q :=
    ((AC.ts_le_iff sp).mpr (show (s₀ : Int) ≤ (s : Int) by omega)).trans hqt
  exact Growing.regular_later_heads_of_early_call_atWith facts crossing hrun hac
    hPK hTK hsize hinput hframe geometry hhorizon hbudget hsync hcatch hg hslow
    ((AC.ts_le_iff sp).mpr (by omega)) hN hx horigin hchi (hDC.trans hCQ)
    hz hqlo (hqhi.trans hs) hc (by linarith) hvQ hfirst hbatch hproposal

end Consensus.Goldilocks.Healing

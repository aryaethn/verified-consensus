module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotOld
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Old-origin anchors over selected execution

Held locks and caches of a selected honest reader sit below actual origins written
before the reading cut. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {b : Time}

/-- Every lock held by an honest reader names a block of its tree below an actual
origin of the lock's slot written before the reading cut. -/
theorem lock_origin_before_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) (store : Generic.HeldStoreGeometry b tr H)
    {y : Fin sp.n} {i : Nat} (hib : tr.time i ≤ b) (hy : y ∈ H (tr.time i)) :
    ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧
      ∃ C, Growing.OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocksAt H) L C := by
  have h0 := run.time_nonneg i
  have hgood := RecordLocks.good_iff.1 (held_good_state run coherent store h0 hib
    (fun k hk => run.time_mono hk.le) hy)
  intro l hl
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := RecordLocks.lockOK_iff.1 (hgood.2 l hl)
  refine ⟨L, hL, hLr, C, ?_, hLC.mono (RunTrace.honestBlocks_upTo_subset run.time_mono h0)⟩
  obtain ⟨x, hx, k, hki, CV, hR | hO⟩ := Compose.originBefore_iff.1 hC
  · rw [RunTrace.upTo_projAC] at hR
    obtain ⟨hkd, hR⟩ := (AC.upTo_resultAt run.time_mono).mp hR
    exact Growing.originBefore_iff.2 ⟨x, k, CV, hki, run.antitone hkd hx, Or.inl hR⟩
  · rw [RunTrace.upTo_projAC] at hO
    obtain ⟨hkd, hO⟩ := (AC.upTo_optimisticLockAt run.time_mono).mp hO
    exact Growing.originBefore_iff.2 ⟨x, k, CV, hki, run.antitone hkd hx, Or.inr hO⟩

/-- An origin written before an honest slot-`s` proposal at `t_s` is old for `s`, when no
historically honest optimistic write of slot `s` precedes the proposal: a regular origin of label
`m` is written at `t_m + 6Δ ≤ t_s`, an optimistic one has the slot of its time, at most `s`. -/
theorem oldOrigin_of_before
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s i : Nat} (hti : tr.time i = sp.ts s)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hC : Growing.OriginBefore tr H C m i) :
    OldOrigin tr H s C := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, k, CV, hki, hx, hR | hOp⟩ := Growing.originBefore_iff.1 hC
  · refine oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inl ⟨hR, ts_add_two_le (sp := sp) ?_⟩⟩
    obtain ⟨-, ⟨-, -, htk, -⟩, -⟩ := hR
    have := run.time_mono hki.le
    have hii : tr.projAC.time i = tr.time i := rfl
    have hkk : tr.projAC.time k = tr.time k := rfl
    linarith only [htk, this, hii, hkk, hti, hΔ]
  · refine oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inr ⟨hOp, ?_⟩⟩
    obtain ⟨-, -, -, hsc, -⟩ := id hOp
    have hle := AC.slot_mono sp (run.time_nonneg k) (run.time_mono hki.le)
    have hsi : sp.slot (tr.time i) = s := by
      rw [hti]
      simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
    change sp.slot (tr.time k) = m at hsc
    rcases Nat.lt_or_ge m s with h | h
    · omega
    obtain rfl : m = s := by omega
    exact absurd hOp (hno x k hx hki C CV)

/-- **The anchor of an honest proposal is genesis or below an old origin**, over selected
execution: a live lock block of the walk sits below the proposer's stored lock, below an origin
written before the proposal (`lock_origin_before_at`); the finalized block is genesis or below
such an origin (`Historical.provenance_at`); both are old (`oldOrigin_of_before`). -/
theorem proposal_anchor_old_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV) :
    d.start.root = sp.genesisRoot ∨
      ∃ O, OldOrigin tr H s O ∧ Anc (tr.HonestBlocksAt H) d.start O := by
  have run := facts.run
  have hU := facts.coherent
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run facts.acRun hp hc
  obtain ⟨A₁, hA₁, hst, -⟩ := acProposal_walk hd
  rw [hst]
  rcases anchor_mem ℓp.frame A₁ (tr.time i) with hL | hf
  · right
    obtain ⟨hL, l', ⟨l, hl, B, hB, hBr, -, rfl⟩, hlL⟩ := hL
    generalize AC.getAnchor sp A₁ ℓp.frame (tr.time i) = L at hL hlL ⊢
    obtain rfl : L = ℓp.frame.viableAncestor B :=
      hΦ.coherent.1 hL (AC.viableAncestor_anc hΦ hB).1 hlL.symm
    rw [hA₁] at hl
    obtain ⟨l₁, hl₁, -, -, -, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
      ((AC.locks_move_back sp) _ ℓp.frame _ (tr.time i) hΦ).2.2 _ _ l hl
    obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
    rw [projAC_state_at run hp] at hl₁
    obtain ⟨L₁, hL₁, hL₁r, C, hC, hL₁C⟩ :=
      lock_origin_before_at run hU facts.store hib hp l₁ hl₁
    obtain rfl : L₁ = B₁ :=
      hU.1 (mem_honestBlocksAt run hp hL₁) (hΦU hB₁) (hL₁r.trans hB₁r.symm)
    exact ⟨C, oldOrigin_of_before run hti hno hC,
      (Anc.mono hΦU ((AC.anc_viableAncestor ℓp.frame _).trans hB'B₁)).trans hL₁C⟩
  · rw [Set.mem_singleton_iff.1 hf, frame_of_projAC_at run hp hc]
    have h := ((Historical.provenance_at facts i).1 (tr.time i) (run.time_nonneg i) hib
      (fun _ hk => run.time_mono hk.le) p hp).1
    rcases Historical.before_iff.1 h with hg | ⟨C, m, hC, hFC⟩
    · exact Or.inl hg
    · exact Or.inr ⟨C, oldOrigin_of_before run hti hno hC, hFC⟩

/-- **Every honest slot-`s` vote up to `b` extends the start of the slot-`s` proposal**, over
selected execution: the start is genesis, below every held block, or below an old origin, which
every such vote extends (S2). -/
theorem proposal_start_extended_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    (hinv : SleepyInvariantUpTo tr H b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hib : tr.time i ≤ b)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV) :
    ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b → e.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg d.start := by
  intro y j e hv hjb hes
  have run := facts.run
  have hU := facts.coherent
  obtain ⟨hy, ℓy, hcy, hey⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd, hHdt, hHdr, -⟩, -⟩ := cast_head_fcRoot_at run facts.acRun hy ⟨hcy, hey⟩
  have hHdU := (frameIn_at run facts.acRun hy hcy).2 hHdt
  rcases proposal_anchor_old_with facts hp hc hd hti hib hno with hg | ⟨O, hO, hsO⟩
  · obtain ⟨hΦp, hΦpU⟩ := frameIn_at run facts.acRun hp hc
    have hst := (acProposal_start_anc_head hΦp hd).1
    rw [frame_of_projAC_at run hy hcy] at hHdt
    obtain ⟨hGU, hGH⟩ := genesis_anc_at facts.store (run.time_nonneg j) hjb
      (fun _ hk => run.time_mono hk.le) hy hHdt.1
    have hgs : d.start = sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload :=
      hU.1 (hΦpU hst) hGU hg
    rw [hgs]
    exact ⟨Hd, hHdU, hHdr, hGH⟩
  · obtain ⟨m, hm, hOm⟩ := hO.within_with run (hti ▸ hib)
    obtain ⟨Hd', hHd', hHd'r, hOH⟩ := hinv.vote_extends O m hOm y j e hv hjb (by omega)
    exact ⟨Hd', hHd', hHd'r, hsO.trans hOH⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

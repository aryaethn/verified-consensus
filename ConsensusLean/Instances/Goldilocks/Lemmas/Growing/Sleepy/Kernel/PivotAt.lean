module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldAnchor
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Pivot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockWrite
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Core
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The proposal walk passes the old origins, and the pivot, over selected execution

The selected-execution kernels of `Growing/Sleepy/Service/PivotWalk`: the proposal walk passes
every old origin, and the pivot of an honest proposal supplies the deadline-vote certificate.
The stock versions are instances. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF b : Time}

/-- A live lock block of the proposal's anchor sits below the proposer's own lock write of the
slot of a stored lock live at the proposal, written up to it (`lock_write_at`; unlocking and
`live_locks` only move locks back, keeping slot and expiry). -/
theorem proposal_live_lock_below_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {b : Time} (store : Generic.HeldStoreGeometry b tr H)
    {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i)) (hib : tr.time i ≤ b)
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H)
    {t : Time} {σ : Int} {V : AC.View sp.n} {A₁ : AC.ACState sp.n}
    (hA₁ : A₁.locks = AC.unlock sp (tr.projAC.state p i).locks Φ t σ V) :
    ∀ L ∈ AC.liveLockBlocks sp A₁.locks Φ t, ∃ l ∈ (tr.state p i).ac.locks, l.LiveAt sp t ∧
      ∃ D, LockWithin tr H D l.slot (tr.time i) ∧ Anc (tr.HonestBlocksAt H) L D := by
  have hU := acRun.localRun.coherent
  rintro L ⟨hL, l', ⟨l, hl, B, hB, hBr, hlive, rfl⟩, hlL⟩
  obtain rfl : L = Φ.viableAncestor B :=
    hΦ.coherent.1 hL (AC.viableAncestor_anc hΦ hB).1 hlL.symm
  rw [hA₁] at hl
  obtain ⟨l₁, hl₁, -, -, he, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
    ((AC.locks_move_back sp) _ Φ _ t hΦ).2.2 σ V l hl
  obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
  rw [projAC_state_at run hp] at hl₁
  obtain ⟨L₁, hL₁, hL₁r, D, hD, hL₁D⟩ :=
    lock_write_at run acRun hU store (run.time_nonneg i) hib (fun _ hk => run.time_mono hk.le) hp
      l₁ hl₁
  obtain rfl : L₁ = B₁ :=
    hU.1 (mem_honestBlocksAt run hp hL₁) (hΦU hB₁) (hL₁r.trans hB₁r.symm)
  refine ⟨l₁, hl₁, ?_, D, hD,
    (Anc.mono hΦU ((AC.anc_viableAncestor Φ _).trans hB'B₁)).trans hL₁D⟩
  change sp.slot t ≤ l₁.expiry
  rw [← he]
  exact hlive

/-- **The proposal walk passes a supported held block**, under the service from `a ≤ t_{s−1}`
with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts from `σ₀ ≤ s − 1`: a block
`O` held by the proposer or below its `Σ.F`, at or below `F` or in the full viable tree when
held, supported at slot `s − 1` (`proposal_best_toward_from`) and compatible with every lock write
of the slot of a stored lock live at the proposal, is below the proposal's head: the live locks of
the walk sit below such writes (`proposal_live_lock_below_at`), and the children towards `O` win
(`AC.anc_getHead`). -/
theorem proposal_walk_passes_from_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    (store : Generic.HeldStoreGeometry b tr H) (calendar : TickCalendar labels) {σ₀ : Nat}
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b) (hs0 : 0 < s) (hσ₀ : σ₀ + 1 ≤ s)
    (ha : a ≤ sp.ts ((s : Int) - 1)) (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hOt : O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F)
    (hviab : O ∈ ℓp.frame.tree →
      ℓp.frame.Anc O ℓp.frame.F ∨ O ∈ ℓp.frame.viableTree ℓp.frame.tree)
    (hO : (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV)
    (hlock : ∀ l ∈ (tr.state p i).ac.locks, l.LiveAt sp (tr.time i) → ∀ D,
      LockWithin tr H D l.slot (tr.time i) → Compatible (tr.HonestBlocksAt H) D O)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) :
    Anc (tr.HonestBlocksAt H) O d.head := by
  have hU := acRun.localRun.coherent
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hp hc
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦ hd
  obtain ⟨A₁, hA₁, -, hhd⟩ := acProposal_walk hd
  rcases hOt with hOt | hOF
  swap
  · exact hOF.trans (Anc.mono hΦU ((hΦ.rooted.2 _ hstart).trans hsQ))
  have hsl_i : sp.slot (tr.time i) = s := by
    rw [hti]
    simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
  have hbest := proposal_best_toward_from_with run acRun hsync store calendar hKB hBK hp hc hcall
      hd hti hb hs0 hσ₀
    ha hκ hOt hO
  rw [← hsl_i] at hbest
  rw [hhd]
  refine Anc.mono hΦU (AC.anc_getHead hU hΦ hΦU A₁ (tr.time i) _ _ (fun _ h => h)
    (fun B hB X hXB => AC.mem_of_anc hXB hB) (hviab hOt).symm ?_ hbest)
  intro L hL
  obtain ⟨l, hl, hlive, D, hD, hLD⟩ := proposal_live_lock_below_with run acRun store hp hb hΦ hΦU
      hA₁ L hL
  rcases hlock l hl hlive D hD with h | h
  · exact Or.inl (hLD.trans h)
  · exact AC.anc_total hU hLD h

/-- **The proposal walk passes every old origin**: the origin is held by the proposer (or below
its `Σ.F`, below the walk's start), so viable or at or below `F` (`held_origin_viable_at`,
`2 f_d < n` at `d = t_s`); the proposer's live locks sit below origins, compatible with it (S1);
and the children towards it win (`proposal_best_toward_from`, `AC.anc_getHead`). -/
theorem proposal_walk_passes_old_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (store : Generic.HeldStoreGeometry b tr H) (calendar : TickCalendar labels)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {s i : Nat}
    (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O d.head := by
  intro O hO
  have hU := acRun.localRun.coherent
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hp hc
  obtain ⟨m, hm, hOm⟩ := hO.within_with run (hti ▸ hb)
  have hfr := frame_of_projAC_at run hp hc
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  refine proposal_walk_passes_from_with run acRun
    (hsync.toFrom_with run) store calendar hp hc hcall hd hti hb
    (by omega) (by omega) (by
      rw [show ((s' + 1 : Nat) : Int) - 1 = (s' : Int) by push_cast; ring]
      exact ts_natCast_nonneg _) (by rw [zero_add]; exact le_max_right _ _)
    (proposal_holds_old_at_with run acRun hsync store calendar hinv hp hc hcall hd hti hb hKB hBK
      O hO)
    (fun hOt => ?_) (OldOrigin.support_at_with run hinv hO (hti ▸ hb))
    (fun l _ _ D hD => ?_) hKB hBK
  · have hviab := hinv.viable p i (tr.time i) (run.time_nonneg i)
      (fun _ hk => run.time_mono hk.le) hb hp O m hOm (hfr ▸ hOt)
    rwa [← hfr] at hviab
  · obtain ⟨O', hO', hDO'⟩ := lockWithin_below_origin run acRun hD
    rcases hinv.origins_compatible O' l.slot O m (hO'.mono hb) hOm with h | h
    · exact Or.inl (hDO'.trans h)
    · exact AC.anc_total hU hDO' h

/-- **The pivot of an honest proposal over selected execution**: the proposal walk passes every
old origin (`proposal_walk_passes_old_with`), the walk's start and the old origins are extended
by every honest slot-`s` vote up to `b` (`proposal_start_extended_with`, S2), and a voter's
anchor is below a block above the old origins or on `P`'s chain (`vote_anchor_cases_with`); the
suffix viability `hsuf` is an input. The premises are the selected historical facts up to `b`,
the PSync service and the record invariant up to `b`, the committee counts, the absence of an
honest optimistic write of slot `s` before the proposal (`hno`), and the honest proposal `P`
held while honest. -/
theorem pivot_at_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    (hsync : SleepyServiceBefore tr H ΔF b) (hinv : SleepyInvariantUpTo tr H b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b)
    {p : Fin sp.n} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hs0 : 0 < s)
    (hp : p ∈ H (sp.ts s + sp.Δ)) (hPU : P ∈ tr.HonestBlocksAt H) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root) (hib : tr.time i ≤ b)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV)
    (hsuf : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc d.start D →
      (∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O D) →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) :
    ∃ D, ℓp.frame.Anc d.start D ∧ ℓp.frame.Anc D d.head ∧
      (∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads) ∧
      ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → tr.time j ≤ b →
        e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) →
        ∃ X, (X = P ∨ (ℓp.frame.Anc D X ∧ ℓp.frame.Anc X d.head)) ∧
          ℓy.frame.Anc (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) X ∧
          ℓy.frame.Anc X (AC.getHead sp e.readPoint ℓy.frame (tr.time j)
            (ℓy.frame.viableTree (AC.voteDomain sp e.readPoint ℓy.frame s))
            (AC.mergedVoteView sp e.readPoint ℓy.frame s) ((s : Int) - 1)) := by
  have run := facts.run
  have acRun := facts.acRun
  have hΔ := sp.toParams.hΔ
  have hpi : p ∈ H (tr.time i) := run.antitone (by rw [hti]; linarith) hp
  obtain ⟨hΦp, hΦpU⟩ := frameIn_at run acRun hpi hc
  obtain ⟨hstart, hsQ⟩ := acProposal_start_anc_head hΦp hd
  have hfr := frame_of_projAC_at run hpi hc
  refine pivot_of_with run acRun hp hc hd hti hPQ (Old := OldOrigin tr H s)
    (proposal_walk_passes_old_with run acRun hsync facts.store facts.calendar hinv hpi hc hcall hd
      hti hib hKB hBK)
    (fun X hX y j e hv hjb hes => ?_) hsuf
    (fun D hDt hDQ hDold y j ℓy e hy hcy hjb hes hE => ?_)
  · rcases hX with rfl | hO
    · exact proposal_start_extended_with facts hinv hpi hc hd hti hib hno y j e hv hjb hes
    · obtain ⟨m, hm, hOm⟩ := hO.within_with run (hti ▸ hib)
      exact hinv.vote_extends X m hOm y j e hv hjb (by omega)
  · have hDt' : D ∈ (tr.state p i).fg.tree := by
      rw [hfr] at hDt
      exact hDt.1
    have hQt : d.head ∈ ℓp.frame.tree := by
      by_cases h : d.start = d.head
      · exact h ▸ hstart
      · exact (Anc.mem hsQ h).2
    exact vote_anchor_cases_with facts hKB hBK hs0 hPU hPQ (hΦpU hQt) (Anc.mono hΦpU hDQ)
      (genesis_anc_at facts.store (run.time_nonneg i) hib (fun _ hk => run.time_mono hk.le) hpi
        hDt') hDold hy hjb hcy hes hE

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

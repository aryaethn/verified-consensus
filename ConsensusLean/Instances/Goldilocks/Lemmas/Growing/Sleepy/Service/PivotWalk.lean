module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Service.PivotOld
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Pivot
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.PivotAt
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Frame
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Cuts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the pivot of a proposal

The σ-copy of the second half of `Compose/Service/Pivot`: the proposal walk passes every old
origin (`proposal_walk_passes_old_at`), and the pivot `D` of a proposal (`pivot_at`). The
proposer is honest at `t_s + Δ` (the hold), so at its proposal and at every slot-`s` vote, which is
cast by `t_s + Δ`; a voter is honest at its vote.

The steps of `Compose/Service/Pivot` whose nodes are honest at one time
(`Compose/Service/PivotSteps`, shared with it) are applied to the prefix through that time: the
proposal's anchor and suffix at `d = t_s` (`proposal_anchor_old_of`, `proposal_suffix_viable_of`,
with `proposal_rows_old_of`, `proposal_fcRoot_old_of`, `proposal_lock_below`), and a voter's
anchor at the vote's time (`vote_anchor_cases_of_old`, with `honest_eq_proposal_of_root`), where
the proposer is honest by the hold. Their old origins are origins of the prefix, so old origins of
the run (`oldOrigin_of_upTo`). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- An old origin of the prefix through `d` is an old origin of the run. -/
theorem oldOrigin_of_upTo {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {d : Time} {s : Nat}
    {O : AC.Blk sp.n (List (FG.Att sp.n))} (h : Compose.OldOrigin (tr.upTo d) (H d) s O) :
    OldOrigin tr H s O := by
  obtain ⟨x, hx, k, m, CV, ⟨hR, hm⟩ | ⟨hO, hm⟩⟩ := Compose.oldOrigin_iff.1 h
  · rw [RunTrace.upTo_projAC] at hR
    obtain ⟨hkd, hR⟩ := (AC.upTo_resultAt hrun.time_mono).mp hR
    exact oldOrigin_iff.2 ⟨x, k, m, CV, hrun.antitone hkd hx, Or.inl ⟨hR, hm⟩⟩
  · rw [RunTrace.upTo_projAC] at hO
    obtain ⟨hkd, hO⟩ := (AC.upTo_optimisticLockAt hrun.time_mono).mp hO
    exact oldOrigin_iff.2 ⟨x, k, m, CV, hrun.antitone hkd hx, Or.inr ⟨hO, hm⟩⟩

/-- The proposal call and its duty head, read in the prefix through the call's time. -/
private theorem proposal_upTo {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {p : Fin sp.n}
    {i : Nat} {ℓp : ACLabel (goldilocksNode sp)}
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)} {pay : Payload sp.n}
    (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    (tr.upTo (tr.time i)).projAC.CallAt p i ℓp ∧
      (AC.acProposal sp ((tr.upTo (tr.time i)).projAC.state p i) ℓp.frame (tr.time i)).2 =
        some (d, pay) := by
  rw [RunTrace.upTo_projAC, projAC_upTo_state hrun le_rfl]
  exact ⟨(Trace.upTo_callAt_of_le _ le_rfl).mpr hc, hd⟩

/-- **The proposal walk from `D` to `Q` is through viable heads**, for `D` of the proposal's frame
above every old origin (lifted at `t_s`). -/
private theorem proposal_suffix_viable_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    (hf : 2 * (H (tr.time i))ᶜ.ncard < sp.n)
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) {D : AC.Blk sp.n (List (FG.Att sp.n))} (hDt : D ∈ ℓp.frame.tree)
    (hDold : ∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O D)
    {b : Time} (hib : tr.time i ≤ b) {K : AC.CommitteeDict sp.n}
    (hKB : CommitteeFacts tr H K) (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads := by
  have h0 := hrun.time_nonneg i
  obtain ⟨hc', hd'⟩ := proposal_upTo hrun hc hd
  exact proposal_suffix_viable_of (hrun.upTo h0) (hnc.upTo _) hf hp hc' hcall hd' hti hDt
    (fun O hO => RunTrace.anc_upTo_of_right hrun.toLocalRun hnc h0
      (frame_upTo_at hrun hnc hp hc hDt) (hDold O (oldOrigin_of_upTo hrun hO)))
    (by rw [RunTrace.upTo_projAC]; exact
      AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hKB.hP _) (by
        have hfK := hBK.twoK s (tr.time i) (Nat.zero_le _) (by rw [hti]) hib
          (by rw [hti]; linarith [sp.toParams.hΔ])
        rwa [hKB.hsize] at hfK)

/-- A live lock block of the proposal's anchor sits below the proposer's own lock write of the
slot of a stored lock live at the proposal, written up to it (`lock_write_at`; unlocking and
`live_locks` only move locks back, keeping slot and expiry). -/
theorem proposal_live_lock_below_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i))
    {Φ : AC.Frm sp.n (List (FG.Att sp.n))} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H)
    {t : Time} {σ : Int} {V : AC.View sp.n} {A₁ : AC.ACState sp.n}
    (hA₁ : A₁.locks = AC.unlock sp (tr.projAC.state p i).locks Φ t σ V) :
    ∀ L ∈ AC.liveLockBlocks sp A₁.locks Φ t, ∃ l ∈ (tr.state p i).ac.locks, l.LiveAt sp t ∧
      ∃ D, LockWithin tr H D l.slot (tr.time i) ∧ Anc (tr.HonestBlocksAt H) L D :=
  SleepyKernel.proposal_live_lock_below_with hrun (goldilocks_ac_projection_from hrun hnc)
    (SleepyKernel.stock_geometry hrun hnc (tr.time i)) hp le_rfl hΦ hΦU hA₁

/-- **The proposal walk passes a supported held block**, under the service from `a ≤ t_{s−1}`
with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts from `σ₀ ≤ s − 1`: a block
`O` held by the proposer or below its `Σ.F`, at or below `F` or in the full viable tree when
held, supported at slot `s − 1` (`proposal_best_toward_from`) and compatible with every lock write
of the slot of a stored lock live at the proposal, is below the proposal's head: the live locks of
the walk sit below such writes (`proposal_live_lock_below_at`), and the children towards `O` win
(`AC.anc_getHead`). -/
theorem proposal_walk_passes_from {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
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
    Anc (tr.HonestBlocksAt H) O d.head :=
  SleepyKernel.proposal_walk_passes_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hp hc hcall hd hti hb hs0 hσ₀ ha hκ
    hOt hviab hO hlock hKB hBK

set_option linter.unusedVariables false in
/-- **The proposal walk passes every old origin**: the origin is held by the proposer (or below
its `Σ.F`, below the walk's start), so viable or at or below `F` (`held_origin_viable_at`,
`2 f_d < n` at `d = t_s`); the proposer's live locks sit below origins, compatible with it (S1);
and the children towards it win (`proposal_best_toward_from`, `AC.anc_getHead`). -/
theorem proposal_walk_passes_old_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hB : SleepyBoundsFrom tr H 0 b) (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {s i : Nat}
    (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O d.head :=
  SleepyKernel.proposal_walk_passes_old_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hinv hp hc hcall hd hti hb hKB hBK

/-- **The pivot from a family of blocks** below the proposal's head. For a family `Old` of blocks
that the proposal walk passes (`hpass`), whose members and the walk's start are extended by every
slot-`s` vote by a node honest at it (`hext`), such that the walk from any block of the proposer's
tree above the start and every member of `Old` is through viable heads (`hsuf`), and a voter's
anchor is below such a block or on `P`'s chain above it (`hanc`): the deepest of the start and the
members of `Old` on the walk is a pivot. The proposer of slot `s` is honest at `t_s + Δ` (the
hold). For a voter honest at its vote, the earlier slot-`s` votes by nodes honest at them are
assumed to be `P` (the caller's strong induction on the cut). -/
theorem pivot_of {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {b : Time} {p : Fin sp.n} {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat}
    (hp : p ∈ H (sp.ts s + sp.Δ)) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root)
    {Old : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hpass : ∀ O, Old O → Anc (tr.HonestBlocksAt H) O d.head)
    (hext : ∀ X, (X = d.start ∨ Old X) → ∀ y j e, HVoteAt tr H y j e → tr.time j ≤ b →
      e.msg.slot = s → AC.VoteExtends (tr.HonestBlocksAt H) e.msg X)
    (hsuf : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc d.start D →
      (∀ O, Old O → Anc (tr.HonestBlocksAt H) O D) →
      ∀ X, ℓp.frame.Anc D X → ℓp.frame.Anc X d.head → X ∈ ℓp.frame.viableHeads)
    (hanc : ∀ D ∈ ℓp.frame.tree, ℓp.frame.Anc D d.head →
      (∀ O, Old O → Anc (tr.HonestBlocksAt H) O D) →
      ∀ y j ℓy e, y ∈ H (tr.time j) → AC.CastAt tr.projAC y j ℓy e → tr.time j ≤ b →
        e.msg.slot = s →
        (∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) →
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
          (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
            Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
            P ∈ tr.HonestBlocksAt H)) :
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
  exact SleepyKernel.pivot_of_with hrun (goldilocks_ac_projection_from hrun hnc) hp hc hd hti hPQ
    hpass hext hsuf hanc

/-- No honest optimistic write of slot `s` precedes the honest slot-`s` proposal: such a write
is at `t_s`, the proposal's time, so its writer is honest then
(`Compose.proposal_no_optimistic_of` on the prefix through `t_s`). -/
private theorem proposal_no_optimistic_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt p i ℓp)
    (hcall : ℓp.call = .proposal) (hti : tr.time i = sp.ts s) {b : Time} (hib : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV := by
  intro x k hx hki C CV hO
  have h0 := hrun.time_nonneg i
  obtain ⟨-, -, -, hslc, -⟩ := id hO
  change sp.slot (tr.time k) = s at hslc
  have hkt : tr.time k = tr.time i := le_antisymm (hrun.time_mono hki.le) (by
    rw [hti]
    exact (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) _).2 (by rw [hslc]))
  have hfK := hBK.twoK s (tr.time i) (Nat.zero_le _) (by rw [hti]) hib
    (by rw [hti]; linarith [sp.toParams.hΔ])
  rw [hKB.hsize] at hfK
  have hO' : AC.OptimisticLockAt (tr.projAC.upTo (tr.time i)) x k s C CV :=
    (AC.upTo_optimisticLockAt hrun.time_mono).mpr ⟨hkt.le, hO⟩
  exact Compose.proposal_no_optimistic_of (hrun.upTo h0) (hnc.upTo _)
    (by rw [RunTrace.upTo_projAC]; exact
      AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hKB.hP _) hfK hp
    (by rw [RunTrace.upTo_projAC]; exact (Trace.upTo_callAt_of_le _ le_rfl).mpr hc) hcall hti
    x (hkt ▸ hx) k hki C CV (by rw [RunTrace.upTo_projAC]; exact hO')

/-- **The pivot** under growing faults. The proposer of slot `s` is honest at `t_s + Δ` (the
hold), so at its proposal and at every slot-`s` vote. For a voter honest at its vote, the earlier
slot-`s` votes by nodes honest at them are assumed to be `P` (the caller's strong induction on the
cut). -/
theorem pivot_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) (hB : SleepyBoundsFrom tr H 0 b)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {k : Nat}
    {P : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hp : p ∈ H (sp.ts s + sp.Δ))
    (hP : tr.ProposesAt p k P) (hPs : P.slot = s) {i : Nat}
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hPQ : P.parent = some d.head.root) (hib : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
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
  have hΔ := sp.toParams.hΔ
  have h0 := hrun.time_nonneg i
  have hpi : p ∈ H (tr.time i) := hrun.antitone (by rw [hti]; linarith) hp
  have hf : 2 * (H (tr.time i))ᶜ.ncard < sp.n := hB.two _ h0 hib
  have hkt : tr.time k = sp.ts s := by
    rw [hP.2.2, sp.slotTime_eq, hPs]; rfl
  have hs0 : 0 < s := by
    have hk0 := hrun.time_nonneg k
    have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [hkt]; linarith) hp
    obtain ⟨⟨⟨acc, hcB⟩, hpos⟩, -, -⟩ := id hP
    rcases blockCall_cases (hrun.upTo hk0).toLocalRun hpk
        ((Trace.upTo_callAt_of_le _ le_rfl).mpr hcB) with
      hg | ⟨j, x, fgDue, rfl, -, hPr, d', pay', -, hB, -⟩
    · have h := (hg.2.1 0 (List.length_pos_iff.2 hg.1)).2.2.2.1
      simp only [Nat.add_zero] at h
      exact absurd h hpos
    rw [← hPs, hB]
    exact hPr.1
  have hpk : p ∈ H (tr.time k) := hrun.antitone (by rw [hkt]; linarith) hp
  have hPU : P ∈ tr.HonestBlocksAt H :=
    ⟨p, k + 1, tr.time k, hrun.time_nonneg k, fun q hq => hrun.time_mono (by omega), hpk,
      (Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun hnc hrun.genesis_root_ok
        (fun y => requirements_from sp (hrun.vstart y)) hpk hP).2.1⟩
  exact SleepyKernel.pivot_at_with
    (SleepyKernel.stock_facts hrun hnc (fun d hd hdb => hB.two d hd hdb)).historical hsync hinv
    hKB hBK hs0 hp hPU hc hcall hd hti hPQ hib
    (proposal_no_optimistic_at hrun hnc hpi hc hcall hti hib hKB hBK)
    (fun D hDt _ hDold =>
      proposal_suffix_viable_at hrun hnc hpi hf hc hcall hd hti hDt hDold hib hKB hBK)

end Consensus.Goldilocks.Compose.Growing

end

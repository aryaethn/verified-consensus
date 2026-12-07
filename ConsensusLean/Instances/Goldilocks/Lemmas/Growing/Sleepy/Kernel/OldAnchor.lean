module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Prefix
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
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

/-- An origin written before a cut by `t_s + Δ` of slot at most `s` is old for `s`, unless
it is an optimistic write of slot `s`: a regular origin of label `m` is written at
`t_m + 6Δ`, an optimistic one has the slot of its time. -/
theorem origin_before_cases
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s i : Nat} (hti : tr.time i ≤ sp.ts s + sp.Δ) (hsi : sp.slot (tr.time i) ≤ s)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hC : Growing.OriginBefore tr H C m i) :
    OldOrigin tr H s C ∨ m = s ∧ ∃ x k CV, k < i ∧ x ∈ H (tr.time k) ∧
      AC.OptimisticLockAt tr.projAC x k s C CV := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, k, CV, hki, hx, hR | hOp⟩ := Growing.originBefore_iff.1 hC
  · refine Or.inl (oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inl ⟨hR, ts_add_two_le (sp := sp) ?_⟩⟩)
    obtain ⟨-, ⟨-, -, htk, -⟩, -⟩ := hR
    have := run.time_mono hki.le
    have hii : tr.projAC.time i = tr.time i := rfl
    have hkk : tr.projAC.time k = tr.time k := rfl
    linarith only [htk, this, hii, hkk, hti, hΔ]
  · obtain ⟨-, -, -, hsc, -⟩ := id hOp
    have hle := AC.slot_mono sp (run.time_nonneg k) (run.time_mono hki.le)
    change sp.slot (tr.time k) = m at hsc
    rcases Nat.lt_or_ge m s with h | h
    · exact Or.inl (oldOrigin_iff.2 ⟨x, k, m, CV, hx, Or.inr ⟨hOp, by omega⟩⟩)
    obtain rfl : m = s := by omega
    exact Or.inr ⟨rfl, x, k, CV, hki, hx, hOp⟩

/-- An origin written before an honest slot-`s` proposal at `t_s` is old for `s`, when no
historically honest optimistic write of slot `s` precedes the proposal. -/
theorem oldOrigin_of_before
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {s i : Nat} (hti : tr.time i = sp.ts s)
    (hno : ∀ x k, x ∈ H (tr.time k) → k < i → ∀ C CV,
      ¬ AC.OptimisticLockAt tr.projAC x k s C CV)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hC : Growing.OriginBefore tr H C m i) :
    OldOrigin tr H s C := by
  have hsi : sp.slot (tr.time i) = s := by
    rw [hti]
    simpa using (AC.slot_arithmetic sp s).1 0 (by omega)
  rcases origin_before_cases run (by rw [hti]; linarith [sp.toParams.hΔ]) hsi.le hC with
    h | ⟨-, x, k, CV, hki, hx, hOp⟩
  · exact h
  · exact absurd hOp (hno x k hx hki C CV)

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

/-- **Counted voters reach the proposal**: when at least three quarters of a slot-`s`
committee support `C` in a frame of held blocks, fewer than half of it are faulty at `t`, and
the honest ones voted before cut `j`, where every honest slot-`s` vote names `P`, then `C` is
below `P`. -/
theorem optimistic_voters_below
    (hU : Coherent (tr.HonestBlocksAt H)) {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    (hΦU : Φ.tree ⊆ tr.HonestBlocksAt H) {A : AC.ACState sp.n} {s j : Nat} {t : Time}
    {C P : AC.Blk sp.n (List (FG.Att sp.n))} {K : AC.CommitteeDict sp.n}
    (hcount : 3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A Φ s C).ncard)
    (hK : ∀ v ∈ A.pool s, v.val ∈ K.committee s)
    (hf : 2 * (K.committee s ∩ (H t)ᶜ).ncard < sp.committeeSize)
    (hpool : ∀ v ∈ A.pool s, v.val ∈ H t → v.slot = s ∧
      ∃ j' e', j' < j ∧ HVoteAt tr H v.val j' e' ∧ e'.msg = v)
    (hE : ∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root)
    (hPU : P ∈ tr.HonestBlocksAt H) :
    Anc (tr.HonestBlocksAt H) C P := by
  obtain ⟨u, ⟨v, hv, rfl, R, hR, hRr, hCR⟩, hnot⟩ :=
    Set.exists_mem_notMem_of_ncard_lt_ncard (s := K.committee s ∩ (H t)ᶜ)
      (t := AC.optimisticVoters sp A Φ s C) (by omega)
  have hvH : v.val ∈ H t := by
    by_contra hn
    exact hnot ⟨hK v hv, hn⟩
  obtain ⟨hvs, j', e', hj', hvote, rfl⟩ := hpool v hv hvH
  obtain rfl : R = P := hU.1 (hΦU hR) hPU (hRr.trans (hE _ j' e' hj' hvote hvs))
  exact Anc.mono hΦU hCR

/-- **A voter's anchor is below `D`, or on `P`'s chain above `D`**, over selected execution:
for a block `D` above genesis and every old origin and below `Q = P.parent`, at a slot-`s` vote
of a node honest at it up to `b` whose earlier slot-`s` votes by nodes honest at them name `P`.
A lock or finalized block of another slot or an older write is below an old origin; one of
slot `s` is supported by an honest earlier vote, so below `P`. -/
theorem vote_anchor_cases_with
    (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b)
    {P Q D : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (hs0 : 0 < s)
    (hPU : P ∈ tr.HonestBlocksAt H) (hPQ : P.parent = some Q.root)
    (hQU : Q ∈ tr.HonestBlocksAt H) (hDQ : Anc (tr.HonestBlocksAt H) D Q)
    (hgD : sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload ∈ tr.HonestBlocksAt H ∧
      Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) D)
    (hDold : ∀ O, OldOrigin tr H s O → Anc (tr.HonestBlocksAt H) O D)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j)) (hjb : tr.time j ≤ b)
    {ℓy : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ℓy e) (hes : e.msg.slot = s)
    (hE : ∀ x j' e', j' < j → HVoteAt tr H x j' e' → e'.msg.slot = s → e'.msg.head = P.root) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ℓy.frame (tr.time j)) P ∧
        P ∈ tr.HonestBlocksAt H) := by
  have run := facts.run
  have hU := facts.coherent
  have hm := run.time_mono
  have hΔ := sp.toParams.hΔ
  have h0 := run.time_nonneg j
  have hr := facts.acRun.upTo h0
  have hc' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j ℓy e := AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run facts.acRun hy hcy.1
  have hslj : e.msg.slot = sp.slot (tr.time j) := (castAt_spec_at run facts.acRun hy hcy).2.1
  have htj : tr.time j ≤ sp.ts s + sp.Δ := hes ▸ (cast_head_fcRoot_at run facts.acRun hy hcy).2
  have hsj : sp.slot (tr.time j) = s := hslj.symm.trans hes
  have htsj : sp.ts s ≤ tr.time j :=
    (AC.ts_le_iff_le_slot sp h0 _).2 (by rw [hsj])
  have hDP : Anc (tr.HonestBlocksAt H) D P := hDQ.tail ⟨hQU, hPU, hPQ⟩
  have finish : ∀ a, Anc (tr.HonestBlocksAt H) a P →
      Anc (tr.HonestBlocksAt H) a D ∨ (Anc (tr.HonestBlocksAt H) D a ∧
        Anc (tr.HonestBlocksAt H) a P ∧ P ∈ tr.HonestBlocksAt H) := fun a haP => by
    rcases Anc.total hU haP hDP with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, haP, hPU⟩
  have hfK : ∀ t, sp.ts s ≤ t → t ≤ tr.time j →
      2 * (K.committee s ∩ (H t)ᶜ).ncard < sp.committeeSize := fun t hst htj' => by
    have h := hBK.twoK s t (Nat.zero_le _) hst (htj'.trans hjb) (by linarith)
    rwa [hKB.hsize] at h
  have hat := anchor_tree hΦ e.readPoint (tr.time j)
  have haS := anchor_mem ℓy.frame e.readPoint (tr.time j)
  generalize AC.getAnchor sp e.readPoint ℓy.frame (tr.time j) = a at hat haS ⊢
  rcases haS with ⟨-, l', ⟨l, hl, B, hB, hBr, -, rfl⟩, hl'r⟩ | haf
  swap
  · -- the finalized block: genesis, or below an origin before the vote
    rw [Set.mem_singleton_iff.1 haf]
    have hFU := hΦU hΦ.rooted.1
    rw [frame_of_projAC_at run hy hcy.1] at hFU ⊢
    have h := ((Historical.provenance_at facts j).1 (tr.time j) h0 hjb
      (fun _ hk => hm hk.le) y hy).1
    rcases Historical.before_iff.1 h with hg | ⟨C, m, hC, hFC⟩
    · have hFG : (Node.frame (tr.state y j)).F =
          sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload := hU.1 hFU hgD.1 hg
      rw [hFG]
      exact Or.inl hgD.2
    rcases origin_before_cases run htj hsj.le hC with hO | ⟨-, x, k, CV, hkj, hx, hOp⟩
    · exact Or.inl (hFC.trans (hDold C hO))
    obtain ⟨ℓO, AO, hpt, hslc, hsel, -⟩ := id hOp
    have h34 := AC.optimisticSelect_pass hsel
    rw [hslc] at h34
    change sp.slot (tr.time k) = s at hslc
    have htk : tr.time k ≤ tr.time j := hm hkj.le
    have hrk := facts.acRun.upTo (run.time_nonneg k)
    refine finish _ (hFC.trans (optimistic_voters_below hU
      (frameIn_at run facts.acRun hx hpt.1).2 h34 (hKB.hP.2 x k ℓO AO hx hpt s)
      (hfK (tr.time k) ((AC.ts_le_iff_le_slot sp (run.time_nonneg k) _).2 (by rw [hslc])) htk)
      (fun v hv hvH => ?_) hE hPU))
    obtain ⟨hvs, j', hj', e', hv', rfl⟩ := AC.optimisticPoint_pool_voteU hrk.toU hx
      ((AC.upTo_optimisticPoint hm).mpr ⟨le_rfl, hpt⟩) hv hvH
    obtain ⟨hjt, hv'⟩ := AC.upTo_voteAt.mp hv'
    exact ⟨hvs, j', e', by omega, hVoteAt_iff.2 ⟨run.antitone hjt hvH, hv'⟩, rfl⟩
  -- a live lock block: the viable ancestor of the block of a read-point lock
  obtain rfl : a = ℓy.frame.viableAncestor B :=
    hΦ.coherent.1 hat (AC.viableAncestor_anc hΦ hB).1 hl'r.symm
  have haB : Anc (tr.HonestBlocksAt H) (ℓy.frame.viableAncestor B) B :=
    Anc.mono hΦU (AC.anc_viableAncestor _ B)
  by_cases hls : l.slot = s
  · -- a lock of slot `s`: below an optimistic selection with an honest earlier supporter
    obtain ⟨Φ', A', D', -, hΦ'U, -, h34, hpool, ⟨c, hcj, hsub⟩, L, hLU, hLr, hLD'⟩ :=
      AC.lock_origin_readPoint hr hy hc' l hl (by rw [hes, hls]; omega)
    obtain rfl : L = B := hU.1 hLU (hΦU hB) (hLr.trans hBr.symm)
    rw [hls] at h34 hsub
    have hle : ∀ q < c + 1, tr.time q ≤ tr.time j :=
      fun q hq => hm (by omega)
    refine finish _ (haB.trans (hLD'.trans (optimistic_voters_below hU hΦ'U h34
      (fun v hv => ?_) (hfK (tr.time j) htsj le_rfl) (fun v hv hvH => ?_) hE hPU)))
    · have hv' := hsub hv
      rw [Trace.upTo_state tr.projAC y (d := tr.time j) hle] at hv'
      exact hKB.hP.1 (tr.time j) y hy (c + 1) hle s v hv'
    · obtain ⟨hvs, j', hj', e', hv', rfl⟩ := hpool v (hls ▸ hv) hvH
      obtain ⟨hjt, hv'⟩ := AC.upTo_voteAt.mp hv'
      exact ⟨hvs.trans hls, j', e', hj', hVoteAt_iff.2 ⟨run.antitone hjt hvH, hv'⟩, rfl⟩
  · -- a lock of another slot: below a stored lock, below an old origin
    left
    obtain ⟨l₁, hl₁, hs₁, B₁, hB₁, hB₁r, B', hB', hB'r, hB'B₁⟩ :=
      AC.readPoint_locks_below_stored hr.localRun hy hc' (by
        change 0 < sp.slot (tr.time j)
        omega) l hl (by
        change l.slot ≠ sp.slot (tr.time j)
        rw [hsj]
        exact hls)
    obtain rfl : B' = B := hΦ.coherent.1 hB' hB (hB'r.trans hBr.symm)
    rw [Trace.upTo_state tr.projAC y (d := tr.time j) (fun q hq => hm hq.le),
      projAC_state_at run hy] at hl₁
    obtain ⟨L₁, hL₁, hL₁r, C, hC, hL₁C⟩ :=
      lock_origin_before_at run hU facts.store hjb hy l₁ hl₁
    obtain rfl : L₁ = B₁ :=
      hU.1 (mem_honestBlocksAt run hy hL₁) (hΦU hB₁) (hL₁r.trans hB₁r.symm)
    rcases origin_before_cases run htj hsj.le hC with hO | ⟨hm₁, -⟩
    · exact (haB.trans (Anc.mono hΦU hB'B₁)).trans (hL₁C.trans (hDold C hO))
    · exact absurd (hs₁.trans hm₁) hls

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

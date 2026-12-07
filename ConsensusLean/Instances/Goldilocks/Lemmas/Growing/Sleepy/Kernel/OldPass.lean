module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.ProposalRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FamilyMembers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The proposer holds the old origins, over selected execution

The selected-execution kernels of the old-origin half of `Growing/Sleepy/Service/PivotOld`:
an old origin is held by the slot's honest proposer or below its `Σ.F`, and is supported at the
votes of the previous slot. The stock versions are instances. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ini : Fin sp.n → (goldilocksNode sp).State} {ΔF : Time}

/-- Genesis is below every origin within `b`: the origin is in its writer's tree. -/
theorem genesis_anc_of_originWithin
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    {b : Time} (store : Generic.HeldStoreGeometry b tr H)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {s : Nat} (h : OriginWithin tr H C s b) :
    Anc (tr.HonestBlocksAt H) (sp.toParams.genesisBlock (goldilocksNode sp).genesisPayload) C := by
  obtain ⟨x, k, CV, hx, hkb, hO⟩ := originWithin_iff.1 h
  obtain ⟨ℓ, hc, hC⟩ : ∃ ℓ, tr.projAC.CallAt x k ℓ ∧ C ∈ ℓ.frame.tree := by
    rcases hO with hO | ⟨ℓ, A, hpt, -, hsel, -⟩
    · exact resultAt_mem_frame hO
    · exact ⟨ℓ, hpt.1, AC.optimisticSelect_mem_tree hsel⟩
  rw [frame_of_projAC_at run hx hc] at hC
  exact (genesis_anc_at store (run.time_nonneg k) hkb (fun _ hq => run.time_mono hq.le) hx
    hC.1).2

/-- **The proposer holds every old origin of label `≥ ρ`, or it is below its `Σ.F`**, under the
service from `a ≤ t_ρ` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts
from `σ₀ ≤ ρ`, given that the proposal's `Σ.F` is compatible with every origin of a label in
`[ρ, s)` (`hFc`): an old origin has a supporting vote of a slot before `s` by a node honest at it
(`honest_supporter_at`), whose head reaches the proposer when `Σ.F` is below the origin
(`proposer_accepts_head_from_with`); otherwise it is below `Σ.F`. -/
theorem proposal_holds_old_from_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (acRun : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    (store : Generic.HeldStoreGeometry b tr H) (calendar : TickCalendar labels) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {ρ : Nat} (hσρ : σ₀ ≤ ρ) (haρ : a ≤ sp.ts ρ)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    (hFc : ∀ O m, OriginWithin tr H O m b → ρ ≤ m → m < s →
      Compatible (tr.HonestBlocksAt H) ℓp.frame.F O) :
    ∀ O, OldOriginAbove tr H ρ s O →
      O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F := by
  intro O hO
  have hU := acRun.localRun.coherent
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hp hc
  obtain ⟨m, hm, hρm, hOm⟩ := hO.within_with run (hti ▸ hb)
  obtain ⟨x, j, e, hv, _, hes, Hd, hHd, hHdr, hOHd⟩ := honest_supporter_at run calendar acRun
      hKB hsync hBK
    (hσρ.trans hρm) (haρ.trans ((AC.ts_le_iff sp).2 (by exact_mod_cast hρm))) hOm
  rcases hFc O m hOm hρm hm with hFO | hOF
  · left
    have hHdt := (proposer_accepts_head_from_with run acRun hsync store hp hc hcall hd hti hb hκ hv
      (by omega) hHd hHdr (hFO.trans hOHd)).1
    exact mem_between hU hΦ hΦU hΦ.rooted.1 hHdt hFO hOHd
  · exact Or.inr hOF

/-- **The proposer holds every old origin, or it is below its `Σ.F`** (the form from `ρ = 0` and
`a = κ = 0`): `Σ.F`, on the origin chain, is compatible with every origin (S1). -/
theorem proposal_holds_old_at_with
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
    ∀ O, OldOrigin tr H s O → O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F := by
  intro O hO
  have hU := acRun.localRun.coherent
  obtain ⟨hΦ, hΦU⟩ := frameIn_at run acRun hp hc
  have h0 := run.time_nonneg i
  have hFt : ℓp.frame.F ∈ (tr.state p i).fg.tree := by
    have h := hΦ.rooted.1
    rw [frame_of_projAC_at run hp hc] at h ⊢
    exact h.1
  obtain ⟨hg, hgF⟩ := genesis_anc_at store h0 hb (fun _ hk => run.time_mono hk.le) hp hFt
  have hFc : OnOriginChainWithin tr H ℓp.frame.F b := by
    rw [frame_of_projAC_at run hp hc]
    exact (hinv.caches p i (tr.time i) h0 (fun _ hk => run.time_mono hk.le) hb hp).1
  exact proposal_holds_old_from_with run acRun (hsync.toFrom_with run) store calendar
    hKB hBK
    le_rfl (ts_natCast_nonneg 0) hp
    hc hcall hd hti hb (by rw [zero_add]; exact le_max_right _ _)
    (fun O m hOm _ _ => chain_compatible hU hinv.origins_compatible
      (hΦU hΦ.rooted.1) (originWithin_mem run hOm) hg hgF
      (genesis_anc_of_originWithin run store hOm) (onOriginChainWithin_iff.1 hFc)
      (Or.inr ⟨O, m, hOm, .refl⟩))
    O (oldOrigin_iff_above.1 hO)

/-- **The support of an old origin at the votes of slot `s − 1`**: an old origin of slot `s`
within `b ≥ t_s` of a label below `s − 1` is extended by every slot-`(s−1)` vote by a node honest
at it, at a time `≤ b` (S2); otherwise it is an optimistic origin of label `s − 1`. -/
theorem OldOrigin.support_at_with
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini) {b : Time}
    (hinv : SleepyInvariantUpTo tr H b) {s : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (hO : OldOrigin tr H s O) (hb : sp.ts s ≤ b) :
    (∀ x j e, HVoteAt tr H x j e → e.msg.slot + 1 = s → tr.time j ≤ b →
        AC.VoteExtends (tr.HonestBlocksAt H) e.msg O) ∨
      ∃ x k CV, x ∈ H (tr.time k) ∧ AC.OptimisticLockAt tr.projAC x k (s - 1) O CV := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨x, k, m, CV, hx, ⟨hR, hm⟩ | ⟨hOp, hm⟩⟩ := oldOrigin_iff.1 hO
  · have hOm : OriginWithin tr H O m b := by
      refine originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inl hR⟩
      obtain ⟨ℓ, hu, _⟩ := hR
      have ht : tr.time k = sp.ts m + 6 * sp.Δ := hu.2.2.1
      have hs : (m : Int) + 2 ≤ s := by exact_mod_cast hm
      simp only [ACParams.ts] at hb ht
      linarith only [hb, ht, hΔ, mul_le_mul_of_nonneg_left hs hΔ.le]
    exact Or.inl fun y j e hv hes hjb => hinv.vote_extends O m hOm y j e hv hjb (by omega)
  rcases Nat.lt_or_ge (m + 1) s with hlt | hge
  · have hOm : OriginWithin tr H O m b := by
      refine originWithin_iff.2 ⟨x, k, CV, hx, ?_, Or.inr hOp⟩
      obtain ⟨ℓ, A, _, hs, _⟩ := hOp
      change sp.slot (tr.time k) = m at hs
      have ht : tr.time k < sp.ts s := by
        by_contra ht
        have hle := (AC.ts_le_iff_le_slot sp (run.time_nonneg k) (s : Int)).1 (le_of_not_gt ht)
        rw [hs] at hle
        omega
      exact ht.le.trans hb
    exact Or.inl fun y j e hv hes hjb => hinv.vote_extends O m hOm y j e hv hjb (by omega)
  · exact Or.inr ⟨x, k, CV, hx, by rwa [show s - 1 = m by omega]⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

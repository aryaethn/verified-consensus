module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.LockWrite
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.GrowingPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Unlock
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the live locks at a vote

`vote_locks_compatible_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, every live
lock block is compatible with a block `B` that is compatible with every member of the healed
family within `b` of label at most `s` and that the earlier slot-`(s+1)` votes of nodes honest at
them extend, when the live locks of slot at most `s` have labels from the lock floor on. A lock of
slot at most `s` sits below the holder's own lock write of its slot (`lock_write_at`), a family
member; one of slot `s + 1` is optimistic, its voters are slot-`(s+1)` committee members (P on
the prefix through the vote), and its check is counted with `2 |K(s+1) ∩ (H t_i)ᶜ| <
committeeSize` at the vote's cut (`hBK.twoK`). -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **The live locks at a slot-`(s+1)` vote are compatible with `B`** under growing faults. -/
theorem vote_locks_compatible_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) {b : Time}
    (store : Generic.HeldStoreGeometry b tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H K σ₀ b)
    {g : Time} {rL rO s : Nat} {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) (hs₀ : σ₀ ≤ s)
    (hlive : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s →
      rL ≤ l.slot)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C j, HealedOrigin tr H g rL rO C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    ∀ L ∈ AC.liveLockBlocks sp e.readPoint.locks ℓ.frame (tr.time i),
      Compatible (tr.HonestBlocksAt H) L B := by
  have hd := hrun.time_nonneg i
  have hm := hrun.time_mono
  have hU := coherent
  have hrun' := hac.upTo hd
  have hr := hrun'.localRun
  have hcT : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hΔ := sp.toParams.hΔ
  have hsi : e.msg.slot = sp.slot (tr.time i) := (castAt_spec_at hrun hac hy hc).2.1
  have hti0 : sp.ts e.msg.slot ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp hd _).2 (by rw [hsi])
  have hti1 : tr.time i ≤ sp.ts e.msg.slot + sp.Δ :=
    (cast_head_fcRoot_at hrun hac hy hc).2
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hac hy hc.1
  -- compatibility with `B` passes to ancestors
  have down : ∀ {X Y}, Anc (tr.HonestBlocksAt H) X Y → Compatible (tr.HonestBlocksAt H) Y B →
      Compatible (tr.HonestBlocksAt H) X B := by
    rintro X Y hXY (h | h)
    · exact Or.inl (hXY.trans h)
    · exact AC.anc_total hU hXY h
  rintro L ⟨hL, l, hlm, hlL⟩
  have hlab := hlive l hlm
  obtain ⟨l₀, hl₀, B₀, hB₀, hB₀r, hlive, rfl⟩ := hlm
  have hLe : L = ℓ.frame.viableAncestor B₀ :=
    hU.1 (hΦU hL) (hΦU (AC.viableAncestor_anc hΦ hB₀).1) hlL.symm
  subst hLe
  refine down (Anc.mono hΦU (AC.anc_viableAncestor _ B₀)) ?_
  rcases le_or_gt l₀.slot s with hle | hlt
  · -- a lock of slot at most `s` sits below a stored lock, below the holder's own lock write of
    -- its slot, a family member
    obtain ⟨l₁, hl₁, hsl₁, B₁, hB₁, hB₁r, B₀', hB₀', hB₀'r, hA⟩ :=
      AC.readPoint_locks_below_stored hr hy hcT
        (show 0 < sp.slot (tr.time i) by omega) l₀ hl₀
        (show l₀.slot ≠ sp.slot (tr.time i) by omega)
    obtain rfl : B₀' = B₀ := hΦ.coherent.1 hB₀' hB₀ (hB₀'r.trans hB₀r.symm)
    rw [Trace.upTo_state tr.projAC y (fun _ hk => hm hk.le), projAC_state_at hrun hy] at hl₁
    obtain ⟨L₁, hL₁, hL₁r, D, hD, hL₁D⟩ :=
      lock_write_at hrun hac coherent store hd hib (fun _ hk => hm hk.le) hy l₁ hl₁
    have hDm : HealedOrigin tr H g rL rO D l₁.slot b :=
      HealedOrigin.of_lock (by rw [← hsl₁]; exact hlab hle) (hD.mono hib)
    obtain rfl : L₁ = B₁ := hU.1 (mem_honestBlocksAt hrun hy hL₁) (hΦU hB₁)
      (hL₁r.trans hB₁r.symm)
    exact down ((Anc.mono hΦU hA).trans hL₁D) (hBc D l₁.slot hDm (by omega)).symm
  · -- a lock of slot `s + 1` or later is optimistic, counted at the vote's cut, over earlier
    -- slot-`(s+1)` votes of nodes honest at them
    obtain ⟨Φ', A, D, -, hΦ'U, -, h34, hpool, ⟨k₀, -, hk₀⟩, L₀, hL₀, hL₀r, hL₀D⟩ :=
      AC.lock_origin_readPoint hrun' hy hcT l₀ hl₀ (by rw [hs]; push_cast; omega)
    obtain rfl : L₀ = B₀ := hU.1 hL₀ (hΦU hB₀) (hL₀r.trans hB₀r.symm)
    have hl₀s : l₀.slot = s + 1 := by
      have h := AC.readPoint_lock_slot_leU hr.toU hrun'.vstart hy hcT l₀ hl₀
      change l₀.slot ≤ sp.slot (tr.time i) at h
      omega
    have hPi := AC.CommitteePAt.upTo hm hrun.antitone hKB.hP (tr.time i)
    have hfK := hBK.twoK l₀.slot (tr.time i) (by omega) (by rw [hl₀s, ← hs]; exact hti0) hib
      (by rw [hl₀s, ← hs]; linarith)
    rw [hKB.hsize] at hfK
    refine down hL₀D
      (AC.origin_compatible hU hΦ'U K h34
        (fun _ ⟨v, hv, hvx, _⟩ => hvx ▸ hPi.1 y hy (k₀ + 1) _ v (hk₀ hv)) hfK
        fun v hv hvH => ?_)
    obtain ⟨hvs, j, hj, e', hvote, rfl⟩ := hpool v hv hvH
    obtain ⟨hjd, hvote⟩ := AC.upTo_voteAt.mp hvote
    have hvj : e'.msg.val ∈ H (tr.time j) := hrun.antitone hjd hvH
    obtain ⟨ℓ', hcj⟩ := id hvote
    have hsj : e'.msg.slot = sp.slot (tr.time j) := (castAt_spec_at hrun hac hvj hcj).2.1
    have : sp.slot (tr.time j) ≤ sp.slot (tr.time i) :=
      AC.slot_mono sp (hrun.time_nonneg j) (hm hj.le)
    exact hE _ j hj hvj e' hvote (by omega)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

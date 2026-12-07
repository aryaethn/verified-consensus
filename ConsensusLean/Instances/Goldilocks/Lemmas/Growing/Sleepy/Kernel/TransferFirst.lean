module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transport
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Growing.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Optimistic
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the first transfer step

`first_transfer_step_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, an origin
within `b` of label `s`, compatible with every member of the healed family of label at most `s`,
that the earlier slot-`(s+1)` votes of nodes honest at them extend, is extended by the vote. The
frozen witness at the vote (S3) is a premise, supplied from the origin's honest supporter
(`vote_frame_at` from genesis); the live locks compare through their writes
(`vote_locks_compatible_at`); a result or an optimistic selection transfers, counted at the
voter's cut. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **First transfer under growing faults**: an origin `C` within `b` of label `s ≥ σ₀` (its
slot count and service available) has a supporter (`honest_supporter_at`), so it is in the vote's
viable voter tree or below `fc_root` (`hframe`); below `fc_root` the vote extends `C`, otherwise a
result transfers (the writer honest at its update, the voter at its vote) and an optimistic
selection transfers with the committee counts `2 |K σ ∩ (H t_i)ᶜ| < committeeSize` at `σ = s, s + 1`
counted at the voter's cut. -/
theorem first_transfer_step_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H)) {b : Time}
    (store : Generic.HeldStoreGeometry b tr H)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs₀ : σ₀ ≤ s)
    (hsa : a + κ ≤ sp.ts s) {y : Fin sp.n}
    {i : Nat} {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b)
    (hlive : ∀ l ∈ AC.liveLocks sp e.readPoint.locks ℓ.frame (tr.time i), l.slot ≤ s →
      rL ≤ l.slot)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} (hC : OriginWithin tr H C s b)
    (hCc : ∀ C' j, HealedOrigin tr H g rL rO C' j b → j ≤ s →
      Compatible (tr.HonestBlocksAt H) C C')
    (hframe : (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg C) →
      C ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) C ℓ.frame.F)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) C) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg C := by
  have hrun' := hac
  have hΔ := sp.toParams.hΔ
  have hti0 : sp.ts e.msg.slot ≤ tr.time i :=
    (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) _).2
      (by rw [(castAt_spec_at hrun hac hy hc).2.1])
  have hti1 := (cast_head_fcRoot_at hrun hac hy hc).2
  rw [hs] at hti0 hti1
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hf := hBK.two_of_slotK hs₀ (by linarith) hib (by linarith)
  rw [hKB.hsize s] at hf
  have hf1 := hBK.twoK (s + 1) (tr.time i) (hs₀.trans (Nat.le_succ s)) hti0 hib (by linarith)
  rw [hKB.hsize (s + 1)] at hf1
  have ha : a ≤ sp.ts s := (le_add_of_nonneg_right hsync.kappa).trans hsa
  obtain ⟨x', k', e', hv', -, hs', hext'⟩ :=
    honest_supporter_at hrun calendar hac hKB hsync hBK hs₀ ha hC
  have hvf := hframe ⟨x', k', e', hv', hs', hext'⟩
  have hlocks := vote_locks_compatible_at hrun hac coherent store hKB hBK
    hy hc hs hib hs₀ hlive hCc hE
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hac hy hc.1
  rcases hvf with hv | hCf
  swap
  · obtain ⟨⟨Hd, hHd, hHdr, hfHd⟩, -⟩ := cast_head_fcRoot_at hrun hac hy hc
    exact ⟨Hd, hΦU hHd, hHdr, hCf.trans (Anc.mono hΦU hfHd)⟩
  have hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F C := Anc.mono hΦU (hΦ.rooted.2 C hv.1.1)
  obtain ⟨x, i₀, CV, hx, hi₀, hR | hO⟩ := originWithin_iff.1 hC
  · exact AC.Growing.result_transfer hrun' hx hR hy hc hs
      (writer_carry_at hrun hac hsync hsa hx (Or.inl hR) hy hc hs hib hF) (Or.inl hv) hlocks
      (result_writer_pool_at hrun hac hsync ha hx hR hi₀ hy hc hs)
  · exact AC.Growing.optimistic_transfer_stored hrun' K
      (AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hKB.hP)
      (AC.CommitteeTAt.upTo hrun.antitone (committeeTAt hKB hrun hac)) hKB.hsize hx hO
      .refl hf hf1 hy hc hs
      (writer_carry_at hrun hac hsync hsa hx (Or.inr hO) hy hc hs hib hF) (Or.inl hv) hE

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

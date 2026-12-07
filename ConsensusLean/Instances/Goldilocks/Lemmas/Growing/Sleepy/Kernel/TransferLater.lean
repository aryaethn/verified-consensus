module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.TransferLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the later transfer step

`later_transfer_step_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, a block `B`
held while honest, compatible with every member of the healed family within `b` of label at most
`s`, that every slot-`s` vote of a node honest at it extends and that the earlier slot-`(s+1)`
votes of nodes honest at them extend, is extended by the vote (the frozen witness `hframe` from a
slot-`s` voter still honest at `t_s + Δ`, `vote_locks_compatible_at`, and the batch counted at
the voter's cut, `vote_extends_of_batch_at`).

`honest_batch_carry_at` carries every slot-`s` vote of a node honest at it to the vote, each voter
its own writer, honest at its vote and at its acceptance of the head. The per-writer carry
is the node transport's `carryAt_of_writer_at`. -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)}

/-- **The batch reaches a next-slot vote** under growing faults: at a slot-`(s+1)` vote of a node
honest at its cut `i ≤ b` whose `Σ.F` is below `B`, with the service from `a` (`a + κ ≤ t_s`),
every slot-`s` vote of a node honest at it, all extending `B`, is carried; each voter is its own
writer, honest at its vote and at its acceptance of the head. -/
theorem honest_batch_carry_at {ini}
    (hrun : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {s : Nat}
    (hsa : a + κ ≤ sp.ts s)
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hall : ∀ x k e', HVoteAt tr H x k e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hF : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s
      {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s} := by
  have hU := coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hone : ∀ v ∈ {v | ∃ x j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = s},
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y i e s {v} := by
    rintro v ⟨x, k, e', hv', rfl, hvs⟩
    obtain ⟨hxk, ℓk, hck, he'⟩ := hVoteAt_iff.1 hv'
    have hk := (castAt_spec_at hrun hac hxk ⟨hck, he'⟩).2.1
    obtain ⟨⟨Hd, hHd, hHdr, -⟩, hkt⟩ := cast_head_fcRoot_at hrun hac hxk ⟨hck, he'⟩
    obtain ⟨Hv, hHv, hHvr, hBHv⟩ := hall x k e' hv' hvs
    obtain rfl : Hd = Hv :=
      hU.1 ((frameIn_at hrun hac hxk hck).2 hHd) hHv (hHdr.trans hHvr.symm)
    have hkt' : tr.time k < sp.ts s + 2 * sp.Δ := by
      rw [hvs] at hkt
      exact hkt.trans_lt (add_lt_add_of_le_of_lt le_rfl (lt_mul_of_one_lt_left hΔ (by norm_num)))
    refine carryAt_of_writer_at (w := x) hrun hac hsync hsa hy hc hs hib ?_
    rintro v rfl
    refine ⟨hvs, ⟨k, hxk, ⟨ℓk, hck, Or.inl ⟨e', he', rfl⟩⟩,
      (AC.ts_le_iff_le_slot sp (hrun.time_nonneg k) s).2 (by omega), hkt'⟩,
      Hd, hHvr, hF.trans hBHv, ?_⟩
    rcases frame_anc_accepted_at hrun hac hxk hck hHd .refl with hg | ⟨k', hk', hacc⟩
    · exact Or.inl hg
    · exact Or.inr ⟨k', hrun.antitone (hrun.time_mono hk') hxk, hacc,
        lt_of_le_of_lt (hrun.time_mono hk') hkt'⟩
  have hr := (hac.upTo hd).localRun
  have hcT : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  exact ⟨(hr.awake_of_call y hy i ℓ hcT.1).1, (castAt_spec_at hrun hac hy hc).2.2.1,
    fun v hv => (hone v hv).heads v rfl, fun v hv => (hone v hv).holds v rfl⟩

/-- **Later batch under growing faults**: a slot-`s` voter honest at `t_s + Δ` (the slot count
there, `s ≥ σ₀`) gives the frame witness (`hframe`); below `fc_root` the vote extends `B`,
otherwise the batch of every slot-`s` vote, carried and counted at the voter's cut, with the live
locks compatible with `B` (`vote_locks_compatible_at`). -/
theorem later_transfer_step_at {ini}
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
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hBc : ∀ C j, HealedOrigin tr H g rL rO C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hframe : (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) →
      B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
        Anc (tr.HonestBlocksAt H) B ℓ.frame.F)
    (hall : ∀ x k e', HVoteAt tr H x k e' → e'.msg.slot = s →
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B)
    (hE : AC.EarlierVotesExtendAt tr.projAC H (tr.HonestBlocksAt H) i (s + 1) B) :
    AC.VoteExtends (tr.HonestBlocksAt H) e.msg B := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hd := hrun.time_nonneg i
  have hti : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i := by
    have h := (castAt_spec_at hrun hac hy hc).2.1
    rw [hs] at h
    change s + 1 = sp.slot (tr.time i) at h
    exact (AC.ts_le_iff_le_slot sp hd _).2 (by exact_mod_cast h.le)
  have hts1 : sp.ts ((s + 1 : Nat) : Int) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  -- a slot-`s` voter still honest at `t_s + Δ`
  have hcount := faults_lt_voters hrun calendar hac hKB hBK
    (s := s) (d := sp.ts s + sp.Δ) hs₀ le_rfl
    (by linarith) (by linarith)
  obtain ⟨x, hx⟩ : (VotersAt tr H s (sp.ts s + sp.Δ)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro h
    rw [h, Set.ncard_empty] at hcount
    omega
  obtain ⟨-, k, e', hv, hvs⟩ := votersAt_iff.1 hx
  have hvf := hframe ⟨x, k, e', hv, hvs, hall x k e' hv hvs⟩
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun hac hy hc.1
  rcases hvf with hvB | hBf
  swap
  · obtain ⟨⟨Hd, hHd, hHdr, hfHd⟩, -⟩ := cast_head_fcRoot_at hrun hac hy hc
    exact ⟨Hd, hΦU hHd, hHdr, hBf.trans (Anc.mono hΦU hfHd)⟩
  exact vote_extends_of_batch_at hrun calendar hac hKB hBK hs₀ hy hc hs hib (Or.inl hvB)
    (fun x j e' _ hv hvs => hall x j e' hv hvs)
    (honest_batch_carry_at hrun hac coherent hsync hsa hy hc hs hib hall
      (Anc.mono hΦU (hΦ.rooted.2 B hvB.1.1)))
    (vote_locks_compatible_at hrun hac coherent store hKB hBK hy hc hs hib hs₀ hlive hBc hE)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

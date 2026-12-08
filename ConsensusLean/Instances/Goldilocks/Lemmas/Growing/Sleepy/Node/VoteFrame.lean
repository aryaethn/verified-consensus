module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameWitness
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.VoteFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Goldilocks under `Sleepy` with growing faults: the frozen witness at a vote

`vote_frame_at`: at a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, a block `B` held
while honest, compatible with every origin within `b` of label at most `s` and extended by a
slot-`s` vote of a node honest at it, is in the viable tree of the voter block tree or at or below
`fc_root`. The honest rows of the voter's tree are classified at `i` within the slot-`(s+1)`
committee `K (s+1)`: fewer than half of its members are compromised at `tr.time i`, the voter is
a member (the gate), and honest pools hold only votes of members (P). Each witnessing head is
relayed from its voter, honest at its acceptance, to the voter, honest at `i`, before the freeze
(`honest_head_frozen_at`).

The store geometry runs on the prefix through `tr.time i` for the validators honest then, under
the population half bound `2 f < n` at `tr.time i` (`vote_frame_of_witnesses`, with the frozen
witnesses as premises), once `B` is known to be in the voter's frame: `Σ.J` and `Σ.F` are compared
with `B` among the blocks held while honest, and `B` lies between `Σ.F` and a frozen witness. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- At a slot-`(s+1)` vote of a node honest at its cut `i`, the voter's restarts up to the vote were
at or before `t_s`, and the vote is cast from `t_s + 4Δ` on (`honest_vote_restarts` on the prefix
through `tr.time i`). -/
theorem honest_vote_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i :=
  SleepyKernel.honest_vote_restarts_at (goldilocks_ac_projection_from hrun hnc) hy hc hs

/-- A block above `Σ.F` accepted before the freeze is in the slot-`(s+1)` voter block tree. -/
theorem accepted_voter_tree_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) :=
  SleepyKernel.accepted_voter_tree_at (goldilocks_ac_projection_from hrun hnc)
    hy hc hs hBU hacc hFB

/-- **A head of a slot at most `s`, of a vote of a node honest at it, is in the voter block tree**
of a slot-`(s+1)` vote of a node honest at its cut `i ≤ b`, when it extends the voter's `Σ.F`
(each node honest at its own events: the head's voter at its acceptance, the voter at `i`). -/
theorem honest_head_frozen_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Z : AC.Blk sp.n (List (FG.Att sp.n))}
    (hZ : AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z)
    (hFZ : Anc (tr.HonestBlocksAt H) ℓ.frame.F Z) :
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W :=
  SleepyKernel.honest_head_frozen_at hrun stock_eventPairing
    (goldilocks_ac_projection_from hrun hnc) (honest_blocks_coherent hrun hnc)
    hsync hy hc hs hib hv hs' hZ hFZ

/-- **S3 at votes under growing faults (the frozen witness)**. -/
theorem vote_frame_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {b : Time} (_hb : 0 ≤ b) (hsync : SleepyServiceBefore tr H ΔF b)
    (hB : SleepyBoundsFrom tr H 0 b) (hBK : CommitteeBoundsFrom tr H K 0 b)
    {s : Nat} (hP : OriginsBelowUpTo tr H (s + 1) b) {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hBc : ∀ C j, OriginWithin tr H C j b → j ≤ s → Compatible (tr.HonestBlocksAt H) B C)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = s ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg B) :
    B ∈ ℓ.frame.viableTree (AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1)) ∨
      Anc (tr.HonestBlocksAt H) B ℓ.frame.F := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hf := hB.two (tr.time i) hd hib
  have hsub := upTo_subset hrun hd
  have hU := honestBlocksAt_coherent hrun hnc
  have hrun' := hrun.upTo hd
  have hnc' := hnc.upTo (tr.time i)
  have hUp := (projFG_localRun hrun' hnc').coherent
  have hst : (tr.upTo (tr.time i)).state y i = tr.state y i := RunTrace.upTo_state_of_le hm le_rfl
  have hc' : AC.CastAt (tr.upTo (tr.time i)).projAC y i ℓ e := by
    rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hΦ := frameIn_at hrun hnc hy hc.1
  have hfr := frame_of_projAC_at hrun hy hc.1
  -- the origins of the prefix of labels at most `s`, and the sources below them
  let Q : AC.Blk sp.n (List (FG.Att sp.n)) → Prop := fun C =>
    ∃ j, Compose.OriginWithin (tr.upTo (tr.time i)) (H (tr.time i)) C j (tr.time i) ∧ j ≤ s
  have hQ : ∀ C, Q C → OriginWithin tr H C s b ∨ ∃ j, OriginWithin tr H C j b ∧ j ≤ s :=
    fun C ⟨j, hC, hj⟩ => Or.inr ⟨j, (originWithin_of_upTo hrun hC).mono hib, hj⟩
  have hQU : ∀ C, Q C → C ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) :=
    fun C ⟨_, hC, _⟩ => originWithin_upTo_mem hrun hC
  have hQQ : ∀ C C', Q C → Q C' →
      Compatible ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) C C' := by
    intro C C' ⟨j, hC, hj⟩ ⟨j', hC', hj'⟩
    exact compatible_upTo hrun hnc hd (originWithin_upTo_mem hrun hC)
      (originWithin_upTo_mem hrun hC')
      (originsBelowUpTo_iff.1 hP C j C' j' (by omega) (by omega)
        ((originWithin_of_upTo hrun hC).mono hib) ((originWithin_of_upTo hrun hC').mono hib))
  have hQB : ∀ C, Q C → Compatible (tr.HonestBlocksAt H) B C := fun C ⟨j, hC, hj⟩ =>
    hBc C j ((originWithin_of_upTo hrun hC).mono hib) hj
  let G : AC.Blk sp.n (List (FG.Att sp.n)) → Prop := fun D =>
    ∃ C, Q C ∧ Anc ((tr.upTo (tr.time i)).HonestBlocks (H (tr.time i))) D C
  have hsrc : Compose.HonestRowsSourced (tr.upTo (tr.time i)) (H (tr.time i)) G y i := by
    rw [Compose.honestRowsSourced_iff]
    intro X hX a ha hav
    have hΔ := sp.toParams.hΔ
    obtain ⟨hti0, hti1⟩ := cast_time_at hrun hnc hy hc
    rw [hs] at hti0 hti1
    have hfK := hBK.twoK (s + 1) (tr.time i) (Nat.zero_le _) hti0 hib (by linarith)
    rw [hKB.hsize] at hfK
    have hyK : y ∈ K.committee (s + 1) := by
      rw [← hs]
      exact (hKB.hGate (tr.time i) hd y hy i (fun k hk => hm hk.le) _).1
        (mayVote_of_castAt_at hrun hnc hy hc)
    obtain ⟨D, -, hDs, C, j, hC, hj, hDC⟩ := vote_row_source hrun' hnc' hf K
      (by rw [RunTrace.upTo_projAC]; exact AC.CommitteePAt.upTo hm hrun.antitone hKB.hP (tr.time i))
      hKB.hsize hfK hy hyK hc' hs hX ha hav
    exact ⟨D, ⟨C, ⟨j, hC.within fun k hk => hm hk.le, hj⟩, hDC⟩, hDs⟩
  -- `Σ.J` and `Σ.F` are compatible with `B` among the blocks held while honest
  have hR := fg_reachable hrun'.toLocalRun hy i
  have hJp : ((tr.upTo (tr.time i)).state y i).fg.J ∈
      (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) :=
    ⟨y, hy, i, (Store.cache_invariants _ _ _ _ hR).2.1⟩
  rw [hst] at hJp
  have hJ : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.J B := by
    by_cases h0 : (tr.state y i).fg.hj = 0
    · have hg := justified_genesis hrun' (i := i) (by rw [hst]; exact h0) hy
      rw [hst] at hg
      rw [hg]
      exact Or.inl (honestAt_genesis_anc hrun hBU).2
    obtain ⟨-, -, D, ⟨C, hCQ, hDC⟩, hDs⟩ :=
      justified_honest_source_before hrun' hnc' hf hy hsrc (by rw [hst]; omega)
    rw [hst] at hDs
    obtain ⟨x₀, hx₀, k₀, -, -, hJD, -, -⟩ := honest_source_entry hrun' hnc' hDs hJp rfl
    have hJC : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.J C :=
      Anc.mono hsub ((hJD.mono (fg_tree_subset_honest hx₀ k₀)).trans hDC)
    rcases hQB C hCQ with h | h
    · exact Anc.total hU hJC h
    · exact Or.inl (hJC.trans h)
  have hF : Compatible (tr.HonestBlocksAt H) (tr.state y i).fg.F B := by
    have hFJ := ((Store.cache_invariants _ _ _ _ hR).2.2.1).mono
      (fg_tree_subset_honest (tr := tr.upTo (tr.time i)) hy i)
    rw [hst] at hFJ
    rcases hJ with h | h
    · exact Or.inl ((hFJ.mono hsub).trans h)
    · exact Anc.total hU (hFJ.mono hsub) h
  have hfc : Compatible (tr.HonestBlocksAt H) ℓ.frame.F B := by
    rw [hfr]
    change Compatible _ (tr.state y i).fg.F B
    exact hF
  rcases hfc with hfB | hBf
  swap
  · exact Or.inr hBf
  -- `B` lies between `Σ.F` and a frozen witness, so it is in the voter's frame
  have hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B :=
    hfB
  obtain ⟨x, k, e', hv, hs', hext⟩ := hw
  obtain ⟨W, hW, hBW⟩ := honest_head_frozen_at hrun hnc hsync hy hc hs hib hv hs'.le hext hFB
  have hBt := AC.frame_mem_of_between sp hU hΦ.1 hΦ.2 hW.1 hBW hFB
  have hBp := frame_upTo_at hrun hnc hy hc.1 hBt
  -- the store geometry on the prefix
  obtain ⟨hGG, hGB⟩ := below_tips_compatible hUp hQQ fun C hC =>
    compatible_upTo hrun hnc hd hBp (hQU C hC) (hQB C hC)
  have h := vote_frame_of_witnesses hrun' hnc' hf hy hc' hs (by rw [hst]; exact hsrc.above _) hGG
    (fun D ⟨C, ⟨j, hC, hj⟩, hDC⟩ hFD => by
      obtain ⟨x', k', e'', hv', -, hs'', Hd, hHd, hHdr, hCHd⟩ :=
        honest_supporter_at hrun hnc hKB (hsync.toFrom hrun) hBK (Nat.zero_le _)
          (ts_natCast_nonneg _) ((originWithin_of_upTo hrun hC).mono hib)
      obtain ⟨W', hW', hDW'⟩ := honest_head_frozen_at hrun hnc hsync hy hc hs hib hv'
        (by omega) ⟨Hd, hHd, hHdr, (hDC.mono hsub).trans hCHd⟩ (hFD.mono hsub)
      exact ⟨W', hW', RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd
        (frame_upTo_at hrun hnc hy hc.1 hW'.1) hDW'⟩)
    hBp hGB
    (fun _ => ⟨W, hW, RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd
      (frame_upTo_at hrun hnc hy hc.1 hW.1) hBW⟩)
  exact h.imp_right (·.mono hsub)

end Consensus.Goldilocks.Compose.Growing

end

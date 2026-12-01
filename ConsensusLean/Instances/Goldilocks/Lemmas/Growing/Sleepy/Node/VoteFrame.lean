module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.LiftFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.SourceLabels
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee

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

private theorem add_mul_delta_le {x a b : Time} (h : a ≤ b) : x + a * sp.Δ ≤ x + b * sp.Δ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h sp.toParams.hΔ.le)

/-- At a slot-`(s+1)` vote of a node honest at its cut `i`, the voter's restarts up to the vote were
at or before `t_s`, and the vote is cast from `t_s + 4Δ` on (`honest_vote_restarts` on the prefix
through `tr.time i`). -/
theorem honest_vote_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat} {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  obtain ⟨h1, h2⟩ := honest_vote_restarts (hrun.upTo (hrun.time_nonneg i)) (hnc.upTo _) hy
    (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs
  refine ⟨fun c hci hr => h1 c hci ?_, h2⟩
  rw [RunTrace.upTo_projAC]
  exact (ACTrace.upTo_restartAt (tr := _)).mpr ⟨hrun.time_mono hci, hr⟩

/-- **A head of a slot at most `s`, of a vote of a node honest at it, is accepted before the
freeze** by a slot-`(s+1)` voter honest at its cut whose `Σ.F` it extends: its voter accepted it
(or it is genesis) while honest, by `t_s + Δ`, and the service relays the acceptance to the voter
by `t_s + 2Δ`. -/
private theorem honest_head_accepted_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHd : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e'.msg.head)
    (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts s + 3 * sp.Δ) := by
  have hm := hrun.time_mono
  have hU := honestBlocksAt_coherent hrun hnc
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ', hcx, hex⟩ := hVoteAt_iff.1 hv
  -- the head is in its voter's tree, and the vote is cast by `t_m + Δ ≤ t_s + Δ`
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hkt⟩ := cast_head_fcRoot_at hrun hnc hx ⟨hcx, hex⟩
  rw [frame_of_projAC_at hrun hx hcx] at hHd't
  obtain rfl : Hd = Hd' :=
    (hU.1 (mem_honestBlocksAt hrun hx hHd't.1) hHd (hHd'r.trans hHdr.symm)).symm
  have hkt' : tr.time k ≤ sp.ts s + sp.Δ := by
    have h1 : tr.time k ≤ sp.ts (e'.msg.slot : Int) + sp.Δ := hkt
    have h2 : sp.ts (e'.msg.slot : Int) ≤ sp.ts (s : Int) := by
      unfold ACParams.ts
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs') (mul_nonneg (by norm_num) hΔ.le)
    exact h1.trans (add_le_add h2 le_rfl)
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at hrun hnc hy hc hs
  have hrs' : ∀ c ≤ i, tr.RestartAt y c → tr.time c ≤ sp.ts s := fun c hc' ⟨ℓr, hcr, hrr⟩ =>
    hrs c hc' ⟨ℓr, projAC_callAt.2 hcr, hrr⟩
  -- its voter accepted it while honest (or it is genesis), on the prefix through `tr.time k`
  have hdk := hrun.time_nonneg k
  have hstk : (tr.upTo (tr.time k)).state x k = tr.state x k := RunTrace.upTo_state_of_le hm le_rfl
  have hHdx := hHd't.1
  rw [← hstk, ← store_eq (hrun.upTo hdk) hx k] at hHdx
  rcases Store.tree_accepted (projFG_localRun (hrun.upTo hdk) (hnc.upTo _)) hx hHdx with
    hg | ⟨m, -, hA⟩
  · exact Or.inl (by rw [hg]; rfl)
  obtain ⟨hmd, hA⟩ := (RunTrace.upTo_acceptAt tr).mp (projFG_callAt.1 hA)
  have hxm : x ∈ H (tr.time m) := hrun.antitone hmd hx
  have hmt : tr.time m ≤ sp.ts s + sp.Δ := hmd.trans hkt'
  have hFy : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Hd := by
    rw [frame_of_projAC_at hrun hy hc.1] at hFHd; exact hFHd
  have hdl : ∀ c ≤ i, tr.deadline y c (tr.time m) sp.Δ ≤ sp.ts s + 2 * sp.Δ := fun c hc' => by
    have := deadline_le_of_restarts (fun k hk hr' => hrs' k (hk.trans hc') hr') (tr.time m) sp.Δ
    refine this.trans ?_
    rw [two_mul, ← add_assoc]
    exact add_le_add (max_le hmt (le_add_of_nonneg_right hΔ.le)) le_rfl
  have hdi : tr.deadline y i (tr.time m) sp.Δ ≤ tr.time i :=
    (hdl i le_rfl).trans ((add_mul_delta_le (by norm_num)).trans hti)
  -- the service relays the acceptance to `y` before `t_s + 2Δ`
  obtain ⟨k', hk'i, hAy, hk't⟩ := hsync.relay x m Hd hxm hA (hrun.time_nonneg m) y i hy
    ⟨_, projAC_callAt.1 hc.1⟩ (hdi.trans hib) hdi hFy
  have hk'd : tr.time k' ≤ tr.time i := hm hk'i
  obtain ⟨ℓy, hcy, hby, hty⟩ := accept_next (hrun.upTo (hrun.time_nonneg i)).toLocalRun hy
    ((RunTrace.upTo_acceptAt tr).mpr ⟨hk'd, hAy⟩)
  obtain ⟨-, hcy⟩ := (Trace.upTo_callAt tr).mp hcy
  have hty' : tr.time (k' + 1) = tr.time k' := hty
  have hk't' : tr.time k' < tr.deadline y k' (tr.time m) sp.Δ := hk't
  have := hdl k' hk'i
  exact Or.inr ⟨k' + 1, ⟨ℓy, projAC_callAt.2 hcy, hby⟩, by
    change tr.time (k' + 1) < _; rw [hty']
    exact hk't'.trans_le (this.trans (add_mul_delta_le (by norm_num)))⟩

/-- A block above `Σ.F` accepted before the freeze is in the slot-`(s+1)` voter block tree. -/
theorem accepted_voter_tree_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hm := hrun.time_mono
  have hd := hrun.time_nonneg i
  have hU := honestBlocksAt_coherent hrun hnc
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    linarith [(honest_vote_restarts_at hrun hnc hy hc hs).2]
  have hΦ := (frameIn_at hrun hnc hy hc.1).1
  have hBp : B ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) := by
    rcases hacc with hg | ⟨k', hk', hk't⟩
    · have hFp := frame_upTo_at hrun hnc hy hc.1 hΦ.rooted.1
      have hG := (honest_genesis_anc (hrun.upTo hd) hFp).1
      rwa [honestAt_eq_genesis hrun hU hBU hg]
    · have hk'd : tr.time k' ≤ tr.time i := hk't.le.trans hT
      have hk'' : ACTrace.AcceptAt (tr.projAC.upTo (tr.time i)) y k' B :=
        (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk'd, hk'⟩
      obtain ⟨ℓk, hck, -⟩ := hk'
      exact mem_upTo_of_frame hrun hy hk'd hck
        ((AC.accept_new sp (acRun_upTo hrun hnc hd).localRun hy hk'').1 ℓk
          ((Trace.upTo_callAt_of_le tr.projAC hk'd).mpr hck))
  exact accepted_voter_tree (hrun.upTo hd) (hnc.upTo _) hy
    (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs hBp
    (by
      rw [RunTrace.upTo_projAC]
      exact hacc.imp_right fun ⟨k', hk', hk't⟩ =>
        ⟨k', (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hk't.le.trans hT, hk'⟩, hk't⟩)
    (RunTrace.anc_upTo_of_right hrun.toLocalRun hnc hd hBp hFB)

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
    ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1), Anc (tr.HonestBlocksAt H) Z W := by
  obtain ⟨Hd, hHd, hHdr, hZHd⟩ := hZ
  have hFHd := hFZ.trans hZHd
  have hacc := honest_head_accepted_at hrun hnc hsync hy hc hs hib hv hs' hHd hHdr hFHd
  exact ⟨Hd, accepted_voter_tree_at hrun hnc hy hc hs hHd hacc hFHd, hZHd⟩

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

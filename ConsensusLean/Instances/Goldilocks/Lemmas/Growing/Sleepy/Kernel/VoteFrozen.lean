module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Order
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Frozen-tree facts in the original historical universe -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n}

theorem honest_vote_restarts_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {s : Nat} {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) :
    (∀ c ≤ i, tr.projAC.RestartAt y c → tr.time c ≤ sp.ts s) ∧
      sp.ts s + 4 * sp.Δ ≤ tr.time i := by
  obtain ⟨h1, h2⟩ := honest_vote_restarts
    (hac.upTo (hac.localRun.time_nonneg i)).localRun hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs
  exact ⟨fun c hci hr => h1 c hci
    ((ACTrace.upTo_restartAt (tr := _)).mpr ⟨hac.localRun.time_mono hci, hr⟩), h2⟩

theorem accepted_voter_tree_at
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {s : Nat} {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hacc : AC.AcceptedBefore tr.projAC y B (sp.ts s + 3 * sp.Δ))
    (hFB : Anc (tr.HonestBlocksAt H) ℓ.frame.F B) :
    B ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (s + 1) := by
  have hΔ := sp.toParams.hΔ
  have hT : sp.ts s + 3 * sp.Δ ≤ tr.time i := by
    linarith [(honest_vote_restarts_at hac hy hc hs).2]
  exact accepted_voter_tree (hac.upTo (hac.localRun.time_nonneg i)).localRun hac.vstart hy
    (AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs hBU
    (hacc.imp_right fun ⟨k, hk, hkt⟩ =>
      ⟨k, (ACTrace.upTo_acceptAt (tr := _)).mpr ⟨hkt.le.trans hT, hk⟩, hkt⟩) hFB

theorem add_mul_delta_le {x a b : Time} (h : a ≤ b) : x + a * sp.Δ ≤ x + b * sp.Δ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h sp.toParams.hΔ.le)

theorem honest_head_accepted_at
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (pairing : EventPairing labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {ΔF b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
    {y : Fin sp.n} {i : Nat} {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hy : y ∈ H (tr.time i))
    (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1) (hib : tr.time i ≤ b)
    {x : Fin sp.n} {k : Nat} {e' : AC.Em sp (List (FG.Att sp.n))} (hv : HVoteAt tr H x k e')
    (hs' : e'.msg.slot ≤ s) {Hd : AC.Blk sp.n (List (FG.Att sp.n))}
    (hHd : Hd ∈ tr.HonestBlocksAt H) (hHdr : Hd.root = e'.msg.head)
    (hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd) :
    AC.AcceptedBefore tr.projAC y Hd (sp.ts s + 3 * sp.Δ) := by
  have hm := run.time_mono
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hx, ℓ', hcx, hex⟩ := hVoteAt_iff.1 hv
  obtain ⟨⟨Hd', hHd't, hHd'r, -⟩, hkt⟩ := cast_head_fcRoot_at run hac hx ⟨hcx, hex⟩
  have hHd'U := (frameIn_at run hac hx hcx).2 hHd't
  obtain rfl : Hd = Hd' := (coherent.1 hHd'U hHd (hHd'r.trans hHdr.symm)).symm
  have hkt' : tr.time k ≤ sp.ts s + sp.Δ := by
    have ht : sp.ts (e'.msg.slot : Int) ≤ sp.ts (s : Int) := by
      change (4 * sp.Δ) * (e'.msg.slot : Int) ≤ (4 * sp.Δ) * (s : Int)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs') (by positivity)
    exact hkt.trans (add_le_add ht le_rfl)
  obtain ⟨hrs, hti⟩ := honest_vote_restarts_at hac hy hc hs
  have hrs' : ∀ c ≤ i, tr.RestartAt y c → tr.time c ≤ sp.ts s := fun c hc' ⟨ℓr, hcr, hrr⟩ =>
    hrs c hc' ⟨ℓr, projAC_callAt.2 hcr, hrr⟩
  rcases frame_anc_accepted_at run hac hx hcx hHd't .refl with hg | ⟨q, hqk, hA⟩
  · exact Or.inl hg
  obtain ⟨ℓq, hcq, hbq⟩ := hA
  have hqd : tr.time q ≤ tr.time k := hm hqk
  obtain ⟨m, hqm, hAm, hmtq⟩ := acBlock_prevWith pairing
    (run.upTo (run.time_nonneg k)).toLocalRun hx
    ((Trace.upTo_callAt _).mpr ⟨hqd, projAC_callAt.mp hcq⟩) hbq
  obtain ⟨hmd, hAm⟩ := (Trace.upTo_callAt _).mp hAm
  have hxm : x ∈ H (tr.time m) := run.antitone hmd hx
  have hmt : tr.time m ≤ sp.ts s + sp.Δ := hmd.trans hkt'
  have hFy : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Hd := by
    rw [frame_of_projAC_at run hy hc.1] at hFHd
    exact hFHd
  have hdl : ∀ c ≤ i, tr.deadline y c (tr.time m) sp.Δ ≤ sp.ts s + 2 * sp.Δ := fun c hc' => by
    have := deadline_le_of_restarts (fun k hk hr' => hrs' k (hk.trans hc') hr') (tr.time m) sp.Δ
    refine this.trans ?_
    rw [two_mul, ← add_assoc]
    exact add_le_add (max_le hmt (le_add_of_nonneg_right hΔ.le)) le_rfl
  have hdi : tr.deadline y i (tr.time m) sp.Δ ≤ tr.time i :=
    (hdl i le_rfl).trans ((add_mul_delta_le (by norm_num)).trans hti)
  obtain ⟨k', hk'i, hAy, hk't⟩ := hsync.relay x m Hd hxm hAm (run.time_nonneg m) y i hy
    ⟨_, projAC_callAt.1 hc.1⟩ (hdi.trans hib) hdi hFy
  have hk'd : tr.time k' ≤ tr.time i := hm hk'i
  obtain ⟨ℓy, hcy, hby, hty⟩ := accept_nextWith pairing
    (run.upTo (run.time_nonneg i)).toLocalRun hy
    ((Trace.upTo_callAt _).mpr ⟨hk'd, hAy⟩)
  obtain ⟨-, hcy⟩ := (Trace.upTo_callAt tr).mp hcy
  have hty' : tr.time (k' + 1) = tr.time k' := hty
  exact Or.inr ⟨k' + 1, ⟨ℓy, projAC_callAt.2 hcy, hby⟩, by
    change tr.time (k' + 1) < _
    rw [hty']
    exact hk't.trans_le ((hdl k' hk'i).trans (add_mul_delta_le (by norm_num)))⟩

theorem honest_head_frozen_at
    {law : OnBlockLaw sp.toParams (Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)}
    {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (pairing : EventPairing labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {ΔF b : Time} (hsync : SleepyServiceBefore tr H ΔF b) {s : Nat}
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
  have hacc := honest_head_accepted_at run pairing hac coherent hsync
    hy hc hs hib hv hs' hHd hHdr hFHd
  exact ⟨Hd, accepted_voter_tree_at hac hy hc hs hHd hacc hFHd, hZHd⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedWalk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- At a selected Lo vote, a preceding extending vote supplies a frozen
viable witness, directly or through the floor's supporting source. -/
theorem viable_at_vote_of_lo_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1)
    (hrq : D.r ≤ q) (hLo : ¬ HiAt tr H D.P y i)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P)
    (hw : ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot = q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) :
    AC.ViableAtVote ℓ e (q + 1) D.P := by
  have hd := D.hrun.time_nonneg i
  have hh := D.call_le_horizon y i ⟨_, projAC_callAt.mp hc.1⟩
  have ht : ∀ k < i, tr.time k ≤ tr.time i := fun _ hk => D.hrun.time_mono hk.le
  have hfr := (D.hrun.cutLaw y i _ (projAC_callAt.mp hc.1) hy).1
  have hFℓ : ℓ.frame.F = (tr.state y i).fg.F := by rw [hfr]; rfl
  have sub : (tr.state y i).fg.tree ⊆ tr.HonestBlocksAt H :=
    fun X hX => ⟨y, i, tr.time i, hd, ht, hy, hX⟩
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith [D.hr.1]
  have frozen : ∀ x k e', HVoteAt tr H x k e' → e'.msg.slot ≤ q →
      ∀ Z, AC.VoteExtends (tr.HonestBlocksAt H) e'.msg Z →
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F Z →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
        Anc (tr.HonestBlocksAt H) Z W := by
    intro x k e' hv hs' Z ⟨Hd, hHd, hHdr, hZHd⟩ hFZ
    have hFHd : Anc (tr.HonestBlocksAt H) ℓ.frame.F Hd := hFℓ ▸ hFZ.trans hZHd
    exact ⟨Hd, accepted_voter_tree_at_with D hy hc hs hHd
      (honest_head_accepted_after_at_with D hS hg hy hc hs hv hs' hHd hHdr hFHd)
      hFHd, hZHd⟩
  have hvt : ∀ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
      W ∈ (tr.state y i).fg.tree := by
    intro W hW
    have h := hW.1
    rw [hfr] at h
    exact h.1
  have hJP := J_anc_of_lo_at_with D hinv le_rfl hd hh ht hy hLo
  have hjm := D.geometry.hj_lt_hmax y i (tr.time i) hd hh ht hy
  have viab : ∀ {W}, W ∈ (tr.state y i).fg.tree →
      Anc (tr.HonestBlocksAt H) D.P W →
      (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ W.root).h →
      (tr.state y i).fg.IsViable W := by
    intro W hWt hPW hheight
    by_cases h1 : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ W.root).h
    · exact Or.inl h1
    by_cases h2 : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax
    · exact Or.inr ⟨by omega, Or.inl h2⟩
    · exact Or.inr ⟨by omega, Or.inr
        (D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ (hJP.trans hPW) hWt)⟩
  have hK2 : ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) D.P W ∧ (tr.state y i).fg.IsViable W := by
    rw [hs]
    obtain ⟨x, k, e', hv, hs', hext⟩ := hw
    obtain ⟨Hx, hHx, hPHx⟩ := frozen x k e' hv hs'.le D.P hext hFP
    have hHxt := hvt Hx hHx
    by_cases hle : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ Hx.root).h
    · exact ⟨Hx, hHx, hPHx, viab hHxt hPHx hle⟩
    obtain ⟨_, _, _, _, _, ⟨X, hX, hXh⟩, _⟩ :=
      D.geometry.cache y i (tr.time i) hd hh ht hy
    have hHx1 := (D.geometry.chain y i (tr.time i) hd hh ht hy Hx hHxt).1
    have hPHx' := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ hPHx hHxt
    have hPt : D.P ∈ (tr.state y i).fg.tree := by
      by_cases he : D.P = Hx
      · exact he ▸ hHxt
      · exact (Anc.mem hPHx' he).1
    have hPh := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hPHx').1
    have hsrc : HonestRowsSourcedBy tr H (fun S =>
        Compatible (tr.HonestBlocksAt H) S D.P ∧ ∃ x k e', HVoteAt tr H x k e' ∧
          e'.msg.slot ≤ q ∧ AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S)
        y i (tr.time i) := by
      apply honestRowsSourcedBy_iff.mpr
      intro W hW a ha hav
      obtain ⟨S, hS, x, k, hx, hki, hSt, hST⟩ :=
        honestRowsSourcedAt_iff.mp (rows_supported_at_with D hinv hy hc hs) W hW a ha hav
      exact ⟨S, hS, isHonestSourceAt_iff.mpr
        ⟨x, k, hx, fun k' hk' => D.hrun.time_mono (hk'.le.trans hki), hSt, hST⟩⟩
    obtain ⟨E, hE, _, hEh, _, S, ⟨hSP, x', k', e'', hv', hs'', hext'⟩, hSs⟩ :=
      crossing_source_with D hd hh ht hy hsrc hX
        (j := (tr.state y i).fg.hmax - 1) (by omega) (by omega)
    obtain ⟨z, kz, hz, hkz, hSt, hST⟩ := isHonestSourceAt_iff.mp hSs
    obtain ⟨⟨E', hE', hEr, hES, _, _⟩, _⟩ :=
      D.geometry.entry z kz (tr.time i) hd hh hkz hz S hSt
    have subz : (tr.state z kz).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun Z hZ => ⟨z, kz, tr.time i, hd, hkz, hz, hZ⟩
    have heq : E' = E := D.coherent.1 (subz hE') (sub hE) (hEr.trans hST)
    rw [heq] at hES
    have hESU := hES.mono subz
    have no : ¬ Anc (tr.HonestBlocksAt H) E D.P := fun h => by
      have h' := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ h hPt
      have := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ h').1
      omega
    have hPE : Anc (tr.HonestBlocksAt H) D.P E := by
      rcases hSP with h | h
      · exact False.elim (no (hESU.trans h))
      · exact (Anc.total D.coherent h hESU).resolve_right no
    have hPS := hPE.trans hESU
    obtain ⟨W, hW, hSW⟩ := frozen x' k' e'' hv' hs'' S hext' (hFP.trans hPS)
    have hWt := hvt W hW
    have hEW := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ (hESU.trans hSW) hWt
    have hWh := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hEW).1
    exact ⟨W, hW, hPS.trans hSW, viab hWt (hPS.trans hSW) (by omega)⟩
  rcases vote_viable_at_with D hy hc (hinv.caches_at_call le_rfl hy
      ⟨_, projAC_callAt.mp hc.1⟩) (Or.inl hK2) with h | h
  · exact Or.inl (hs ▸ h)
  · right
    have hr := D.acRun.upTo hd
    have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
    obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hr.localRun hy hc'.1
    have hFP' : Anc (tr.HonestBlocksAt H) ℓ.frame.F D.P := hFℓ ▸ hFP
    have hPt := AC.frame_mem_of_between sp D.coherent hΦ hΦU hΦ.rooted.1 h hFP'
    exact ProtocolBlocks.Frame.anc_tree_of_anc_U D.coherent hΦ hΦU hPt h hΦ.rooted.1

end Consensus.Goldilocks.Compose.Growing

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedWalk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Geometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedVoteViable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Ancestry
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Order
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected outage: G4 under Hi in the frozen vote domain

At a selected Hi vote (`P ≺ Σ.J`), `P` is viable at the vote without the Hi head walk (G3′,
`above_of_hi_height_with`): a frozen supported head above `P` is viable.

* top frame (`h_max = h_j + 1`): the retained crossing certificate of the justifying block at
  height `h_j` names `Σ.J` itself (its entry there), so its supported source lies above `Σ.J`,
  and the frozen head above the source has height at least `h_j` and extends `Σ.J`;
* wider frame (`h_j + 1 < h_max`): the entry of the `h_max` carrier at `h_max − 1` is higher than
  `Σ.J`, hence than `P`, so it lies above `P` (its source is compatible with `P`), and the frozen
  head above its source is at height at least `h_max − 1`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith law labels horizon tr H proposer dg ini)

include D

/-- **Selected G4 under Hi**: at a vote of slot `q + 1 ≥ r + 1` above `Σ.F` by `y` honest at its
cut `i`, with receiver service from `b₁`, a protected block strictly below `Σ.J` is viable at the
vote. -/
theorem viable_at_vote_of_hi_at_with {i : Nat} (hinv : OutageLockInvWith D i)
    {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1)
    (hrq : D.r ≤ q) (hHi : HiAt tr H D.P y i)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P) :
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
  have hjm := D.geometry.hj_lt_hmax y i (tr.time i) hd hh ht hy
  obtain ⟨hFt, hJt, -, ⟨Z, hZ, hZJ, hZj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    D.geometry.cache y i (tr.time i) hd hh ht hy
  obtain ⟨hPJ, hJP⟩ := hiAt_iff.mp hHi
  -- `Σ.J` is not genesis, so it has height `h_j ≥ 1`, at least the height of `P`
  have hPJt := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ hPJ hJt
  have hPt : D.P ∈ (tr.state y i).fg.tree := by
    by_cases he : D.P = (tr.state y i).fg.J
    · exact he ▸ hJt
    · exact (Anc.mem hPJt he).1
  have hJh : ((tr.state y i).fg.σ (tr.state y i).fg.J.root).h = (tr.state y i).fg.hj ∧
      ((tr.state y i).fg.σ (tr.state y i).fg.J.root).Th = (tr.state y i).fg.J.root := by
    rcases D.geometry.J_self_entry y i (tr.time i) hd hh ht hy with ⟨hg, -⟩ | h
    · exfalso
      rw [hg] at hPJ hJP
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hPJ with e | ⟨Y, -, e⟩
      · exact hJP (congrArg (·.root) e)
      · exact absurd e.2.2 (by simp [Params.genesisBlock])
    · exact h
  have hJ1 := (D.geometry.chain y i (tr.time i) hd hh ht hy _ hJt).1
  have hPh := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hPJt).1
  have hsrc := rows_supported_at_with D hinv hy hc hs
  -- the entry `E` named by a supported source `S` lies below `S` in the honest blocks
  have src_above : ∀ {E S : AC.Blk sp.n (List (FG.Att sp.n))} {s : Time}, 0 ≤ s →
      s ≤ tr.time i → E ∈ (tr.state y i).fg.tree →
      IsHonestSourceAt tr H S E.root s → Anc (tr.HonestBlocksAt H) E S := by
    intro E S s hs0 hst hE hSs
    obtain ⟨z, kz, hz, hkz, hSt, hST⟩ := isHonestSourceAt_iff.mp hSs
    obtain ⟨⟨E', hE', hEr, hES, _, _⟩, _⟩ :=
      D.geometry.entry z kz s hs0 (hst.trans hh) hkz hz S hSt
    have subz : (tr.state z kz).fg.tree ⊆ tr.HonestBlocksAt H :=
      fun Z hZ => ⟨z, kz, s, hs0, hkz, hz, hZ⟩
    have heq : E' = E := D.coherent.1 (subz hE') (sub hE) (hEr.trans hST)
    rw [heq] at hES
    exact hES.mono subz
  -- a frozen head above a supported source, above `P`, at least as high as `B ⪯ S`
  have head : ∀ {B S : AC.Blk sp.n (List (FG.Att sp.n))}, B ∈ (tr.state y i).fg.tree →
      Anc (tr.HonestBlocksAt H) D.P S → Anc (tr.HonestBlocksAt H) B S →
      (∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg S) →
      ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1),
        Anc (tr.HonestBlocksAt H) D.P W ∧ (tr.state y i).fg.Anc B W ∧
        ((tr.state y i).fg.σ B.root).h ≤ ((tr.state y i).fg.σ W.root).h := by
    intro B S _ hPS hBS ⟨x', k', e'', hv', hs'', hext'⟩
    obtain ⟨W, hW, hSW⟩ := frozen x' k' e'' hv' hs'' S hext' (hFP.trans hPS)
    have hWt := hvt W hW
    have hBW := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ (hBS.trans hSW) hWt
    exact ⟨W, hW, hPS.trans hSW, hBW,
      (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hBW).1⟩
  have hK2 : ∃ W ∈ AC.voterBlockTree sp e.readPoint ℓ.frame e.msg.slot,
      Anc (tr.HonestBlocksAt H) D.P W ∧ (tr.state y i).fg.IsViable W := by
    rw [hs]
    by_cases htop : (tr.state y i).fg.hmax = (tr.state y i).fg.hj + 1
    · -- top frame: the certificate of the justifying block at `h_j` names `Σ.J`
      have hZc := D.geometry.chain y i (tr.time i) hd hh ht hy Z hZ
      obtain ⟨E, hE, hEZ, hEh, hET, s₀, hs0, hst, S, ⟨-, hsup⟩, hSs⟩ :=
        crossing_source_with D hd hh ht hy hsrc hZ (j := (tr.state y i).fg.hj)
          (by omega) (by rw [← hZj]; exact hZc.2.1)
      have hEJ : E = (tr.state y i).fg.J := by
        obtain ⟨Xj, hXj, hXjr, hXjZ, -⟩ := D.geometry.J_entry y i (tr.time i) hd hh ht hy Z hZ
        obtain rfl : Xj = (tr.state y i).fg.J :=
          D.coherent.1 (sub hXj) (sub hJt) (hXjr.trans hZJ)
        have hU := D.coherent
        rcases Anc.total hU (hEZ.mono sub) (hXjZ.mono sub) with h | h
        · have hEJt := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ h hJt
          have hp := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hEJt).2
            (hJh.1.trans hEh.symm)
          exact D.coherent.1 (sub hE) (sub hJt) (hET.symm.trans (hp.symm.trans hJh.2))
        · have hJEt := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ h hE
          have hp := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ hJEt).2
            (hEh.trans hJh.1.symm)
          exact D.coherent.1 (sub hE) (sub hJt) (hET.symm.trans (hp.trans hJh.2))
      subst hEJ
      have hJS := src_above hs0 hst hE hSs
      obtain ⟨W, hW, hPW, hJW, hWh⟩ := head hE (hPJ.trans hJS) hJS hsup
      refine ⟨W, hW, hPW, ?_⟩
      by_cases h1 : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ W.root).h
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, Or.inr hJW⟩
    · -- wider frame: the `h_max` carrier's entry at `h_max − 1` is above `P`
      have hgap : (tr.state y i).fg.hj + 1 < (tr.state y i).fg.hmax := by omega
      obtain ⟨E, hE, -, hEh, -, s₀, hs0, hst, S, ⟨hSP, hsup⟩, hSs⟩ :=
        crossing_source_with D hd hh ht hy hsrc hX (j := (tr.state y i).fg.hmax - 1)
          (by omega) (by omega)
      have hES := src_above hs0 hst hE hSs
      have no : ¬ Anc (tr.HonestBlocksAt H) E D.P := fun h => by
        have h' := D.geometry.lift_anc y i (tr.time i) hd hh ht hy _ _ h hPt
        have := (D.geometry.height y i (tr.time i) hd hh ht hy _ _ h').1
        omega
      have hPE : Anc (tr.HonestBlocksAt H) D.P E := by
        rcases hSP with h | h
        · exact False.elim (no (hES.trans h))
        · exact (Anc.total D.coherent h hES).resolve_right no
      obtain ⟨W, hW, hPW, -, hWh⟩ := head hE (hPE.trans hES) hES hsup
      refine ⟨W, hW, hPW, ?_⟩
      by_cases h1 : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ W.root).h
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, Or.inl hgap⟩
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

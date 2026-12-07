module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.VoteSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Noncurrent voter locks below the proposal parent

The two clean-parent inputs are taken as hypotheses, in the form of
`ResetPremisesUpTo.clean_source_proposal_parent_before_at` and
`ResetPremisesUpTo.clean_optimistic_proposal_parent_at`, which `Kernel/VoteParent` supplies.
-/

namespace Consensus.Goldilocks.Healing.Growing.ProposalImpl

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- Run-parametric form of `vote_old_live_lock_below_parent_of_sources_at`, from
the AC run of the trace with its historical honest blocks. -/
theorem vote_old_live_lock_below_parent_of_sources_atWith {acini : Fin sp.n → AC.ACState sp.n}
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) acini)
    {u : Nat} (hR : drainTime sp a ≤ sp.ts u)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    (hparent : ∀ {x r s B}, x ∈ H (tr.time r) →
      ((∃ CV, AC.FastLockAt tr.projAC x r s B CV) ∨ AC.SlowLockAt tr.projAC x r s B) →
      cleanLabel sp a + sp.k + 2 ≤ s → s + 2 ≤ u → tr.time r ≤ b →
      Anc (tr.HonestBlocksAt H) B d.head)
    (hoptimistic : ∀ {x r s B CV}, x ∈ H (tr.time r) →
      AC.OptimisticLockAt tr.projAC x r s B CV → cleanLabel sp a + sp.k + 2 ≤ s →
      tr.time r ≤ b → u = s + 1 → Anc (tr.HonestBlocksAt H) B d.head)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {elly : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = u) (hjb : tr.time j ≤ b)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hne : l.slot ≠ u)
    (hlive : sp.slot (tr.time j) ≤ l.slot + sp.k)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ elly.frame.tree) (hLr : L.root = l.block) :
    Anc (tr.HonestBlocksAt H) (elly.frame.viableAncestor L) d.head := by
  obtain ⟨r, D, hrj, hclean, hlu, hyr, hsource, hLD⟩ :=
    vote_old_lock_source_before_atWith hac hy hcy hes hR hl hne hlive hL hLr
  have hm := hac.localRun.time_mono
  have hrb := (hm hrj.le).trans hjb
  apply hLD.trans
  by_cases hgap : l.slot + 2 ≤ u
  · exact hparent hyr hsource hclean hgap hrb
  have he : u = l.slot + 1 := by omega
  have hr := (hac.upTo (hac.localRun.time_nonneg j)).localRun
  have hcy' : AC.CastAt (tr.projAC.upTo (tr.time j)) y j elly e :=
    AC.upTo_castAt.mpr ⟨le_rfl, hcy⟩
  have htj := (Compose.cast_head_fcRoot hr hac.vstart hy hcy').2
  change tr.time j ≤ sp.ts e.msg.slot + sp.Δ at htj
  rw [hes, he] at htj
  have hrt : tr.time r ≤ tr.time j := hm hrj.le
  have hts : sp.ts (l.slot + 1 : Nat) = sp.ts l.slot + 4 * sp.Δ := by
    simp only [AC.ACParams.ts]; push_cast; ring
  have hΔ := sp.toParams.hΔ
  rcases hsource with ⟨CV, hfast⟩ | ⟨ellX, C, hupd, _⟩
  · rcases hfast with ⟨ellX, C, hupd, _⟩ | hop
    · have ht : tr.time r = sp.ts l.slot + 6 * sp.Δ := hupd.2.2.1
      rw [hts] at htj
      exfalso
      linarith
    · exact hoptimistic hyr hop hclean hrb he
  · have ht : tr.time r = sp.ts l.slot + 6 * sp.Δ := hupd.2.2.1
    rw [hts] at htj
    exfalso
    linarith

/-- A noncurrent live voter lock is below the actual parent when the two clean
source parent contracts hold. No source writer is assumed honest at the proposal. -/
theorem vote_old_live_lock_below_parent_of_sources_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u : Nat} (hR : drainTime sp a ≤ sp.ts u)
    {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    (hparent : ∀ {x r s B}, x ∈ H (tr.time r) →
      ((∃ CV, AC.FastLockAt tr.projAC x r s B CV) ∨ AC.SlowLockAt tr.projAC x r s B) →
      cleanLabel sp a + sp.k + 2 ≤ s → s + 2 ≤ u → tr.time r ≤ b →
      Anc (tr.HonestBlocksAt H) B d.head)
    (hoptimistic : ∀ {x r s B CV}, x ∈ H (tr.time r) →
      AC.OptimisticLockAt tr.projAC x r s B CV → cleanLabel sp a + sp.k + 2 ≤ s →
      tr.time r ≤ b → u = s + 1 → Anc (tr.HonestBlocksAt H) B d.head)
    {y : Fin sp.n} {j : Nat} (hy : y ∈ H (tr.time j))
    {elly : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j elly e) (hes : e.msg.slot = u) (hjb : tr.time j ≤ b)
    {l : AC.Lock} (hl : l ∈ e.readPoint.locks) (hne : l.slot ≠ u)
    (hlive : sp.slot (tr.time j) ≤ l.slot + sp.k)
    {L : AC.Blk sp.n (List (FG.Att sp.n))} (hL : L ∈ elly.frame.tree) (hLr : L.root = l.block) :
    Anc (tr.HonestBlocksAt H) (elly.frame.viableAncestor L) d.head :=
  vote_old_live_lock_below_parent_of_sources_atWith
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) hR hparent hoptimistic
    hy hcy hes hjb hl hne hlive hL hLr

end Consensus.Goldilocks.Healing.Growing.ProposalImpl

end

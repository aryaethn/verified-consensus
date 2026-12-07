module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RootBound
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetSource
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.VoteAnchor

public section

/-! # Honest-cast anchors relative to the old-source pivot -/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- A current-slot lock has an earlier supporter honest at that vote's own cut;
other live locks and the finalized root are bounded by the supplied historical pivot. -/
theorem reset_vote_anchor_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {u j : Nat} {P Q D : AC.Blk sp.n (List (FG.Att sp.n))}
    (hPU : P ∈ tr.HonestBlocksAt H) (hR : drainTime sp a ≤ sp.ts u)
    (hPQ : P.parent = some Q.root) (hQU : Q ∈ tr.HonestBlocksAt H)
    (hDQ : Anc (tr.HonestBlocksAt H) D Q) (hDU : D ∈ tr.HonestBlocksAt H)
    (hDold : ∀ x r l O, HighOrigin tr H g x r l O → tr.time r < sp.ts u → tr.time r ≤ b →
      Anc (tr.HonestBlocksAt H) O D)
    (hDcov : HighSourceCover tr H g a b → ∀ C s, HealedMemberBefore tr H g a b C s j → s < u →
      Anc (tr.HonestBlocksAt H) C D)
    {y : Fin sp.n} (hy : y ∈ H (tr.time j))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hcy : AC.CastAt tr.projAC y j ell e) (hes : e.msg.slot = u) (hjb : tr.time j ≤ b)
    (hE : ∀ x j' e', x ∈ H (tr.time j') → j' < j → AC.VoteAt tr.projAC x j' e' →
      e'.msg.slot = u → e'.msg.head = P.root)
    (hlocks : ∀ l ∈ e.readPoint.locks, l.slot ≠ u →
      sp.slot (tr.time j) ≤ l.slot + sp.k →
      ∀ L ∈ ell.frame.tree, L.root = l.block →
        Anc (tr.HonestBlocksAt H) (ell.frame.viableAncestor L) Q) :
    Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) D ∨
      (Anc (tr.HonestBlocksAt H) D (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) ∧
        Anc (tr.HonestBlocksAt H) (AC.getAnchor sp e.readPoint ell.frame (tr.time j)) P) := by
  have hrun := Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl
  have hr := hrun.upTo (hp.run.time_nonneg j)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hcy)
  have hgu : AC.gbar g ≤ sp.ts u := hp.gbar_le_ts_of_clean_at (by
    rw [Healing.drainTime_eq] at hR
    have := (AC.ts_le_iff sp).1 hR
    rw [Healing.cleanLabel_eq]
    push_cast at this
    omega)
  have hub : sp.ts u ≤ b := by
    have h := (AC.castAt_specU hr.localRun.toU hy hc').2.1
    have hsl : sp.slot (tr.time j) = u := by rw [← hes]; exact h.symm
    exact ((AC.ts_le_iff_le_slot sp (hp.run.time_nonneg j) u).2
      (by exact_mod_cast hsl.ge)).trans hjb
  have hfin : Anc (tr.HonestBlocksAt H) ell.frame.F D := by
    rw [Outcome.frame_of_call hp.run hy hcy.1]
    exact hp.reset_vote_finality_below_bound_at hR hDU hDold hDcov hy hcy hes hjb
  exact Outcome.vote_anchor_cases_of hrun hp.committeeFacts.hP hp.committee_pos hPU hPQ hQU hDQ
    hy hcy hes (Outcome.frame_realized hp.run hy hcy.1) (Outcome.frame_tree_subset hp.run hy hcy.1)
    hfin (hp.committee_cs2_at hgu hub (hp.run.time_nonneg j) hjb) hE hlocks

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

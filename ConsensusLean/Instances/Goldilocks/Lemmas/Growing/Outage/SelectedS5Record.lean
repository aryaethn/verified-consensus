module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedRecord
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedGate
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedS5Count
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Compose.Growing
open AC (ACParams Payload Vote)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- The first restored update establishes a record above the protected prefix
at every later bounded honest read. -/
theorem record_above_of_update_r_by_with
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInvWith D i) {w : Fin sp.n} {c : Nat} (hw : w ∈ H (tr.time c))
    {ell : ACLabel (AC.goldilocksAC sp (List (FG.Att sp.n)))}
    (hu : AC.UpdateAt tr.projAC w c D.r ell)
    {i : Nat} {t : Time} (hci : c < i) (ht0 : 0 ≤ t) (hth : t ≤ horizon)
    (hit : ∀ k < i, tr.time k ≤ t) (hwt : w ∈ H t) :
    Anc (tr.HonestBlocksAt H) D.P
      ((AC.lookup (Node.frame (tr.state w i)) (tr.state w i).ac.latestConfirmed).getD
        (Node.frame (tr.state w i)).F) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hfr := (D.hrun.cutLaw w c _ (projAC_callAt.mp hu.1) hw).1
  have ht : tr.time c = sp.ts D.r + 6 * sp.Δ := hu.2.2.1
  by_cases hPF : Anc (tr.HonestBlocksAt H) D.P (tr.state w c).fg.F
  · have hΦ := D.geometry.frameOK w i t ht0 hth hit hwt
    have hΦU : (Node.frame (tr.state w i)).tree ⊆ tr.HonestBlocksAt H :=
      fun Z hZ => ⟨w, i, t, ht0, hit, hwt, hZ.1⟩
    have hPF' : Anc (tr.HonestBlocksAt H) D.P (Node.frame (tr.state w i)).F :=
      hPF.trans (D.geometry.F_mono w i t ht0 hth hit hwt c hci.le)
    cases he : AC.lookup (Node.frame (tr.state w i)) (tr.state w i).ac.latestConfirmed with
    | none => exact hPF'
    | some E =>
      obtain ⟨hEt, _⟩ := AC.lookup_eq_some he
      exact hPF'.trans ((hΦ.rooted.2 E hEt).mono hΦU)
  have hFP : Anc (tr.HonestBlocksAt H) ell.frame.F D.P := by
    rw [hfr]
    exact ((hinv c).caches_at_call le_rfl hw ⟨_, projAC_callAt.mp hu.1⟩).1.resolve_right hPF
  have hcallc : ∃ x k, x ∈ H (tr.time k) ∧ tr.IsCall x k ∧ tr.time c ≤ tr.time k :=
    ⟨w, c, hw, ⟨_, projAC_callAt.mp hu.1⟩, le_rfl⟩
  have hcz : tr.time c ≤ D.z := by
    have := ts_le_ts (sp := sp) D.hrk.2
    exact D.hzc _ (by linarith) hcallc
  have hmaj := restored_majority_at_r_at_with D hinv
    (show ∃ x k, x ∈ H (tr.time k) ∧ tr.IsCall x k ∧ sp.ts D.r + sp.Δ ≤ tr.time k from
      ⟨w, c, hw, ⟨_, projAC_callAt.mp hu.1⟩, by linarith⟩) (tr.time c) hcz
  obtain ⟨⟨C, CV, hR⟩, hall⟩ := gate_result_extends_at_with D hw (hS w) hu D.hr.1 hmaj hFP
  exact record_above_from_at_with D hinv hu hR le_rfl (hall C CV hR) hci ht0 hth hit hwt

end Consensus.Goldilocks.Compose.Growing

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Restored holders are ready one delay into the restored slot -/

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

/-- A restored holder is awake and joined one delay into the restored slot, once some honest
call happens by then. -/
theorem restored_holder_ready {x : Fin sp.n} (hx : x ∈ D.A₀)
    (hcall : ∃ y i, y ∈ H (tr.time i) ∧ tr.IsCall y i ∧
      sp.ts D.r + sp.Δ ≤ tr.time i) :
    tr.awake x (sp.ts D.r + sp.Δ) ∧ AC.JoinedAt tr.projAC x (sp.ts D.r + sp.Δ) := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hrk := D.hrk
  have hj := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r - 1 by omega)
  have hmK := ts_le_ts (sp := sp) hrk.2
  have hm1 : sp.ts (D.r - 1 : Nat) + 4 * sp.Δ = sp.ts D.r := by
    simp only [ACParams.ts]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hz := D.hzc (sp.ts D.r + sp.Δ) (by linarith) hcall
  refine ⟨D.hA₀awake x hx _ (by linarith [D.ha]) hz, ?_⟩
  apply (Compose.projAC_joinedAt_iff D.hrun.time_nonneg x _).mp
  intro k hk hkt
  have hslot : sp.slot (sp.ts D.r + sp.Δ) = D.r :=
    AC.slot_of_mem sp D.r (by linarith) (by simp only [ACParams.ts]; push_cast; linarith)
  change 0 < sp.slot (sp.ts D.r + sp.Δ) ∧
    tr.time k ≤ sp.toParams.slotTime (sp.slot (sp.ts D.r + sp.Δ) - 1)
  rw [hslot, sp.slotTime_eq]
  refine ⟨by omega, ?_⟩
  have := (D.hA₀join x hx k hk (hkt.trans hz)).trans D.ha
  have h' : sp.ts (D.r - 1 : Nat) = 4 * sp.Δ * ((D.r - 1 : Nat) : Int) := rfl
  rw [← h']
  linarith

end Consensus.Goldilocks.Compose.Growing
end

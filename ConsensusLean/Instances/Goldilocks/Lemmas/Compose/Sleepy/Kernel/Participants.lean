module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Restarts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.SideCount
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Shared participation from a timely native AC vote -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams)

/-- The forwarding argument depends on the AC execution and an actual vote, not
on how a tick calendar produced that vote. -/
theorem participant_of_vote {sp : ACParams} {FGP : Type}
    {tr : AC.GTrace sp FGP} {H : Set (Fin sp.n)} {U : Set (AC.Blk sp.n FGP)} {ini}
    (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U tr ini)
    {a b : Time} (hsync : AC.ServiceWindowBefore H U a b tr) {s : Nat}
    (ha : a ≤ sp.ts s) {X : Fin sp.n} (hX : X ∈ H) {r : Nat}
    {ellX : ACLabel (AC.goldilocksAC sp FGP)} (hu : AC.UpdateAt tr X r s ellX)
    (hrb : tr.time r ≤ b) {y : Fin sp.n} (hy : y ∈ H)
    {k : Nat} {e : AC.Em sp FGP} (hv : AC.VoteAt tr y k e)
    (hes : e.msg.slot = s) (hk : tr.time k ≤ sp.ts s + sp.Δ) :
    y ∈ AC.voters {v | v ∈ (tr.state X r).pool s} := by
  have hΔ := sp.toParams.hΔ
  obtain ⟨ell, hc, he⟩ := hv
  obtain ⟨hval, hslot, _, _⟩ := AC.castAt_specU hr.toU hy ⟨hc, he⟩
  have hsk : sp.ts s ≤ tr.time k :=
    (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) s).mpr (by omega)
  have ht : tr.time r = sp.ts s + 6 * sp.Δ := hu.2.2.1
  have hdl : tr.time k + sp.Δ ≤ tr.time r := by linarith
  have hts : sp.ts (s + 1 : Nat) = sp.ts s + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  have hback := AC.sync_window_before_forward hr hsync hy
    ⟨ell, hc, Or.inl ⟨e, he, rfl⟩⟩ (ha.trans hsk) (hdl.trans hrb) hX hu.1
    (fun q hqr hrest => (Compose.update_restarts hr hX hu q hqr hrest).trans hsk) hdl
    (fun t h1 h2 => by
      have hslot : sp.slot t = s := AC.slot_of_mem sp s (hsk.trans h1) (by
        rw [hts]; linarith)
      rw [hes, hslot]
      omega)
  rw [hes] at hback
  rw [← hval]
  exact AC.voter_of_backed hback

end Consensus.Goldilocks.Compose.Growing.SleepyKernel

end

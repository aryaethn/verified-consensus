module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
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

/-- A selected honest slot vote precedes every cut in the next slot. -/
theorem vote_cut_lt_with
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) {s : Nat} (hes : e.msg.slot = s)
    {i : Nat} (hi : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i) :
    tr.time j < sp.ts ((s + 1 : Nat) : Int) ∧ j < i := by
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.mp hv
  have hr := D.acRun.upTo (D.hrun.time_nonneg j)
  have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
  have h := (AC.castAt_specU hr.localRun.toU hx hc').2.1
  rw [hes] at h
  change s = sp.slot (tr.time j) at h
  have hlt : tr.time j < sp.ts ((s + 1 : Nat) : Int) := lt_of_not_ge fun hge => by
    have := (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg j) _).mp hge
    omega
  exact ⟨hlt, lt_of_not_ge fun hij =>
    absurd (D.hrun.time_mono hij) (not_le.mpr (hlt.trans_le hi))⟩

/-- The selected committee tick supplies enough still-honest voters at one
charge cut; no fixed-population FG budget is used. -/
theorem faults_lt_voters_with
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H D.K σ₀ b)
    {s : Nat} {d : Time} (hs : σ₀ ≤ s) (h1 : sp.ts s + sp.Δ ≤ d)
    (hdb : d ≤ b) (h6 : d ≤ sp.ts s + 6 * sp.Δ) :
    (D.K.committee s ∩ (H d)ᶜ).ncard < (VotersAt tr H s d).ncard := by
  refine (hBK.slotK s d hs h1 hdb h6).trans_le
    (Set.ncard_le_ncard (fun y ⟨hyK, hyH, hyw⟩ => ?_) (Set.toFinite _))
  obtain ⟨k, e, hv, hes, _⟩ := vote_of_awake_joined_at_with D
    (D.hrun.antitone h1 hyH) hyK hyw.1 hyw.2
  exact votersAt_iff.mpr ⟨hyH, k, e, hv, hes⟩

end Consensus.Goldilocks.Compose.Growing

end

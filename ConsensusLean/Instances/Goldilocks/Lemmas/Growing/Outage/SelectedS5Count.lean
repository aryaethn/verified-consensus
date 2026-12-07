module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Regimes
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.UpTo
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Selected extending majority at the first restored label

The AC committee count is charged at the window end. Selected FG certificate
weights play no role in this restored-vote count.
-/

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

private theorem restored_holder_ready {x : Fin sp.n} (hx : x ∈ D.A₀)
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

/-- The restored slot has an extending majority at every charge through the
window end, from the all-cut invariant and actual selected AC ticks. -/
theorem restored_majority_at_r_at_with
    (hinv : ∀ i, OutageLockInvWith D i)
    (hcall : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
      sp.ts D.r + sp.Δ ≤ tr.time i) :
    ∀ d ≤ D.z, ExtendingMajorityAt tr H D.K D.P D.r d := by
  have hσ := D.hσ
  have hrk := D.hrk
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have ha := D.ha
  have hslot : D.σ < D.r ∧ D.r ≤ D.j₀ + sp.k := ⟨by omega, hrk.2⟩
  have hrK := ts_le_ts (sp := sp) hrk.2
  have hjr := ts_le_ts (sp := sp) (show D.j₀ ≤ D.r by omega)
  have hrz : sp.ts D.r + sp.Δ ≤ D.z := D.hzc _ (by linarith) hcall
  have hmaj : ExtendingMajorityAt tr H D.K D.P D.r D.z := by
    rw [extendingMajorityAt_iff]
    have hA : D.K.committee D.r ∩ D.A₀ ⊆ ExtendingCastersAt tr H D.P D.r D.z := by
      intro x hx
      obtain ⟨haw, hjn⟩ := restored_holder_ready D hx.2 hcall
      have hxr : x ∈ H (sp.ts D.r + sp.Δ) := D.hrun.antitone hrz (D.hA₀ hx.2)
      obtain ⟨k, e, hv, hs, -⟩ := vote_of_awake_joined_at_with D hxr hx.1 haw hjn
      exact extendingCastersAt_iff.2 ⟨D.hA₀ hx.2, k, e, hv, hs,
        (hinv (k + 1)).votes x k (Nat.lt_succ_self k) e hv (hs ▸ hslot.1) (hs ▸ hslot.2)
          (Or.inr hx.2)⟩
    have hO : D.K.committee D.r ∩ OpponentsAt tr H D.P D.r D.z ⊆
        D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W) := by
      rintro x ⟨hxK, hx⟩
      refine ⟨hxK, ?_⟩
      rcases opponentsAt_iff.1 hx with hx | ⟨hxz, k, e, hv, hs, hne⟩
      · exact Or.inl hx
      obtain ⟨hxk, ℓ, hc⟩ := hVoteAt_iff.mp hv
      have hr := D.acRun.upTo (D.hrun.time_nonneg k)
      have hc' := AC.upTo_castAt.mpr (And.intro le_rfl hc)
      have hsl := (AC.castAt_specU hr.localRun.toU hxk hc').2.1
      change e.msg.slot = sp.slot (tr.time k) at hsl
      have hts : sp.ts e.msg.slot ≤ tr.time k := by
        rw [hsl]
        exact (AC.ts_le_iff_le_slot sp (D.hrun.time_nonneg k) _).mpr le_rfl
      have hte := (Compose.cast_head_fcRoot hr.localRun hr.vstart hxk hc').2
      change tr.time k ≤ sp.ts e.msg.slot + sp.Δ at hte
      rw [hs] at hts hte
      have hcallk : tr.IsCall x k := ⟨_, projAC_callAt.mp hc.1⟩
      have hz := D.hzc (tr.time k) (by linarith) ⟨x, k, hxk, hcallk, le_rfl⟩
      have haw := D.hrun.awake_of_call x k hxk hcallk
      rcases D.hawake x (tr.time k) (by linarith) hz hxz haw with hA₀ | hW
      · exact absurd ((hinv (k + 1)).votes x k (Nat.lt_succ_self k) e hv (hs ▸ hslot.1)
          (hs ▸ hslot.2) (Or.inr hA₀)) hne
      · exact Or.inr hW
    exact (Set.ncard_le_ncard hO (Set.toFinite _)).trans_lt
      ((D.hopponentsK D.r (by omega) hrk.2
        (by obtain ⟨x, i, hx, hc, ht⟩ := hcall
            exact ⟨x, i, hx, hc, by linarith⟩)).trans_le
        (Set.ncard_le_ncard hA (Set.toFinite _)))
  exact fun d hd => hmaj.anti_time D.hrun.antitone hd

end Consensus.Goldilocks.Compose.Growing

end

module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Adopt
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Batch
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Views
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy`: the update at `t_s + 6Δ`

`update_of_awake_joined`: an honest validator awake and joined at `t_s + 6Δ` runs the update of
slot `s` there; its tick at that public time starts with `ac_on_tick`, joined. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n}

/-- **An honest validator awake and joined at `t_s + 6Δ` runs the update of slot `s`** there: its
tick at that public time starts with `ac_on_tick`, joined. -/
theorem update_of_awake_joined {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
    {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {x : Fin sp.n} (hx : x ∈ H) {s : Nat} (hw : tr.awake x (sp.ts s + 6 * sp.Δ))
    (hj : tr.JoinedAt x (sp.ts s + 6 * sp.Δ)) :
    ∃ k ℓ, AC.UpdateAt tr.projAC x k s ℓ := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have h0 : (0 : Time) ≤ sp.ts s := by
    simp only [ACParams.ts]
    exact mul_nonneg (by linarith) (Int.natCast_nonneg s)
  obtain ⟨j, c, fgDue, hj'⟩ := hrun.tick_of_awake x hx _ (by linarith)
    (show sp.toParams.IsPublic _ from Dvd.intro (4 * (s : Int) + 6)
      (by simp only [ACParams.ts]; ring)) hw
  obtain ⟨ℓ, hcall, ⟨hn0, hl⟩, ht0⟩ :=
    tick_first_cut (A := goldilocksNode sp) (tr := tr) proposer dg x hj'
  have hnr : ¬ tr.RestartAt x j := by
    rintro ⟨ℓ', ⟨-, hl'⟩, hr'⟩
    have h := hl'.symm.trans hl
    injection h with h
    injection h with h
    rw [h, hcall] at hr'
    cases hr'
  have htj : tr.projAC.time j = sp.ts s + 6 * sp.Δ := ht0
  refine ⟨j, ℓ, ⟨hn0, by simp [RunTrace.projAC, hl, RunTrace.acLabel]⟩, hcall, htj, ?_⟩
  rw [projAC_state hrun.toLocalRun hx j, htj]
  exact ((joined_projection_from hrun hx _).2.1 j ⟨_, hn0, hl⟩ hnr ht0).1 hj

end Consensus.Goldilocks.Compose

end

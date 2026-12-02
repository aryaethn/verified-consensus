module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

/-- Pairing an envelope receipt with a sample at its own time suffices for the strict
service deadline, even when the requested start is later than the receipt. -/
theorem service_of_paired (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (paired : ∀ v B P e, P.Binds B id → (P, e) ∈ (Reads.atCut (ep := ep) ⟨E, ρ⟩ v
      ρ.events.length).node.ac.envelopes →
      ∃ i ≤ ρ.events.length, ρ.cutTime i = e ∧
        (P, e) ∈ (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac.envelopes ∧
        ∃ u ≤ e, (payloadId B, u) ∈ Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac)
    (sampleMono : ∀ v i j, i ≤ j → j ≤ ρ.events.length →
      Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v i).node.ac ⊆
        Reads.samples (Reads.atCut (ep := ep) ⟨E, ρ⟩ v j).node.ac) :
    ServiceR ⟨E, ρ⟩ (ReleasedPayload ⟨E, ρ⟩) := by
  refine ⟨?_, fun _ _ _ h htu _ => h.mono htu, ?_⟩
  · intro v B P o t _ _ hB hR ho _
    exact ReleasedPayload.intro_release hR ho (payloadId_of_binds hB).symm le_rfl
  · intro B P e₀ t v w hB _ hw
    dsimp only
    intro hP _ hd hh ha
    let z := max (max t w) e₀
    let d := if e₀ < max t w + E.ΔAC then max t w + E.ΔAC else e₀ + E.ΔAC
    have hzd : z < d := by
      have hΔ := E.ΔAC_pos
      dsimp only [z, d, Time] at hΔ ⊢
      split <;> omega
    have hwz : w ≤ z := (le_max_right t w).trans (le_max_left ..)
    have hz0 := hw.trans hwz
    have hzh : z ≤ ρ.horizon := hzd.le.trans hd
    have hhonest : ρ.point.HonestAt v z := fun hf => hh (ρ.faultyAt_mono hzd.le hf)
    have htick := hv.tick_total v z hz0 hzh hhonest (ha z hwz hzd.le)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp htick
    have hk' : k + 1 ≤ ρ.events.length := (List.getElem?_eq_some_iff.mp hk).1
    have hcut : ρ.cutTime (k + 1) = z := by simp only [Run.cutTime, hk, Event.time]
    obtain ⟨i, hi, he, hP', u, hu, hs⟩ := paired v B P e₀ hB hP
    let j := max i (k + 1)
    have hij : i ≤ j := le_max_left ..
    have hkj : k + 1 ≤ j := le_max_right ..
    have hj : j ≤ ρ.events.length := max_le hi hk'
    have hez : e₀ ≤ z := le_max_right ..
    have hjz : ρ.cutTime j = z := by
      rcases le_total i (k + 1) with hi' | hi'
      · simpa only [j, max_eq_right hi'] using hcut
      · have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace ⟨E, ρ⟩ hv
        have hle : ρ.cutTime (k + 1) ≤ ρ.cutTime i := hm.cutTime_mono _ _ hi' hi
        simpa only [j, max_eq_left hi', he] using (le_antisymm hez (hcut ▸ he ▸ hle))
    refine ⟨j, hj, le_of_eq hjz.symm, hjz ▸ hzd, envelope_mono ρ hv v hij hj hP', ?_⟩
    exact ⟨u, hu.trans (hez.trans_eq hjz.symm), sampleMono v i j hij hj hs⟩

end Consensus.EpbsGoldilocks

end

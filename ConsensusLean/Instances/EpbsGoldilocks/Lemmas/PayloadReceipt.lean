module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Payload receipt meets the sampling deadline

A node's payload stamps are its envelope receipts: receiving an envelope stamps its slot, root
and data, and stamps persist. So a node holding a binding envelope first at `e₀` holds the stamp
from the receipt cut on, and the sampling deadline of `ServiceR` holds on every valid run, for
every availability predicate: before `e₀` the deadline asks nothing, and when the window starts
after `e₀` the reader's awake tick at its start is a witnessing cut. -/

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **The sampling deadline holds on every valid run**, whatever the availability predicate. -/
theorem sampleDeadline_of_valid {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (avail : PayloadId → Time → Prop) : SampleDeadline r avail := by
  intro B P e₀ t v w hb _ hw b envelopes he₀ _ a d hd hon haw
  have hΔ := r.1.ΔAC_pos
  have hm := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  obtain ⟨i₀, hi₀, ht₀, hP₀⟩ := envelope_receipt_cut r.2 hv v le_rfl he₀
  obtain ⟨u, hu⟩ := envelope_stamped r.2 hv v (hi₀.trans le_rfl) _ hP₀
  have hbP : b = (P, e₀).1.stampId := (payloadId_of_binds hb).trans (envelopePayload_eq P)
  -- Every later cut holds the envelope and the stamp, recorded no later than the cut.
  have at_cut : ∀ i, i₀ ≤ i → i ≤ r.2.events.length →
      (P, e₀) ∈ (Reads.atCut r v i).node.ac.envelopes ∧
        ∃ receipt ≤ r.2.cutTime i, (b, receipt) ∈ Reads.samples (Reads.atCut r v i).node.ac := by
    intro i hi hil
    have hs : (b, u) ∈ Reads.samples (Reads.atCut r v i).node.ac :=
      samples_mono r.2 v hi (hbP ▸ hu)
    exact ⟨envelope_mono r.2 hv v hi hil hP₀, u, sample_time_le_cut r.2 hv v hil hs, hs⟩
  by_cases hc : a ≤ e₀
  · refine ⟨i₀, hi₀, ?_, ?_, at_cut i₀ le_rfl hi₀⟩
    · rw [ht₀]; exact max_le hc le_rfl
    · rw [ht₀]
      simp only [d]
      split_ifs <;> linarith
  · push Not at hc
    have hd' : d = a + r.1.ΔAC := ite_eq_left (by linarith)
    have ha0 : 0 ≤ a := hw.trans (le_max_right t w)
    have had : a ≤ d := by rw [hd']; linarith
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
      (hv.tick_total v a ha0 (had.trans hd) (fun hf => hon (r.2.faultyAt_mono had hf))
        (haw a (le_max_right t w) had))
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have hta : r.2.cutTime (j + 1) = a := by simp only [Run.cutTime, hj, Event.time]
    have hij : i₀ ≤ j + 1 := by
      by_contra hn
      have : r.2.cutTime (j + 1) ≤ r.2.cutTime i₀ := hm.cutTime_mono (j + 1) i₀ (by omega) hi₀
      rw [hta, ht₀] at this
      linarith
    refine ⟨j + 1, hjl, ?_, ?_, at_cut (j + 1) hij hjl⟩
    · rw [hta]; exact max_le le_rfl hc.le
    · rw [hta, hd']; linarith

/-- **Sample relay holds on every valid run.** -/
theorem sampleRelay_of_valid {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) :
    SampleRelay r :=
  sampleDeadline_of_valid hv _

/-- **Every valid run is relayed** at availability read off honest payload stamps. -/
theorem relayed_of_valid {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) :
    Relayed r (availFromSamples r) :=
  (sampleRelay_of_valid hv).relayed

end Consensus.EpbsGoldilocks

end

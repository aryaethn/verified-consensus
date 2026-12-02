module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

open Model

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}

private theorem samples_release {p : Public} (L : Family.Local ep p) :
    (Family.release L).node.ac.observations = L.node.ac.observations := by
  simp only [Family.release]
  split <;> rfl

private theorem samples_retry {p : Public} (k : Nat) (L : Family.Local ep p) :
    L.node.ac.observations ⊆ (Family.retry k L).node.ac.observations := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      let U := {L with pending := L.pending.erase e}
      have h := observations_ingest U e.1 e.2
      apply List.Subset.trans _ (ih _)
      rw [samples_release (Family.ingest U e.1 e.2)]
      exact h

set_option backward.isDefEq.respectTransparency false in
private theorem samples_recordOwn {p : Public} (L : Family.Local ep p) (o : Wire.Object p.n) (ds) :
    L.node.ac.observations ⊆ (Family.recordOwn L o ds).node.ac.observations := by
  classical
  let U := Family.release (Family.ingest L o ds)
  have h : L.node.ac.observations ⊆ (Family.retry U.pending.length U).node.ac.observations :=
    List.Subset.trans ((samples_release (Family.ingest L o ds)).symm ▸ observations_ingest L o ds)
      (samples_retry _ U)
  simp only [Family.recordOwn]
  cases o.msg with
  | item _ => exact h
  | data a =>
    cases a with
    | ac m =>
      cases m <;> try exact h
      rename_i e
      let R := Family.retry U.pending.length U
      let W := Family.transition R (Goldilocks.Node.onMessage R.key R.node R.time
        (.observation ⟨e.slot, e.root, e.payload⟩))
      change L.node.ac.observations ⊆
        (if e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id) then
          Family.retry W.pending.length W else R).node.ac.observations
      by_cases hg : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
          (∃ B u, (B, u) ∈ R.node.ac.blocks ∧ e.Binds B id)
      · rw [ite_eq_left hg]
        exact List.Subset.trans h
          (List.Subset.trans (observations_onMessage R _) (samples_retry _ W))
      · rw [ite_eq_right hg]
        exact h
    | fg _ => exact h
    | forwarded => exact h

/-- Observations, including those recorded on own release, persist through restarts. -/
theorem samples_mono (ρ : Run (epbsFamily ep) E) (v : V) {i j : Nat} (hij : i ≤ j) :
    Reads.samples (Reads.atCut ⟨E, ρ⟩ v i).node.ac ⊆
      Reads.samples (Reads.atCut ⟨E, ρ⟩ v j).node.ac := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hij) ▸ List.Subset.refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · refine List.Subset.trans (ih h) ?_
      simp only [Reads.samples, Reads.atCut]
      cases he : ρ.events[j]? with
      | none =>
        have hlen := List.getElem?_eq_none_iff.mp he
        have htake : ρ.events.take j = ρ.events.take (j + 1) :=
          (List.take_of_length_le hlen).trans
            (List.take_of_length_le (hlen.trans (Nat.le_succ j))).symm
        exact (congrArg (fun es => (es.foldl ρ.step ρ.initWorld v).st.node.ac.observations)
          htake) ▸
          List.Subset.refl _
      | some e =>
        let Q := fun L : Family.Local ep (pubOf E) =>
          (ρ.stateBefore j v).st.node.ac.observations ⊆ L.node.ac.observations
        rw [ρ.stateBefore_succ he]
        cases e with
        | tick w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.tick_invariant Q _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | deliver w o t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]
            exact ρ.deliver_invariant Q _ _ _ _
              (fun L d _ h => List.Subset.trans h (observations_act L d))
              (fun L o ds _ h => List.Subset.trans h (samples_recordOwn L o ds))
              (List.Subset.refl _)
          · rw [Run.step, Function.update_of_ne hw]
        | restart w t =>
          by_cases hw : v = w
          · subst w
            rw [Run.step, Function.update_self]; exact List.Subset.refl _
          · rw [Run.step, Function.update_of_ne hw]
    · exact (show i = j + 1 by omega) ▸ List.Subset.refl _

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

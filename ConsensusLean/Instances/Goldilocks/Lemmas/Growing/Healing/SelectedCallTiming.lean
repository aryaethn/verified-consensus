module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
import ConsensusLean.Instances.Goldilocks.Lemmas.Common.StatementsBundle
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Relay call timing for arbitrary selected local execution laws -/

namespace Consensus.Goldilocks.Generic
open AC (gbar)
open Healing (cutZ FirstCutAfter)
variable {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {law : OnBlockLaw P A.Payload}
  {labels : RunTrace.EventLabels A} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {sg : A.Msg → Fin P.n}
  {ini : Fin P.n → A.State} {ownOrigin : Fin P.n → Nat → A.Blk → Prop}
  (hrun : Growing.LocalRunWith law labels proposer dg H sg tr ini ownOrigin)

private theorem selected_gbar_cutZ (g : Time) :
    gbar g < P.slotTime (P.slotOf (gbar g) + 1) ∧
      P.slotTime (P.slotOf (gbar g) + 1) ≤ cutZ P g :=
  ⟨((slotOfSpec_iff.mp slotOf_spec) P (gbar g) (le_max_right g 0)).2,
    P.slotTime_strictMono.monotone (by omega)⟩

include hrun in
private theorem selected_call_of_public {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    {z : Fin P.n} {q : Time} (hz : z ∈ H q) (hq : P.IsPublic q)
    (hgq : gbar g ≤ q) (hqb : q ≤ b) :
    ∃ j, tr.IsCall z j ∧ tr.time j = q := by
  obtain ⟨j, x, due, hne, hcs, _⟩ :=
    hrun.tick_of_awake z q hz ((le_max_right g 0).trans hgq) hq
      (hawake z q hz hgq hqb)
  obtain ⟨hn, ht, _, _, hl⟩ := hcs 0 (List.length_pos_of_ne_nil hne)
  simp only [Nat.add_zero] at hn ht hl
  exact ⟨j, ⟨_, hn, hl⟩, ht⟩

include hrun in
private theorem selected_restart_le {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    {y : Fin P.n} {k : Nat} (hy : y ∈ H (tr.time k))
    (hk : tr.RestartAt y k) (hkb : tr.time k ≤ b) :
    tr.time k ≤ P.slotTime (P.slotOf (gbar g) + 1) := by
  by_contra hlt
  obtain ⟨u, _, huk, hu, hprev⟩ := hrun.sleep_of_restart y k hy hk
  have hp₀ := (selected_gbar_cutZ (P := P) g).1.le
  by_cases hgu : gbar g ≤ u
  · exact hu (hawake y u (hrun.antitone huk.le hy) hgu (huk.le.trans hkb))
  · obtain ⟨j, hj, ht⟩ := selected_call_of_public hrun hawake
      (hrun.antitone (lt_of_not_ge hlt).le hy) (P.slotTime_public _) hp₀
      ((lt_of_not_ge hlt).le.trans hkb)
    have hjk : j < k := by
      by_contra h
      exact hlt (ht ▸ hrun.time_mono (not_lt.mp h))
    have := hprev j hjk hj
    exact hgu (by linarith)

include hrun in
private theorem selected_call_before_public {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    {z : Fin P.n} {τ q : Time} {m : Nat} (hz : z ∈ H (tr.time m))
    (hτ : cutZ P g ≤ τ) (hq : P.IsPublic q) (hτq : τ + P.Δ ≤ q)
    (hqb : q ≤ b) (hqm : q < tr.time m) :
    ∃ j < m, tr.IsCall z j ∧ tr.deadline z j τ P.Δ ≤ tr.time j := by
  have hΔ := P.hΔ
  obtain ⟨hg, hr⟩ := selected_gbar_cutZ (P := P) g
  obtain ⟨j, hj, hjt⟩ := selected_call_of_public hrun hawake
    (hrun.antitone hqm.le hz) hq (by linarith) hqb
  have hjm : j < m := by
    by_contra h
    have := hrun.time_mono (not_lt.mp h)
    linarith
  refine ⟨j, hjm, hj, ?_⟩
  have hd := Compose.deadline_le_of_restarts (tr := tr) (y := z) (c := j)
    (fun k hk hrk => selected_restart_le hrun hawake
      (hrun.antitone (hrun.time_mono (hk.trans hjm.le)) hz) hrk
      ((hrun.time_mono hk).trans (hjt ▸ hqb))) τ P.Δ
  rw [max_eq_left (hr.trans hτ)] at hd
  linarith

include hrun in
theorem selected_callLag_of_awake {g b lo : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    (hlo : cutZ P g ≤ lo) {z : Fin P.n} {i m : Nat}
    (hz : z ∈ H (tr.time m)) (hi : lo ≤ tr.time i)
    (him : tr.time i + 2 * P.Δ ≤ tr.time m) (hmb : tr.time m ≤ b) :
    ∃ j < m, tr.IsCall z j ∧
      tr.deadline z j (max (tr.time i) g) P.Δ ≤ tr.time j := by
  have hΔ : 0 < P.Δ := P.hΔ
  have hcz := selected_gbar_cutZ (P := P) g
  have hg : g ≤ gbar g := le_max_left g 0
  rw [max_eq_left (by linarith)]
  set r := (tr.time i + 2 * P.Δ - 1) / P.Δ with hr
  have h₁ : P.Δ * r ≤ tr.time i + 2 * P.Δ - 1 := Int.mul_ediv_self_le hΔ.ne'
  have h₂ : tr.time i + 2 * P.Δ - 1 < P.Δ * r + P.Δ := by
    have := Int.lt_ediv_add_one_mul_self (tr.time i + 2 * P.Δ - 1) hΔ
    rw [← hr] at this
    linarith [add_one_mul r P.Δ, mul_comm r P.Δ]
  exact selected_call_before_public hrun hawake hz (q := P.Δ * r)
    (hlo.trans hi) (dvd_mul_right _ _)
    (by linarith [Int.add_one_le_iff.mpr h₂]) (by linarith) (by linarith)

include hrun in
/-- A public call after the snapshot both witnesses its first later cut and
pays the snapshot relay deadline, for any selected execution law. -/
theorem selected_snapshotCall_of_awake {g b : Time}
    (hawake : ∀ y t, y ∈ H t → gbar g ≤ t → t ≤ b → tr.awake y t)
    {z : Fin P.n} {m : Nat} (hz : z ∈ H (tr.time m))
    (hfit : cutZ P g + P.Δ + 1 ≤ tr.time m) (hmb : tr.time m ≤ b) :
    (∃ j, FirstCutAfter tr j (cutZ P g)) ∧
      ∃ j < m, tr.IsCall z j ∧
        tr.deadline z j (max (cutZ P g) g) P.Δ ≤ tr.time j := by
  classical
  have hΔ := P.hΔ
  obtain ⟨hg, hr⟩ := selected_gbar_cutZ (P := P) g
  have hgcz : g ≤ cutZ P g := (le_max_left g 0).trans (hg.le.trans hr)
  have hc := selected_call_before_public hrun hawake hz (τ := cutZ P g)
    (q := cutZ P g + P.Δ) le_rfl
    (dvd_add (P.slotTime_public _) (dvd_refl _)) le_rfl (by linarith) (by linarith)
  obtain ⟨j, hjm, hj, hd⟩ := hc
  have ht : cutZ P g < tr.time j := by
    have := (tr.self_add_le_deadline z j (cutZ P g) P.Δ).trans hd
    linarith
  have hex : ∃ k, cutZ P g < tr.time k := ⟨j, ht⟩
  refine ⟨⟨Nat.find hex, ?_⟩, j, hjm, hj, ?_⟩
  · exact ⟨fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex⟩
  · simpa only [max_eq_left hgcz] using hd

end Consensus.Goldilocks.Generic
end

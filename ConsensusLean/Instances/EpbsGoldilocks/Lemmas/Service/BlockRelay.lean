module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockRow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # NetService block row: the acceptor's envelope reaches the reader (step 2)

An honest acceptor of a child binding its parent FULL held a binding envelope of the parent, which
it sent or admitted no later than the acceptance; the NetService message row then puts it at every
honest reader before the acceptance's deadline. In the FG-store layer because it reads F2's
`full_parent_ready_of_accept`, `envelope_admitted` and `envelope_held_before_of_max`
(Lemmas/Healing/HeadRelay). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- `deadline` is monotone in its start time. -/
theorem deadline_mono_start (r : (epbsSystem ep V).Run) (y : V) (k : Nat) {τ τ' : Time}
    (h : τ ≤ τ') (δ : Time) : deadline r y k τ δ ≤ deadline r y k τ' δ := by
  unfold deadline
  cases lastRestart r y k with
  | none => simp only [Option.elim]; linarith
  | some w =>
    simp only [Option.elim]
    have := max_le_max h (le_refl w)
    linarith

/-- **Block-row step 2.** An honest acceptor of a child binding its parent `C` FULL holds a
binding envelope of `C` (F2's `full_parent_ready_of_accept`), which it admitted no later than the
acceptance; under the NetService message row every honest reader call at or after the acceptance's
deadline holds that envelope with a stamp strictly before the deadline. -/
theorem acceptor_envelope_at_reader {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g z : Time} (hnet : NetService r g z) {x : V} {i : Nat}
    {D C : Beacon (Fintype.card V)} {ρ : Nat} (hx : r.2.point.HonestAt x (evtTime r i))
    (hA : AcceptAt r x i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hd : deadline r y k (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k) :
    ∃ P : Envelope (Fintype.card V), P.Binds C id ∧
      ∃ u < deadline r y k (max (evtTime r i) g) r.1.ΔAC,
        (P, u) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  obtain ⟨P, hP, hb, -⟩ := full_parent_ready_of_accept hv hA hp hC hf
  obtain ⟨i', hi', hs⟩ := Family.envelope_admitted hv x hP
  have hil : i < r.2.events.length := hA.1
  have hle : evtTime r i' ≤ evtTime r i := evtTime_mono hv (by omega) hil
  have hx' : r.2.point.HonestAt x (evtTime r i') := honestAt_of_le hle hx
  obtain ⟨u, hu, hmem⟩ := envelope_held_before_of_max hv hnet hx' hs hy hc hz
    (deadline_mono_start r y k (max_le_max hle (le_refl g)) _) hd
  exact ⟨P, hb, u, hu, hmem⟩

/-- **Healthy deadlines.** Under Healthy no honest node restarts after `max g 0`
(`restart_event_le_gst_of_healthy`), so a deadline from `τ ≥ max g 0` is `τ + δ`. -/
theorem deadline_eq_of_healthy {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {g : Time} (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (y : V) (k : Nat) {τ : Time} (hτ : max g 0 ≤ τ) (δ : Time) :
    deadline r y k τ δ = τ + δ := by
  refine le_antisymm ?_ ?_
  · have h := Family.deadline_le (r := r) (y := y) (k := k) (τ := τ) (δ := δ) (S := max g 0)
      (fun j _ hR => by
        obtain ⟨w, hw⟩ := Family.restart_event hv hR
        rw [evtTime_of_getElem hw]
        exact restart_event_le_gst_of_healthy hv hh (List.mem_of_getElem? hw))
    rwa [max_eq_left hτ] at h
  · unfold deadline
    cases lastRestart r y k with
    | none => exact le_refl _
    | some w =>
      simp only [Option.elim]
      linarith [le_max_left τ w]

/-- **Block-row step 3.** Under Healthy and admissible availability, every honest reader call at
or after `D = max τ g + Δ` of an acceptance at `τ` of a child binding its parent `C` FULL is
preceded by a cut strictly before `D` at which the reader holds a binding envelope of `C` and a
sample of `C`'s payload. The acceptor's sample gives availability (`SampleSound`, then
`ServiceR`'s persistence to `max τ g`); step 2 puts the envelope at the reader by `D − 1`; then
`ServiceR`'s reader clause at `t := max τ g`, `w := max g 0` has deadline exactly `D`
(`sample_before_of_service`, no slack). -/
theorem reader_sample_before {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {avail : PayloadId → Time → Prop} (hadm : Admissible ep r avail) {g z : Time}
    (hh : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hnet : NetService r g z) {x : V} {i : Nat} {D C : Beacon (Fintype.card V)} {ρ : Nat}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hA : AcceptAt r x i D) (hp : D.parent = some ρ)
    (hC : (Reads.atCut r x (i + 1)).node.fg.blocks ρ = some C)
    (hf : D.acPayload.parentPayload = some C.acPayload.bid.digest) {y : V} {k : Nat}
    (hy : r.2.point.HonestAt y (evtTime r k)) (hc : IsCall r y k) (hz : evtTime r k ≤ z)
    (hd : max (evtTime r i) g + r.1.ΔAC ≤ evtTime r k) :
    ∃ P : Envelope (Fintype.card V), P.Binds C id ∧ ∃ i' ≤ r.2.events.length,
      r.2.cutTime i' < max (evtTime r i) g + r.1.ΔAC ∧
      (∃ u, (P, u) ∈ (Reads.atCut r y i').node.ac.envelopes) ∧
      ∃ receipt ≤ r.2.cutTime i',
        (payloadId C, receipt) ∈ Reads.samples (Reads.atCut r y i').node.ac := by
  classical
  have hτ0 := evtTime_nonneg hv i
  have hil : i < r.2.events.length := hA.1
  have hkl : k < r.2.events.length := hc.1
  set a := max (evtTime r i) g with ha
  have hga : max g 0 ≤ a := max_le (le_max_right _ _) (hτ0.trans (le_max_left _ _))
  have hlaws := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hkh : evtTime r k ≤ r.2.horizon := hlaws.cutTime_le_horizon (k + 1) hkl
  have hdeq := deadline_eq_of_healthy hv hh y k hga r.1.ΔAC
  -- step 2: the envelope at the reader before `D`
  obtain ⟨P, hb, u, hu, hmem⟩ := acceptor_envelope_at_reader hv hnet hx hA hp hC hf hy hc hz
    (by rw [hdeq]; exact hd)
  rw [hdeq] at hu
  -- availability of `C`'s payload at `a`
  obtain ⟨P', -, hb', ts, hts⟩ := full_parent_ready_of_accept hv hA hp hC hf
  have hsamp : (payloadId C, ts) ∈ Reads.samples (Reads.atCut r x (i + 1)).node.ac := by
    rw [payloadId_of_binds hb', envelopePayload_eq]
    exact hts
  have hav := hadm.2.2.2 x (i + 1) hil hx _ _ hsamp
  have hts_le : ts ≤ evtTime r i := sample_time_le_cut r.2 hv x hil hsamp
  have hah : a ≤ r.2.horizon := by linarith [r.1.ΔAC_pos]
  have hava : avail (payloadId C) a :=
    hadm.2.2.1.2.1 _ _ _ hav (hts_le.trans (le_max_left _ _)) hah
  -- the first receipt of `P` in the final-cut envelope list
  have hfin : (P, u) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes :=
    envelope_mono r.2 hv y hkl.le le_rfl hmem
  let S : Finset Time :=
    (((Reads.atCut r y r.2.events.length).node.ac.envelopes.filter (·.1 = P)).map Prod.snd).toFinset
  have huS : u ∈ S := by
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(P, u), ⟨hfin, by simp⟩, rfl⟩
  have hne : S.Nonempty := ⟨u, huS⟩
  set e₀ := S.min' hne with he₀
  have he₀S : e₀ ∈ S := S.min'_mem hne
  have hheld : (P, e₀) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes := by
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter] at he₀S
    obtain ⟨⟨P'', e⟩, ⟨hx', hP''⟩, rfl⟩ := he₀S
    simp only [decide_eq_true_eq] at hP''
    subst hP''
    exact hx'
  have hfirst : ∀ τ, (P, τ) ∈ (Reads.atCut r y r.2.events.length).node.ac.envelopes → e₀ ≤ τ := by
    intro τ hτ
    apply S.min'_le
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨(P, τ), ⟨hτ, by simp⟩, rfl⟩
  have he₀u : e₀ ≤ u := S.min'_le u huS
  -- ServiceR's reader clause with no slack
  have hpt : max a (max g 0) = a := max_eq_left hga
  have hHon : r.2.point.HonestAt y (max a (max g 0) + r.1.ΔAC) := by
    rw [hpt]; exact honestAt_of_le hd hy
  have hAwake : r.2.point.AwakeOnClosed y (max g 0) (max a (max g 0) + r.1.ΔAC) := by
    intro v h1 h2
    rw [hpt] at h2
    exact hh.2.1.2 y v h1 (h2.trans (hd.trans hkh)) (honestAt_of_le (h2.trans hd) hy)
  have he₀' : e₀ ≤ max a (max g 0) + r.1.ΔAC - 1 := by
    rw [hpt]; unfold Time at *; omega
  have hH : max a (max g 0) + r.1.ΔAC ≤ r.2.horizon := by
    rw [hpt]; exact hd.trans hkh
  obtain ⟨i', hi', -, hlt, henv, receipt, hrec, hs⟩ :=
    sample_before_of_service hadm.2.2.1 hb hava (le_max_right g 0) hheld hfirst he₀' hH
      hHon hAwake
  rw [hpt] at hlt
  exact ⟨P, hb, i', hi', hlt, ⟨e₀, henv⟩, receipt, hrec, hs⟩

end Consensus.EpbsGoldilocks

end

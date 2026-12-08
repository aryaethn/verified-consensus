module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NetDeliver
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

public section

/-! # The first message call meets its own deadline

`msgCall_before_deadline` bounds a recipient's message call by the deadline at the reading call.
`ServedBy` measures the processing call against the deadline at the processing call itself,
which is earlier when a restart falls between them. The first message call of `m` meets it: were
it at or after its own deadline, `msgCall_before_deadline` at that call would give an earlier
one. -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A timely message call before a reading call.** For a delivery with
`dl a = max a g + Δ − 1`, an honest send or admission of `m` at `τ`, and a call `j` of `y` at or
after `deadline r y j (max τ g) Δ`, `y` made a message call of `m` at an event `k < j` before the
deadline at `k`. -/
theorem msgCall_timely (hv : (epbsSystem ep V).Valid r) {dl dlF : Time → Time}
    {cut g : Time} (hd : r.2.log.Delivers r.2.point dl dlF cut)
    (hdl : ∀ a, 0 ≤ a → dl a = max a g + r.1.ΔAC - 1) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hsa : SendOrAdmitAt r x i m) {y : V} {j : Nat} {t : Time} (hj : r.2.SendsAt y j t)
    (hy : r.2.point.HonestAt y t)
    (hD : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ t)
    (hcut : deadline r y j (max (evtTime r i) g) r.1.ΔAC - 1 ≤ cut) :
    ∃ k < j, MsgCallAt r y k m ∧
      evtTime r k < deadline r y k (max (evtTime r i) g) r.1.ΔAC := by
  classical
  obtain ⟨k₁, hk₁j, hcall₁, -⟩ := msgCall_before_deadline hv hd hdl hx hsa hj hy hD hcut
  have hex : ∃ k, MsgCallAt r y k m := ⟨k₁, hcall₁⟩
  let k₀ := Nat.find hex
  have hcall₀ : MsgCallAt r y k₀ m := Nat.find_spec hex
  have hk₀ : k₀ ≤ k₁ := Nat.find_min' hex hcall₁
  have hjt : evtTime r j = t := (sendsAt_time hj).1
  have hjl : j < r.2.events.length := (sendsAt_time hj).2
  refine ⟨k₀, by omega, hcall₀, ?_⟩
  by_contra hlate
  have hlate : deadline r y k₀ (max (evtTime r i) g) r.1.ΔAC ≤ evtTime r k₀ := not_lt.mp hlate
  obtain ⟨ℓ, ⟨-, e, he, -⟩, -⟩ := hcall₀
  obtain ⟨t₀, hev⟩ := reader_event_of_deadline hv (List.ne_nil_of_mem he) hlate
  have hs₀ : r.2.SendsAt y k₀ t₀ := hev
  have ht₀ : evtTime r k₀ = t₀ := (sendsAt_time hs₀).1
  have hle : t₀ ≤ t := by
    rw [← ht₀, ← hjt]; exact evtTime_mono hv (by omega) hjl
  obtain ⟨k', hk', hcall', -⟩ := msgCall_before_deadline hv hd hdl hx hsa hs₀
    (honestAt_of_le hle hy) (ht₀ ▸ hlate)
    ((sub_le_sub_right (Family.deadline_mono hv (by omega : k₀ ≤ j) _ _) 1).trans hcut)
  exact Nat.find_min hex hk' hcall'

end Consensus.EpbsGoldilocks

end

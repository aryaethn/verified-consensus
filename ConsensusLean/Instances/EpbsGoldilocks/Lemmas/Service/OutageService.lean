module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SleepyService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgTimely
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ServedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

/-! # The outage field of the network service

An outage `[b₀, b₁)` gives synchrony for deadlines up to `b₀` and partial synchrony with GST
`b₁` (`OutageNet`). The first is pre-stop service (`acServiceBefore_of_syncUntil`); the second is
post-stop service (`postStopService_of_psync`): its message row serves a timely first call of
the message (`msgCall_timely`, `servedBy_of_call`), its relay row comes from the relay for any
delivery deadline (`acceptedBy_of_delivers`), both from the effective send time
`max send b₁`. As in stock Goldilocks's `postStopService_of_psync_at`, no participation premise
is needed: a reader has been awake since its last restart. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- An event with a nonempty call log of `y` is within the horizon. -/
private theorem evtTime_le_horizon_of_log (hv : (epbsSystem ep V).Valid r) {y : V} {j q : Nat}
    (hq : q < (eventLog r y j).length) : evtTime r j ≤ r.2.horizon := by
  have hj : j < r.2.events.length :=
    lt_length_of_mem_eventLog (List.getElem_mem hq)
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (j + 1) hj

/-- **Post-stop service from partial synchrony with GST `b₁`.** -/
theorem postStopService_of_psync (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Relayed r avail) {b₁ : Time} (hnet : r.2.log.PSync r.2.point b₁) :
    PostStopService r b₁ where
  message := by
    intro x i m hx hsa y j q hy hq hd
    have hne : eventLog r y j ≠ [] := List.ne_nil_of_mem (List.getElem_mem hq)
    obtain ⟨t, hev⟩ := reader_event_of_deadline hv hne hd
    have hj : r.2.SendsAt y j t := hev
    have hjt : evtTime r j = t := (sendsAt_time hj).1
    have hhor := evtTime_le_horizon_of_log hv hq
    obtain ⟨k, hkj, hcall, htime⟩ := msgCall_timely (g := b₁) hv hnet (fun _ _ => rfl) hx hsa
      hj (hjt ▸ hy) (hjt ▸ hd) ((sub_le_self _ zero_le_one).trans (hd.trans hhor))
    exact servedBy_of_call hv hsa hcall hkj htime (List.getElem?_eq_getElem hq)
  relay := by
    intro x i B hx hA y j q hy hq hd hanc
    have hhor := evtTime_le_horizon_of_log hv hq
    have hdl : ∀ a, b₁ ≤ a → max a b₁ + r.1.ΔAC - 1 = a + r.1.ΔAC - 1 := fun a ha => by
      rw [max_eq_left ha]
    exact acceptedBy_of_delivers hv hnc hadm hnet hdl (envelopeCalls_of_delivers hv hnet hdl) hx hA
      (le_max_left _ _) (le_max_right _ _) hy hq hd
      ((sub_le_self _ zero_le_one).trans (hd.trans hhor)) hanc

/-- **The outage field of `RegimeService`**: pre-stop service through `b₀` and post-stop service
from `b₁`. -/
theorem regimeService_outage : ∀ (r : (epbsSystem ep V).Run) T b₀ b₁,
    (epbsSystem ep V).Valid r → ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Outage (epbsProgress ep V).toExternal (epbsContract ep) T b₀ b₁ r →
    ACServiceBefore r b₀ ∧ PostStopService r b₁ := by
  intro r T b₀ b₁ hv hnc ⟨avail, hadm⟩ ho
  obtain ⟨-, ⟨hsync, hpsync⟩, -⟩ := ho
  have hs := (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _ _).mp hsync
  have hp := (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _ _).mp hpsync
  exact ⟨acServiceBefore_of_syncUntil hv hnc hadm hs, postStopService_of_psync hv hnc hadm hp⟩

end Consensus.EpbsGoldilocks

end

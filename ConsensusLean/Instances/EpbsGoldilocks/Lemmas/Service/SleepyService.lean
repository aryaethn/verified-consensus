module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Relayed
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RelayDeliver
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.MsgTimely
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ServedCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Linarith

/-! # Pre-stop AC service from synchronous delivery

`ACServiceBefore r b` from a delivery that holds every honest non-attestation release by
`a + Δ − 1` for every start `a ≥ 0`, for deadlines up to `b`: synchrony up to `b` (the pre-stop
half of an outage, with `b = b₀`) and Sleepy's `PSync 0` up to the horizon. The message row is
the first timely message call (`msgCall_timely`) serving the message (`servedBy_of_call`); the
relay row is `acceptedBy_of_delivers`. -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **`ACServiceBefore` from a delivery with deadline `a + Δ − 1` for starts `a ≥ 0`.** -/
theorem acServiceBefore_of_delivers (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Relayed r avail) {b : Time} {dl dlF : Time → Time}
    (hdel : r.2.log.Delivers r.2.point dl dlF b) (hdl : ∀ a, 0 ≤ a → dl a = a + r.1.ΔAC - 1) :
    ACServiceBefore r b where
  deltaF := r.1.ΔFG_pos
  message := by
    intro x i m hx hsa hτ y j q e ℓ hy hq _ hb hd
    have hne : eventLog r y j ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? hq)
    obtain ⟨t, hev⟩ := reader_event_of_deadline hv hne hd
    have hj : r.2.SendsAt y j t := hev
    have hjt : evtTime r j = t := (sendsAt_time hj).1
    have hmax : max (evtTime r i) 0 = evtTime r i := max_eq_left hτ
    obtain ⟨k, hkj, hcall, htime⟩ := msgCall_timely (g := 0) hv hdel
      (fun a ha => by rw [max_eq_left ha]; exact hdl a ha) hx hsa hj (hjt ▸ hy)
      (by rw [hmax, ← hjt]; exact hd) (by rw [hmax]; linarith)
    rw [hmax] at htime
    exact servedBy_of_call hv hsa hcall hkj htime hq
  relay := fun _ _ _ hx hA hτ _ _ _ hy hq hb hdj hanc =>
    acceptedBy_of_delivers hv hnc hadm hdel hdl (envelopeCalls_of_delivers hv hdel hdl) hx hA
      le_rfl hτ hy hq hdj (by linarith) hanc

/-- **`ACServiceBefore r b` from synchrony up to `b`** (the pre-stop half of an outage). -/
theorem acServiceBefore_of_syncUntil (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {avail : PayloadId → Time → Prop}
    (hadm : Relayed r avail) {b : Time} (hsync : r.2.log.SyncUntil r.2.point b) :
    ACServiceBefore r b :=
  acServiceBefore_of_delivers hv hnc hadm hsync fun _ _ => rfl

/-- **The Sleepy field of `RegimeService`**: Sleepy's synchrony `PSync 0` gives pre-stop service
up to the horizon. -/
theorem regimeService_sleepy : ∀ (r : (epbsSystem ep V).Run), (epbsSystem ep V).Valid r →
    ¬ (epbsSystem ep V).Excuse r → (∃ avail, Relayed r avail) →
    (epbsSystem ep V).Sleepy (epbsProgress ep V).toExternal (epbsContract ep) r →
    ACServiceBefore r r.2.horizon := by
  intro r hv hnc ⟨avail, hadm⟩ hs
  have hd := (Model.sysOf_delivers_iff (O := epbsSchema) (F := epbsFamily ep) r.2 _ _ _).mp hs.1
  exact acServiceBefore_of_delivers hv hnc hadm hd fun a ha => by
    change max a 0 + r.1.ΔAC - 1 = a + r.1.ΔAC - 1
    rw [max_eq_left ha]

end Consensus.EpbsGoldilocks

end

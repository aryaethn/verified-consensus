module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Service
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.RegularTallyNative
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The gate of a restored regular tally

An honest regular tally of slot `s` is made at the reader's update tick
`d = ts(s) + 6Δ` (`regularTally_native`). The tick's first logged call consumes every HEAD of
slot `s` (`tick_consumes`), and the join condition of the tick bounds every earlier restart by
`ts(s)`, so the reader is awake throughout `[ts(s), d]` (a later wake is a restart). -/

public section

namespace Consensus.EpbsGoldilocks.Correct

open Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The gate of an honest regular tally**: it is made at the reader's update tick
`d = ts(s) + 6Δ` of its slot `s`, the reader is awake on `[ts(s), d]`, and the tick's first logged
call consumes every HEAD of slot `s`. -/
theorem restored_regular_tally_gate (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    (hy : r.2.point.HonestAt y (evtTime r j)) {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hk : q.kind = .regular) :
    let s := q.slot
    let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
    r.2.events[j]? = some (.tick y d) ∧ r.2.point.AwakeOnClosed y (4 * r.1.ΔAC * s) d ∧
      ∃ (e : LogEntry (Family.params (Reads.atCut r y j))), (eventLog r y j)[0]? = some e ∧
        ∀ b : HeadVote (Fintype.card V), b.slot = s → Consumes e (evtTime r j) (.head b) := by
  intro s d
  have hΔ := r.1.ΔAC_pos
  obtain ⟨t, s', hev, hjoin, hslot, ht, hqe⟩ := regularTally_native (y := y) (i := j)
    ((mem_talliesAt_iff hv).trans (by simp only [tallyDelta_eq]))
    (fun {e} he {ℓ} hℓ => eventLog_ac_step r hv he hℓ) hq hk
  have hs : s = s' := by rw [show s = q.slot from rfl, hqe]
  have htd : t = d := by
    rw [hslot] at ht
    rw [ht]
    change 4 * r.1.ΔAC * ((s' + 1 : Nat) : Int) + 2 * r.1.ΔAC =
      4 * r.1.ΔAC * (s : Int) + 6 * r.1.ΔAC
    rw [hs]; push_cast; linarith
  subst htd
  have hevd : r.2.events[j]? = some (.tick y (updateTime r s)) := hev
  -- every earlier restart is at or before `ts(s)`
  have hrs : ∀ j' < j, ∀ w, r.2.events[j']? = some (.restart y w) → w ≤ 4 * r.1.ΔAC * s := by
    intro j' hj' w hw
    have hle := restart_le_atCut r hv y hj' hw
    have hj := hjoin
    unfold AC.joined at hj
    rw [hslot] at hj
    change (Reads.atCut r y j).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * (((s' + 1 : Nat) : Int) - 1) : Time) : WithBot Time) at hj
    have hc : (4 * r.1.ΔAC * (((s' + 1 : Nat) : Int) - 1) : Time) = 4 * r.1.ΔAC * (s : Int) := by
      rw [hs]; push_cast; linarith
    rw [hc] at hj
    exact WithBot.coe_le_coe.mp (hle.trans hj)
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hjt : evtTime r j = d := Family.evtTime_of hev
  refine ⟨hev, fun u hu hud => ?_, ?_⟩
  · -- awake at `u`: a restart exactly at `u` wakes `y`; otherwise `y` ticks at `u`
    by_cases hr : ∃ j' < j, r.2.events[j']? = some (.restart y u)
    · obtain ⟨j', -, hw⟩ := hr
      exact (hv.restart_at_wake y u (List.mem_of_getElem? hw)).2.1
    push Not at hr
    have h0 : (0 : Time) ≤ 4 * r.1.ΔAC * (s : Int) := by positivity
    obtain ⟨k, hk⟩ := Family.tick_before hv (Family.tick_isCall hv hev)
      (fun w h => by rw [hev] at h; cases h) (h0.trans hu) (hjt ▸ hud) hy
      (fun j' hj' hR => by
        obtain ⟨w, hw⟩ := Family.restart_event hv hR
        have hj'j : j' < j := by
          rcases hj'.lt_or_eq with h | rfl
          · exact h
          · rw [hev] at hw; cases hw
        have hwu : w ≤ 4 * r.1.ΔAC * s := hrs j' hj'j w hw
        rw [Family.evtTime_of hw]
        rcases (hwu.trans hu).lt_or_eq with h | h
        · exact h
        · exact absurd (h ▸ hw) (hr j' hj'j))
    exact hv.tick_awake y u (List.mem_of_getElem? hk)
  · -- the tick's first logged call consumes every HEAD of slot `s`
    obtain ⟨e, he, -, -, hcons, -⟩ := tick_consumes r hv hevd hjoin
    exact ⟨e, he, fun b hb => hcons b hb⟩

end Consensus.EpbsGoldilocks.Correct

end

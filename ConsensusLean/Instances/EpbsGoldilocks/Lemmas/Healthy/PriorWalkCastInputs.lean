module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Healing
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.Frame
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.PriorWalkProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.RestartBound
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule

/-! # Inputs of the prior walk at a window cast

Two inputs of the healthy HEAD walk supplier at a cast `a` (tally `q` of reader `y` at event `j`)
of the fixed frame window.

* **The join witness at the preceding deadline.** The tick of slot `s = a.slot − 1` at
  `ts s + Δ` sees the reader joined, i.e. its stored restart time is at most `ts (s − 1)`.
  Under Healthy every restart is at or before `max g 0` (`restartTime_le_gst`), so the bound
  holds once `max g 0 ≤ ts (s − 1)` (`restartTime_le_prev_of_gst`). The window cast's own bound
  `g ≤ ts (a.slot − 1) = ts s` is not enough: a restart in `(ts (s − 1), min g (ts s)]` is
  allowed before GST, leaves the reader unjoined at `ts s + Δ` and joined at the cast. The
  window's slack `max g 0 + 4Δ ≤ ts s₀` with the cast in the window (`ts (s₀ + 1) ≤ q.time`)
  supplies it for every window cast (`restartTime_le_prev_of_window`).
* **The destination's finalized ancestry.** A viable beacon `W` of an earlier call of the same
  reader in the window is above the finalized block of the cast's pre-cut store: the pre-cut
  store is the store before the cast event's first call, and the window's floor comparison
  (`floor_anc_of_frameWindow`) puts every viable beacon of a window call above the floor of
  every window call (`priorWalk_floor_anc`). -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Joined at the preceding deadline once GST is a slot earlier.** -/
theorem restartTime_le_prev_of_gst {g : Time} (hv : (epbsSystem ep V).Valid r)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {s : Nat} (hg : max g 0 ≤ 4 * r.1.ΔAC * ((s : Int) - 1)) (y : V) (k : Nat) :
    (Reads.atCut r y k).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * ((s : Int) - 1) : Time) : WithBot Time) :=
  (restartTime_le_gst hv hH y k).trans (WithBot.coe_le_coe.mpr hg)

private theorem slot_le_cast_slot {s j a : Nat} (hlo : slotStart r s ≤ evtTime r j)
    (hhi : evtTime r j ≤ 4 * r.1.ΔAC * a + r.1.ΔAC) : s ≤ a := by
  by_contra! h
  have h' : (a : Int) + 1 ≤ (s : Int) := by exact_mod_cast h
  have hΔ := r.1.ΔAC_pos
  have hm := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * r.1.ΔAC by linarith)
  unfold slotStart at hlo
  linarith

/-- **Joined at the preceding deadline, for a cast of the fixed window.** The cast's slot is at
least `s₀ + 1`, so its preceding deadline's previous slot starts at or after `ts s₀ − 4Δ`, which
the window's slack puts at or after GST. -/
theorem restartTime_le_prev_of_window {g : Time} {s₀ : Nat} (hv : (epbsSystem ep V).Valid r)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hlo : slotStart r (s₀ + 1) ≤ evtTime r j) (k : Nat) :
    (Reads.atCut r y k).node.ac.restartTime ≤
      ((4 * r.1.ΔAC * (((a.slot - 1 : Nat) : Int) - 1) : Time) : WithBot Time) := by
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, -, -, hhi⟩ := head_cast_sends hv hq hqa
  have hs := slot_le_cast_slot hlo hhi
  unfold slotStart at hg
  apply restartTime_le_prev_of_gst hv hH _ y k
  have hc : (((a.slot - 1 : Nat) : Int) - 1) = (a.slot : Int) - 2 := by omega
  rw [hc]
  have h' : ((s₀ : Nat) : Int) + 1 ≤ a.slot := by exact_mod_cast hs
  nlinarith

/-- **The prior native HEAD write is inside the frame window.** Find it through the reader's
joined tick at the previous deadline, whether or not its native call sent a ballot. -/
theorem priorWalk_transition_of_window {g : Time} {s₀ : Nat}
    (hv : (epbsSystem ep V).Valid r)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {y : V} {j : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hlo : slotStart r (s₀ + 1) ≤ evtTime r j) :
    ∃ i < j, ∃ (p : Nat) (e : LogEntry (Family.params (Reads.atCut r y i)))
        (ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r y i)))),
      (eventLog r y i)[p]? = some e ∧ e.cut = .ac ℓ ∧ e.acPost.voted ≠ e.acPre.voted ∧
      (Family.params (Reads.atCut r y i)).slot (evtTime r i) = a.slot - 1 ∧
      slotStart r s₀ ≤ evtTime r i ∧ evtTime r i ≤ slotStart r (a.slot - 1) + r.1.ΔAC := by
  obtain ⟨-, hjt, hjs, hjd⟩ := head_cast_sends hv hq hqa
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hqa
  have hΔ := r.1.ΔAC_pos
  have hs := slot_le_cast_slot hlo hjd
  let s := a.slot - 1
  let T := slotStart r s + r.1.ΔAC
  have hstart : slotStart r s₀ ≤ slotStart r s :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (by dsimp [s]; omega)) (by linarith)
  have hnext : (s : Int) + 1 = a.slot := by dsimp [s]; omega
  have hTj : T < evtTime r j := by
    dsimp [T, slotStart]
    rw [← hnext, mul_add, mul_one] at hjs
    linarith
  have hgT : max g 0 ≤ T := by dsimp [T]; linarith
  have hTH : T ≤ r.2.horizon := by
    rw [Family.evtTime_of hev] at hTj
    exact hTj.le.trans (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hyT : r.2.point.HonestAt y T := fun hf =>
    (hjt ▸ hy) (r.2.point.faultyAt_mono hTj.le hf)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (hv.tick_total y T
    ((le_max_right g 0).trans hgT) hTH hyT (hH.2.1.2 y T hgT hTH hyT))
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  have hkj : k < j := by
    by_contra! hjk
    have ht := Family.evtTime_le_evtTime hv hjk hkl
    rw [Family.evtTime_of hk] at ht
    exact hTj.not_ge ht
  obtain ⟨i, hik, p, e, ℓ, he, hc, hV, hslot⟩ := priorWalk_transition_of_deadline hv hk
    (restartTime_le_prev_of_window hv hH hg hq hqa hlo k)
  have hil : i < r.2.events.length := by omega
  have hi0 : 0 ≤ evtTime r i := by
    rw [Family.evtTime_of (List.getElem?_eq_getElem hil)]
    exact (hv.in_horizon _ (List.getElem_mem hil)).1
  have histart : slotStart r s ≤ evtTime r i :=
    (ProtocolBlocks.ts_le_iff_le_slot (Family.params (Reads.atCut r y i)) hi0 s).2
      (hslot ▸ le_rfl)
  exact ⟨i, by omega, p, e, ℓ, he, hc, hV, hslot, hstart.trans histart,
    priorWalk_clock_of_voted_change hv he hc hV hslot⟩

/-- **A viable beacon of a prior window call is above the cast's pre-cut floor.** The pre-cut
store of the cast event `j` is the store before its first call, and both calls are in the
window, so `floor_anc_of_frameWindow` applies with the prior call as source and the cast
event's first call as recipient. -/
theorem priorWalk_floor_anc {g lo hi : Time} {M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g) (hW : FrameWindow r lo hi M top J)
    {y : V} {i j p : Nat} {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a)
    (hy : r.2.point.HonestAt y q.time) (hjl : lo ≤ evtTime r j) (hjh : evtTime r j ≤ hi)
    (hij : i < j) (hp : p < (eventLog r y i).length)
    (hil : lo ≤ evtTime r i) (hih : evtTime r i ≤ hi)
    {W : Beacon (Fintype.card V)} (hWt : W ∈ (fgBeforeCall r y i p).tree)
    (hWV : (fgBeforeCall r y i p).IsViable W) :
    Anc (HonestBlocks r) (Reads.atCut r y j).node.fg.F W := by
  have hv := hh.1.1
  obtain ⟨-, hjt, -, -⟩ := head_cast_sends hv hq hqa
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  obtain ⟨e, he, -⟩ := Family.mem_talliesAt_frame hv hq hqa
  have h0 : 0 < (eventLog r y j).length := List.length_pos_of_mem he
  have hjlen : j < r.2.events.length := (isCall_of_log_index h0).1
  have hyi : r.2.point.HonestAt y (evtTime r i) := fun hf =>
    hyj (r.2.faultyAt_mono (Family.evtTime_le_evtTime hv hij.le hjlen) hf)
  exact floor_anc_of_frameWindow (p := 0) hW hh.1 hp h0 hyi hyj hil hih hjl hjh hWt hWV
    (horizon_faults_below_intersection hh.2.2.2.1.1)

end Consensus.EpbsGoldilocks

end

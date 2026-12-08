module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.DeadlineCastSleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.PtcRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.SeatCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Proposal
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.TallyIndex
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The deadline replay's PTC comparisons on the Sleepy path (R8, R9)

The eighth and ninth conjuncts of `DeadlineReplayCompare` for a Sleepy run served through its
horizon: a slot-`k` PTC ballot that the caster pooled before the freeze `ts(k) + 3Δ` counts in the
proposer's read at `ts(k+1)`, and every slot-`k` PTC ballot of the proposer's read counts in the
caster's cast input. This is the healthy `deadline_ptc_of_tick` (Transfer/Refined.lean) with the
AC service from time `0` in place of the network service from the GST: the PTC relay
(`ptc_counts_of_service`, the `ACServiceBefore` form of `ptc_counts_of_send`) serves the ballot at
an entry before the deadline, and the entry's pool reaches the next cut (a restart entry's pool is
empty). The proposer restarts before its awake window (`ready_restart_le`); the caster has joined
at its cast, so it restarts by `ts(k)`. The cast need not be the duty tick: the live direction only
needs the cast event's AC entry (`head_cast_sends`), so no Sleepy `deadline_cast_is_tick` is
needed. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Model AC

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

private theorem eventLog_node'' {y : V} {j p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (h : (eventLog r y j)[p]? = some e) :
    ∃ ev, r.2.events[j]? = some ev ∧ ev.node = y := by
  unfold eventLog at h
  cases hev : r.2.events[j]? with
  | none => simp only [hev] at h; simp at h
  | some ev =>
    refine ⟨ev, rfl, ?_⟩
    cases ev with
    | tick v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | deliver v o t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h
    | restart v t =>
      simp only [hev] at h
      split_ifs at h with hyv
      · exact hyv.symm
      · simp at h

/-- A restart's logged entry leaves an empty PTC pool. -/
private theorem restart_entry_ptc {y : V} {k p : Nat} {w : Time}
    (hev : r.2.events[k]? = some (.restart y w))
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : (eventLog r y k)[p]? = some e) :
    e.acPost.ptc = [] := by
  have hm := List.mem_of_getElem? he
  unfold eventLog at hm
  simp only [hev, ite_true] at hm
  simp only [CallLog.restartLog, CallLog.entries, Goldilocks.Node.restart, List.map_cons,
    List.map_nil, List.mem_singleton] at hm
  subst hm
  rfl

/-- The PTC pool after any logged entry of an event is in the pool at the next cut. -/
private theorem entry_ptc_cut (hv : (epbsSystem ep V).Valid r) {y : V} {k p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))} (he : (eventLog r y k)[p]? = some e) :
    ∀ x ∈ e.acPost.ptc, x ∈ (Reads.atCut r y (k + 1)).node.ac.ptc := by
  intro x hx
  obtain ⟨ev, hev, hn⟩ := eventLog_node'' he
  cases ev with
  | tick v t =>
    change v = y at hn
    subst hn
    have ht0 : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? hev)).1
    exact (PtcFrame.event v ht0 (Or.inl hev)).ppost e (List.mem_of_getElem? he) x hx
  | deliver v o t =>
    change v = y at hn
    subst hn
    have ht0 : 0 ≤ t := (hv.in_horizon _ (List.mem_of_getElem? hev)).1
    exact (PtcFrame.event v ht0 (Or.inr ⟨o, hev⟩)).ppost e (List.mem_of_getElem? he) x hx
  | restart v t =>
    change v = y at hn
    subst hn
    rw [restart_entry_ptc hev he] at hx
    cases hx

private theorem timeOk_atCut' (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat}
    (hi : i < r.2.events.length) : TimeOk (evtTime r i) (Reads.atCut r y i) :=
  let hb := poolBound_iff.mp (poolBound_atCut hv y hi (poolInv hv y i))
  timeOk_iff.mpr ⟨hb.1, hb.2.1⟩

private theorem silent_ptc {sp : Goldilocks.AC.ACParams} {e : LogEntry sp} (h : Silent e) (a) :
    ¬ PtcEntry a e := by
  intro hE
  obtain ⟨ℓ, hℓ, hcall | ⟨em, hem, -⟩⟩ := ptcEntry_iff.mp hE
  · exact (silent_iff.mp h ℓ hℓ).1 _ hcall
  · rw [(silent_iff.mp h ℓ hℓ).2] at hem; cases hem

/-- **The PTC relay under the AC service** (`ptc_counts_of_send` with `ACServiceBefore` from time
`0`). A PTC ballot `a` sent or admitted by an honest node at event `i` counts for an honest node
`y` at an AC entry of its event `k` at or after the relay deadline, before the slot `a.slot + 2`,
when `y` restarts only up to the start of `a`'s slot. -/
theorem ptc_counts_of_service (hv : (epbsSystem ep V).Valid r) {b : Time}
    (hsvc : ACServiceBefore r b) {x : V} {i : Nat} {a : PtcVote (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.ptc a))
    (hi0 : 0 ≤ evtTime r i) {y : V} {k q : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y k))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y k)))}
    (hy : r.2.point.HonestAt y (evtTime r k)) (he : (eventLog r y k)[q]? = some e)
    (hℓ : e.cut = .ac ℓ) (hdb : deadline r y k (evtTime r i) r.1.ΔAC ≤ b)
    (hd : deadline r y k (evtTime r i) r.1.ΔAC ≤ evtTime r k)
    (hk2 : evtTime r k < 4 * r.1.ΔAC * (a.slot + 2 : Nat))
    (hrs : ∀ j ≤ k, RestartAt r y j → evtTime r j ≤ 4 * r.1.ΔAC * a.slot) :
    (Reads.atCut r y k).node.ac.ptc.counts a := by
  have hkl : k < r.2.events.length := by
    by_contra! hn
    simp [eventLog, List.getElem?_eq_none hn] at he
  obtain ⟨-, -, k', p', e', hearl, he', hcase, hlt, -⟩ :=
    hsvc.message x i (.ptc a) hx hs hi0 y k q e ℓ hy he hℓ hdb hd
  have hk'k : k' ≤ k := by rcases hearl with h | ⟨h, -⟩ <;> omega
  have hk'lt : k' < k := by
    rcases Nat.lt_or_eq_of_le hk'k with h | rfl
    · exact h
    · exact absurd (hlt.trans_le hd) (lt_irrefl _)
  have hk'l : k' < r.2.events.length := by omega
  have hslot_le : ∀ t, 0 ≤ t → t ≤ evtTime r k →
      (params (Reads.atCut r y k')).slot t ≤ a.slot + 1 := by
    intro t ht0 htk
    by_contra hcon
    have h1 := (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y k')) ht0
      ((a.slot : Int) + 2)).2 (by omega)
    have h2 : (4 * r.1.ΔAC * ((a.slot : Int) + 2) : Int) ≤ t := h1
    have h3 : ((a.slot + 2 : Nat) : Int) = (a.slot : Int) + 2 := by push_cast; ring
    rw [h3] at hk2
    linarith
  have hmem := List.mem_of_getElem? he'
  have hpost := entry_ptc_cut hv he'
  -- the ballot counts at the cut after `k'`
  have hcnt : (Reads.atCut r y (k' + 1)).node.ac.ptc.counts a := by
    rcases hcase with ⟨-, ℓ', hℓ', hcall⟩ | ⟨u, hu⟩ | ⟨-, -, hret, -⟩
    · have hE : PtcEntry a e' := ptcEntry_iff.mpr ⟨ℓ', hℓ', Or.inl hcall⟩
      obtain ⟨t, hev⟩ := sends_iff.mp (sends_of_entry hmem fun hS => silent_ptc hS a hE)
      have ht : evtTime r k' = t := by
        rcases hev with hev | ⟨o, hev⟩ <;> exact evtTime_of hev
      have hb := timeOk_atCut' hv y hk'l
      rw [ht] at hb
      have ht0 : 0 ≤ t := (timeOk_iff.mp hb).1.trans (timeOk_iff.mp hb).2
      have hwin := hslot_le t ht0 (ht ▸ evtTime_le_evtTime hv hk'k hkl)
      exact (PtcFrame.event y ht0 hev).phit hb (ptcInv_iff.mp (ptcInv hv y k')).1 a hwin e' hmem hE
    · exact Or.inl (List.mem_map.mpr ⟨_, hpost _ hu, rfl⟩)
    · exact counts_mono hret fun z hz => hpost z (List.mem_filter.mp hz).1
  obtain ⟨j₀, hk'j₀, hj₀k⟩ : ∃ j₀, k' + 1 = j₀ ∧ j₀ ≤ k := ⟨k' + 1, rfl, hk'lt⟩
  subst hk'j₀
  -- a ballot of `a`'s slot pooled after `k'`, stamped at an event before
  obtain ⟨x₀, hx₀, hx₀s⟩ : ∃ x₀ ∈ (Reads.atCut r y (k' + 1)).node.ac.ptc, x₀.1.slot = a.slot := by
    rcases hcnt with hm | ⟨a₁, hm₁, -, -, -, h₁, -⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm
      exact ⟨x₀, hx₀, rfl⟩
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hm₁
      exact ⟨x₀, hx₀, h₁⟩
  have hP₀ := ptcInv_iff.mp (ptcInv hv y (k' + 1))
  obtain ⟨hx₀n, hx₀l⟩ := ptcSlotOk_iff.mp hP₀.2.1 x₀ hx₀
  obtain ⟨e₁, hej, hse', hxe⟩ := hP₀.2.2 x₀ hx₀
  obtain ⟨te, hse⟩ := sends_iff.mp hse'
  have hSx : (4 * r.1.ΔAC * a.slot : Int) ≤ x₀.2 :=
    (ProtocolBlocks.ts_le_iff_le_slot (params (Reads.atCut r y (k' + 1))) hx₀n a.slot).2
      (by rw [← hx₀s]; exact_mod_cast hx₀l)
  have hno : ∀ j, k' + 1 ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w) := by
    intro j h1 h2 w hj
    have hjt := hrs j h2.le (atCut_succ_restart (r := r) y hj).2.1
    have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hj).1
    have hel : e₁ < j := lt_of_lt_of_le hej h1
    have hk := List.pairwise_iff_getElem.mp hv.sorted e₁ j (by omega) hjl hel
    have hej' := (List.getElem?_eq_some_iff.mp hj).2
    have hee : ∃ ev, r.2.events[e₁]? = some ev ∧ ev.phase ≠ 0 := by
      rcases hse with h | ⟨o, h⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
      · exact ⟨_, h, by simp [Event.phase]⟩
    obtain ⟨ev, hev, hph⟩ := hee
    rw [(List.getElem?_eq_some_iff.mp hev).2, hej'] at hk
    have hte : evtTime r e₁ = ev.time := evtTime_of hev
    have htj : evtTime r j = w := evtTime_of hj
    rw [hte] at hxe
    rw [htj] at hjt
    rcases hk with hk | ⟨hk, hk'⟩
    · change ev.time < w at hk
      linarith
    · simp [Event.phase] at hk'
      exact hph hk'
  exact counts_mono hcnt (ptc_persist hv y hj₀k hno)

open Classical in
/-- **R8 and R9 of the Sleepy deadline replay.** For every ready, held proposal `B` of a Sleepy
run served through its horizon, and every honest deadline cast of its slot, on any cast input `A`
that keeps the cut's PTC pool and is kept into the next cut: a slot-`k` PTC ballot of `A` stamped
before the freeze counts in the proposer's read, and every slot-`k` PTC ballot of the proposer's
read counts in `A` (the eighth and ninth conjuncts of `DeadlineReplayCompare`). -/
theorem deadlinePtc_sleepy :
    ∀ (r : (epbsSystem ep V).Run), SleepyRun r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ {i : Nat} {B : Beacon (Fintype.card V)}, Proposed ep r i B →
      ReadyRead ep r (r.2.key B.proposer) (evtTime r i) →
      r.2.point.HonestAt (r.2.key B.proposer) (evtTime r i + r.1.ΔAC) →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = B.slot →
      q.time = slotStart r B.slot + r.1.ΔAC → r.2.point.HonestAt y q.time →
      (∀ a ja, EmittedAt r a ja → a.slot = B.slot → ja < j →
        a.target = ⟨B.root, .pending⟩) →
      let sp := Family.params (Reads.atCut r y j)
      ∀ (k : Nat) (p : Tally (Fintype.card V)), B.slot = k + 1 →
        p ∈ Reads.talliesAt r (r.2.key B.proposer) i → p.kind = .proposer →
        let P := eraseState (proposalRead ep r i (r.2.key B.proposer)
          (4 * r.1.ΔAC * (k + 1 : Nat))).node.ac
        ∀ A ap aq dp dq, WalkInput sp q false A →
          CastState r y j q h A →
          (Reads.atCut r y j).node.ac.ptc ⊆ A.ptc → CastLocks r y j h A →
          (∀ e ∈ A.blocks, e ∈ (Reads.atCut r y (j + 1)).node.ac.blocks ∨
            (eraseBlock e.1, e.2) ∈ (Reads.atCut r y (j + 1)).node.ac.blocks) →
          p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
          (∀ v t, (v, t) ∈ A.ptc → v.slot = k →
            t < Goldilocks.AC.freeze sp (k + 1) → P.ptc.counts v) ∧
          (∀ v t, (v, t) ∈ P.ptc → v.slot = k → A.ptc.counts v) := by
  intro r hrun hsvc _ i Q hQP hready _ y j q h hq hh hs ht hy _ sp k p hk hp _ P
    A _ _ _ _ _ hCS hpre _ _ _ _
  have hv := hrun.1.1
  have hΔ := r.1.ΔAC_pos
  have hk0 : (0 : Time) ≤ 4 * r.1.ΔAC * k :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hΔ.le) (Int.natCast_nonneg _)
  have hcast : ((k + 1 : Nat) : Time) = (k : Time) + 1 := by push_cast; ring
  have h2 : ((k + 2 : Nat) : Time) = (k : Time) + 2 := by push_cast; ring
  -- the proposer's tick and AC entry
  have hil := (List.getElem?_eq_some_iff.mp hQP.1).1
  have hi : r.2.events[i]? = some (.tick (r.2.key Q.proposer) (4 * r.1.ΔAC * (k + 1 : Nat))) := by
    rw [← hk]; exact hQP.1
  have hit : evtTime r i = 4 * r.1.ΔAC * (k + 1 : Nat) := Family.evtTime_of hi
  have hiH : evtTime r i ≤ r.2.horizon := by
    rw [evtTime_of_getElem hQP.1]; exact (hv.in_horizon _ (List.mem_of_getElem? hQP.1)).2
  have hyi : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r i) := hready.2.2.1
  obtain ⟨idx, en, hen, hpe⟩ := (mem_talliesAt_iff hv).mp hp
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac hen hpe
  have hrsP : ∀ l ≤ i, RestartAt r (r.2.key Q.proposer) l → evtTime r l ≤ 4 * r.1.ΔAC * k := by
    intro l hl hR
    have hli : evtTime r l ≤ evtTime r i := Family.evtTime_le_evtTime hv hl hil
    have := ready_restart_le hv hready hR hli
    rw [hit] at this
    refine this.trans (max_le hk0 ?_)
    rw [hcast]; linarith
  -- the cast event and its AC entry
  obtain ⟨⟨-, -, ec, hec, ℓc, hℓc, -⟩, hjt, -, -⟩ := head_cast_sends hv hq hh
  obtain ⟨qc, hqc⟩ := List.mem_iff_getElem?.mp hec
  obtain ⟨ev, hev, -⟩ := cast_event r hv hq hh
  have hjl := (List.getElem?_eq_some_iff.mp hev).1
  have hjt' : evtTime r j = 4 * r.1.ΔAC * (k + 1 : Nat) + r.1.ΔAC := by
    rw [hjt, ht, hk]; rfl
  have hjH : evtTime r j ≤ r.2.horizon := by
    rw [evtTime_of_getElem hev]; exact (hv.in_horizon _ (List.mem_of_getElem? hev)).2
  have hyj : r.2.point.HonestAt y (evtTime r j) := hjt ▸ hy
  have hrsY : ∀ l ≤ j, RestartAt r y l → evtTime r l ≤ 4 * r.1.ΔAC * k := by
    intro l hl hR
    have := head_cast_restarts hv hq hh l hl hR
    rwa [hs, hk, Nat.add_sub_cancel] at this
  obtain ⟨-, -, -, -, -, -, -, -, hpost, -⟩ := castState_iff.mp hCS
  refine ⟨fun w t hw hwk htf => ?_, fun w t hw hwk => ?_⟩
  · -- the caster's frozen ballot reaches the proposer's read
    obtain ⟨e, hej, hse, het⟩ := pool_ptc_admitted hv (hpost hw)
    have hei : evtTime r e ≤ evtTime r j := evtTime_le_evtTime hv (by omega) hjl
    have hye : r.2.point.HonestAt y (evtTime r e) :=
      fun hf => hyj (r.2.point.faultyAt_mono hei hf)
    rw [Family.freeze_succ] at htf
    have hdl := deadline_le (r := r) (y := r.2.key Q.proposer) (k := i) (τ := evtTime r e)
      (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * k) hrsP
    have hd : deadline r (r.2.key Q.proposer) i (evtTime r e) r.1.ΔAC ≤ evtTime r i := by
      refine hdl.trans ?_
      rw [hit, hcast]
      have : max (evtTime r e) (4 * r.1.ΔAC * k) ≤ 4 * r.1.ΔAC * k + 3 * r.1.ΔAC :=
        max_le (by rw [het]; exact htf.le) (by linarith)
      linarith
    have hcnt := ptc_counts_of_service hv hsvc hye hse (evtTime_nonneg hv e) hyi hen hℓ
      (hd.trans hiH) hd (by rw [hit, hwk, h2, hcast]; nlinarith)
      (fun l hl hR => hwk ▸ hrsP l hl hR)
    have hi0 : (0 : Time) ≤ 4 * r.1.ΔAC * (k + 1 : Nat) := by positivity
    exact counts_mono hcnt (ptc_sub_proposalRead _ i hi0)
  · -- the proposer's ballot reaches the caster's input
    obtain ⟨e, hei, hse, het⟩ := pool_ptc_admitted hv (proposalRead_sub_ptc hv hi _ hw)
    have hle : evtTime r e ≤ evtTime r i := evtTime_le_evtTime hv (by omega) hil
    have hve : r.2.point.HonestAt (r.2.key Q.proposer) (evtTime r e) :=
      fun hf => hyi (r.2.point.faultyAt_mono hle hf)
    have hdl := deadline_le (r := r) (y := y) (k := j) (τ := evtTime r e)
      (δ := r.1.ΔAC) (S := 4 * r.1.ΔAC * k) hrsY
    have hd : deadline r y j (evtTime r e) r.1.ΔAC ≤ evtTime r j := by
      refine hdl.trans ?_
      rw [hjt']
      have : max (evtTime r e) (4 * r.1.ΔAC * k) ≤ 4 * r.1.ΔAC * (k + 1 : Nat) :=
        max_le (hle.trans hit.le) (by rw [hcast]; linarith)
      linarith
    have hcnt := ptc_counts_of_service hv hsvc hve hse (evtTime_nonneg hv e) hyj hqc hℓc
      (hd.trans hjH) hd (by rw [hjt', hwk, h2, hcast]; nlinarith)
      (fun l hl hR => hwk ▸ hrsY l hl hR)
    exact counts_mono hcnt fun z hz => hpre hz

end Consensus.EpbsGoldilocks

end

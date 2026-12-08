module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Net
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.NoEarlyCopyRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RestartSince
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenCall
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnCarriedRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SeedAssembly
import ConsensusLean.Lemmas.Model.SysLog
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The message row for any delivery deadline

`netService_message` reads the message row of `NetService` off `Healthy`. Its argument uses the
regime only for one fact: the designated publication of an honest send is held by the recipient
by a deadline. This module isolates that argument (`msgCall_of_held`), takes the holding from
any `Delivers` premise (`msgCall_of_delivers`), and supplies the participation such a premise
asks for: a node that makes a call has been awake since its last restart
(`awake_since_lastRestart`). The pre-stop (`SyncUntil`) and post-stop (`PSync`) rows of the
outage regime and the sleepy rows are instances. -/

public section

namespace Consensus.EpbsGoldilocks

open Family Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A node that ticks or receives at `t` has been awake since its last restart**, or since any
`w ≥ 0` at or after every earlier restart event of it: a sleep in `[w, t]` ends in a wake, and
every honest wake is a restart event before the call. -/
theorem awake_since_of_sends (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t w : Time}
    (he : r.2.SendsAt y j t) (hw : 0 ≤ w)
    (bound : ∀ k < j, ∀ u, r.2.events[k]? = some (.restart y u) → u ≤ w) :
    (∀ u, lastRestart r y j = some u → u ≤ w) ∧ r.2.point.AwakeOnClosed y w t := by
  have valid : r.2.ExecutionValid := hv
  obtain ⟨ev, hev, hnode, htime, hphase⟩ : ∃ ev, r.2.events[j]? = some ev ∧ ev.node = y ∧
      ev.time = t ∧ 0 < ev.phase := by
    rcases he with h | ⟨o, h⟩
    · exact ⟨_, h, rfl, rfl, Nat.zero_lt_one⟩
    · exact ⟨_, h, rfl, rfl, Nat.zero_lt_two⟩
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp hev).1
  have hmem := List.mem_of_getElem? hev
  have hawake : r.1.awake y t = true := by
    rcases he with h | ⟨o, h⟩
    · exact hv.tick_awake _ _ (List.mem_of_getElem? h)
    · exact hv.deliver_awake _ _ _ (List.mem_of_getElem? h)
  have hhon : r.2.point.HonestAt y t := htime ▸ hnode ▸ valid.honest_only _ hmem
  have hhor : t ≤ r.2.horizon := htime ▸ (valid.in_horizon _ hmem).2
  -- a restart event of `y` at a time `≤ t` comes before the call
  have before {k : Nat} {u : Time} (hk : r.2.events[k]? = some (.restart y u)) (hut : u ≤ t) :
      k < j := by
    by_contra! hjk
    rcases hjk.lt_or_eq with hjk | rfl
    · have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hk).1
      have hs := List.pairwise_iff_getElem.mp valid.sorted j k hj hkl hjk
      rw [(List.getElem?_eq_some_iff.mp hev).2] at hs
      rw [(List.getElem?_eq_some_iff.mp hk).2] at hs
      rcases hs with h | ⟨_, h'⟩
      · rw [htime] at h; exact absurd hut (not_le.mpr h)
      · change ev.phase ≤ 0 at h'; omega
    · rw [hev] at hk
      cases hk
      simp only [Model.Event.phase] at hphase
      omega
  refine ⟨fun u hu => ?_, fun v hwv hvt => ?_⟩
  · obtain ⟨k, hkj, hR, rfl⟩ := lastRestart_spec hu
    obtain ⟨u, hk⟩ := Family.restart_event hv hR
    have hkt : evtTime r k = u := Family.evtTime_of hk
    rcases hkj.lt_or_eq with hkj | rfl
    · exact hkt ▸ bound k hkj u hk
    · rw [hev] at hk
      cases hk
      simp only [Model.Event.phase] at hphase
      omega
  · by_contra hv'
    have hv0 : r.1.awake y v = false := Bool.eq_false_iff.mpr hv'
    -- the first wake after `v`
    have wake : ∀ n : Nat, ∀ q, r.1.awake y q = true → q - v = n → v < q →
        ∃ q', v < q' ∧ q' ≤ q ∧ Wakes r.1 y q' := by
      intro n
      induction n with
      | zero => intro q _ hn hq; unfold Time at *; omega
      | succ n ih =>
        intro q hq hn hvq
        cases hp : r.1.awake y (q - 1) with
        | false => exact ⟨q, hvq, le_rfl, hq, hp⟩
        | true =>
          have hne : q - 1 ≠ v := fun h => by rw [h, hv0] at hp; cases hp
          unfold Time at *
          obtain ⟨q', h1, h2, h3⟩ := ih (q - 1) hp (by omega) (by omega)
          exact ⟨q', h1, by omega, h3⟩
    unfold Time at *
    obtain ⟨q, hvq, hqt, hwake⟩ :=
      wake (t - v).toNat t hawake (Int.toNat_of_nonneg (by omega)).symm
      (lt_of_le_of_ne hvt (fun h => by rw [h, hawake] at hv0; cases hv0))
    have hmemq := valid.wake_restart y q (lt_of_le_of_lt (hw.trans hwv) hvq) (hqt.trans hhor)
      (fun hf => hhon (r.2.faultyAt_mono hqt hf)) hwake
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmemq
    have := bound k (before hk hqt) q hk
    omega

/-- **The last restart is at least every restart up to the cut.** -/
theorem le_lastRestart (hv : (epbsSystem ep V).Valid r) {y : V} {j k : Nat} (hk : k ≤ j)
    (hR : RestartAt r y k) : ∃ w, lastRestart r y j = some w ∧ evtTime r k ≤ w := by
  classical
  let L := (List.range (j + 1)).filter fun n => decide (RestartAt r y n)
  have hmem : k ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hR⟩
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  obtain ⟨l, hl⟩ : ∃ l, L.getLast? = some l := ⟨L.getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hkl : k ≤ l := by
    rw [List.getLast?_eq_some_getLast hne] at hl
    obtain rfl := Option.some.inj hl
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hmem
    rw [List.getLast_eq_getElem]
    rcases Nat.lt_or_ge a (L.length - 1) with h | h
    · exact (List.pairwise_iff_getElem.mp hsorted a (L.length - 1) ha (by omega) h).le
    · have : a = L.length - 1 := by omega
      subst this; exact le_rfl
  have hlL : l ∈ L := List.mem_of_getLast? hl
  have hRl : RestartAt r y l := of_decide_eq_true (List.mem_filter.mp hlL).2
  have hlen : l < r.2.events.length := hRl.choose_spec.1.1
  refine ⟨evtTime r l, ?_, evtTime_mono hv hkl hlen⟩
  unfold lastRestart
  change L.getLast?.map (evtTime r) = _
  rw [hl]; rfl

/-- The time of a node's last restart before cut `j`, or `0` if it never restarted. -/
noncomputable def restartFloor (y : V) (j : Nat) : Time := (lastRestart r y j).elim 0 id

theorem restartFloor_nonneg (hv : (epbsSystem ep V).Valid r) (y : V) (j : Nat) :
    0 ≤ restartFloor (r := r) y j := by
  unfold restartFloor
  cases h : lastRestart r y j with
  | none => exact le_rfl
  | some w =>
    obtain ⟨k, -, -, rfl⟩ := lastRestart_spec h
    exact evtTime_nonneg hv k

/-- **A node making a call has been awake since its last restart** (or since `0`). -/
theorem awake_since_lastRestart (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat} {t : Time}
    (he : r.2.SendsAt y j t) : r.2.point.AwakeOnClosed y (restartFloor (r := r) y j) t := by
  refine (awake_since_of_sends hv he (restartFloor_nonneg hv y j) ?_).2
  intro k hk u hu
  obtain ⟨-, hR, -⟩ := Family.atCut_succ_restart (r := r) y hu
  obtain ⟨w, hw, hkw⟩ := le_lastRestart hv hk.le hR
  have hku : evtTime r k = u := Family.evtTime_of hu
  unfold restartFloor
  rw [hw]
  simpa [hku] using hkw

/-- **A held designated publication yields a message call by the deadline.** Let an honest `x`
send or admit `m` at event `i`, and let `y` hold every non-attestation object `x` releases at
`i`'s time by `D ≥ evtTime r i`. Then `y` makes a message call of `m` at an event `k` no later
than `D`. This is the regime-independent core of `netService_message`. -/
theorem msgCall_of_held (hv : (epbsSystem ep V).Valid r) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hsa : SendOrAdmitAt r x i m) {y : V} {D : Time} (hiD : evtTime r i ≤ D)
    (hheld : ∀ O, r.2.releases x O (evtTime r i) →
      ¬ (Model.protoOf (epbsFamily ep) r.1).isFGAtt O → CommLog.Held r.2.point r.2.log y O D) :
    ∃ k, MsgCallAt r y k m ∧ evtTime r k ≤ D := by
  have hne := noEarlyCopy_of_valid hv
  have hcs : ReleaseCarriedSeen r := (releaseCarriedSeen_iff r).mpr
    fun _ _ _ hs _ hO _ ho _ hm => Family.release_carried_seen_own hv hs hO ho hm
  have hsend := released_of_sendOrAdmit hsa
  obtain ⟨O, o, hdes, hearly⟩ := (noEarlyCopy_iff r).mp hne x i m hx hsa
  obtain ⟨hO, hnf, ho, hm, ha, hnfut, hcase⟩ := (designated_iff r x i m O o).mp hdes
  have hτ := evtTime_nonneg hv i
  generalize hτdef : evtTime r i = τ at hx hsend hτ hnfut hearly hiD hheld
  obtain ⟨t', ht', hsr, -⟩ := hheld O ⟨i, hsend, hO⟩ hnf
  rcases hsr with ⟨k, hsk, hOk⟩ | ⟨k, hek⟩
  · obtain ⟨htk, hkl⟩ := sendsAt_time hsk
    rcases hcase with ⟨hsig, hcall⟩ | hcar
    · have hyx : y = x := by
        rcases release_signer hsk hOk with h | h <;> rw [hsig] at h
        · cases h
        · exact (r.2.key.symm.injective (Option.some.inj h)).symm
      subst hyx
      exact ⟨i, hcall, hτdef ▸ hiD⟩
    · obtain ⟨k', hk', hcall⟩ :=
        msgCallAt_of_seen r y ((releaseCarriedSeen_iff r).mp hcs _ _ _ hsk _ hOk _ hcar _ hm) hm ha
      exact ⟨k', hcall, (evtTime_mono hv (Nat.lt_succ_iff.mp hk') hkl).trans (htk ▸ ht')⟩
  · have htk : evtTime r k = t' := evtTime_of_getElem hek
    have hkl : k < r.2.events.length := (List.getElem?_eq_some_iff.mp hek).1
    rcases msgCallAt_of_deliver hv hek ho hm ha with ⟨k', hk', hcall⟩ | hfut
    · exact ⟨k', hcall, (evtTime_mono hv hk' hkl).trans (htk ▸ ht')⟩
    · exfalso
      by_cases hlt : t' < τ
      · exact hearly y k t' hek hlt hfut
      · exact hnfut y k t' hek (not_lt.mp hlt) hfut

/-- **The message row for any delivery deadline.** Under `Delivers dl dlF cut`, an honest send
or admission of `m` at event `i` reaches every `y` honest at `dl a` and awake on `[a, dl a]`, for
a start `a ≥ evtTime r i` with `dl a` within `cut` and the horizon and `evtTime r i ≤ dl a`:
`y` makes a message call of `m` at an event no later than `dl a`. -/
theorem msgCall_of_delivers (hv : (epbsSystem ep V).Valid r) {dl dlF : Time → Time} {cut : Time}
    (hd : r.2.log.Delivers r.2.point dl dlF cut) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hsa : SendOrAdmitAt r x i m) {y : V} {a : Time} (ha : evtTime r i ≤ a)
    (hiD : evtTime r i ≤ dl a) (hcut : dl a ≤ cut) (hhor : dl a ≤ r.2.horizon)
    (hy : r.2.point.HonestAt y (dl a)) (hawake : r.2.point.AwakeOnClosed y a (dl a)) :
    ∃ k, MsgCallAt r y k m ∧ evtTime r k ≤ dl a :=
  msgCall_of_held hv hx hsa hiD fun O hO hnf =>
    hd.msgs x O _ hO hx hnf y a ha hcut hhor hy hawake

/-- From a nonnegative effective time, the deadline is measured from the later of that time and
the last restart. -/
theorem deadline_eq_restartFloor {y : V} {j : Nat} {e δ : Time}
    (he : 0 ≤ e) : deadline r y j e δ = max e (restartFloor (r := r) y j) + δ := by
  unfold deadline restartFloor
  cases lastRestart r y j with
  | none => simp only [Option.elim, max_eq_left he]
  | some w => rfl

/-- **The message row before the recipient deadline, for a GST-parametric delivery.** Let
`Delivers dl dlF cut` with `dl a = max a g + Δ − 1` for `a ≥ 0` (`PSync g`; `SyncUntil` is
`g = 0`). An honest send or admission of `m` at event `i` reaches a node `y` honest at its call
`j` (a tick or delivery at `t`), when the deadline from `max (evtTime r i) g` and `y`'s last
restart is at most `t` and its predecessor within `cut`: `y` makes a message call of `m` at an
earlier event strictly before that deadline. No participation premise: `y` has been awake since
its last restart. -/
theorem msgCall_before_deadline (hv : (epbsSystem ep V).Valid r) {dl dlF : Time → Time}
    {cut g : Time} (hd : r.2.log.Delivers r.2.point dl dlF cut)
    (hdl : ∀ a, 0 ≤ a → dl a = max a g + r.1.ΔAC - 1) {x : V} {i : Nat}
    {m : Message (Fintype.card V)} (hx : r.2.point.HonestAt x (evtTime r i))
    (hsa : SendOrAdmitAt r x i m) {y : V} {j : Nat} {t : Time} (hj : r.2.SendsAt y j t)
    (hy : r.2.point.HonestAt y t)
    (hD : deadline r y j (max (evtTime r i) g) r.1.ΔAC ≤ t)
    (hcut : deadline r y j (max (evtTime r i) g) r.1.ΔAC - 1 ≤ cut) :
    ∃ k < j, MsgCallAt r y k m ∧
      evtTime r k < deadline r y j (max (evtTime r i) g) r.1.ΔAC := by
  have hτ := evtTime_nonneg hv i
  have hΔ : (1 : Time) ≤ r.1.ΔAC := r.1.ΔAC_pos
  have hw0 := restartFloor_nonneg hv (r := r) y j
  set w := restartFloor (r := r) y j
  have hdeq := deadline_eq_restartFloor (r := r) (y := y) (j := j) (δ := r.1.ΔAC)
    (le_trans hτ (le_max_left (evtTime r i) g))
  set a := max (evtTime r i) w
  have ha0 : 0 ≤ a := le_trans hτ (le_max_left _ _)
  have hdla : dl a = deadline r y j (max (evtTime r i) g) r.1.ΔAC - 1 := by
    rw [hdl a ha0, hdeq]
    have : max (max (evtTime r i) w) g = max (max (evtTime r i) g) w := by
      rw [max_assoc, max_comm w g, ← max_assoc]
    rw [this]
  have hjt : evtTime r j = t := (sendsAt_time hj).1
  have hjl : j < r.2.events.length := (sendsAt_time hj).2
  have hhor : t ≤ r.2.horizon := by
    have := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon
      (j + 1) hjl
    rw [← hjt]; exact this
  have hlt : dl a < t := by rw [hdla]; linarith
  have hge : evtTime r i + r.1.ΔAC ≤ deadline r y j (max (evtTime r i) g) r.1.ΔAC := by
    rw [hdeq]; linarith [le_max_left (evtTime r i) g, le_max_left (max (evtTime r i) g) w]
  obtain ⟨k, hcall, hk⟩ := msgCall_of_delivers hv hd hx hsa (le_max_left _ _)
    (by rw [hdla]; linarith) (by rw [hdla]; exact hcut) (hlt.le.trans hhor)
    (honestAt_of_le hlt.le hy)
    (fun u hu hu' => awake_since_lastRestart hv hj u (le_trans (le_max_right _ _) hu)
      (hu'.trans hlt.le))
  have hkl : k < r.2.events.length := hcall.choose_spec.1.1
  refine ⟨k, lt_of_evtTime_lt hv hkl (by rw [hjt]; linarith), hcall, ?_⟩
  rw [hdla] at hk; linarith

end Consensus.EpbsGoldilocks

end

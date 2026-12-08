module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDriven

public section

open Consensus Consensus.Goldilocks Consensus.Goldilocks.Dynasty
open Shape Goldilocks.AsChainShape

namespace Consensus.Goldilocks.Dynasty.Simulation

private theorem tick_index_unique {p : Params} {A : NodeAC p} {cs : List (Cut A)}
    (hcal : (Compose.calendarCalls cs).Nodup) {i j : Nat}
    {l l' : ACLabel A} (hi : cs[i]? = some (.ac l))
    (hj : cs[j]? = some (.ac l')) (hl : l.call = .tick) (hl' : l'.call = .tick) :
    i = j := by
  rw [Compose.calendarCalls_eq, List.nodup_iff_pairwise_ne, List.pairwise_filterMap] at hcal
  have hneq (a b : Nat) (hab : a < b)
      (ha : cs[a]? = some (.ac l)) (hb : cs[b]? = some (.ac l')) : False := by
    obtain ⟨ha', ea⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hb', eb⟩ := List.getElem?_eq_some_iff.mp hb
    have h := List.pairwise_iff_getElem.mp hcal a b ha' hb' hab
    rw [ea, eb] at h
    exact h false (by simp [hl]) false (by simp [hl']) rfl
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (hneq i j h hi hj).elim
  · exact h
  · have hcal' := hcal
    obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.mp hj
    have hh := List.pairwise_iff_getElem.mp hcal' j i hj' hi' h
    rw [ei, ej] at hh
    exact (hh false (by simp [hl']) false (by simp [hl]) rfl).elim

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

private theorem tick_at_event_start (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (htick : l.call = .tick)
    (hp : (S.params (Model.pubOf E) hn).toParams.IsPublic
      ((nativeACTrace S epochOf rho hn).time k)) :
    ∃ i, rho.events[i]? = some (.tick (rho.key y)
      ((nativeACTrace S epochOf rho hn).time k)) ∧ k = nativeCutMap S epochOf rho hn i := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i', q, e, he', hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hm : false ∈ Compose.calendarCalls
      ((timedCutsAt S epochOf rho hn e.node i').map Prod.snd) := by
    apply (Compose.calendarCalls_mem _ false).mpr
    exact ⟨l, List.mem_map.mpr ⟨_, List.mem_of_getElem? hg, rfl⟩, by simpa using htick⟩
  rw [← calendarCalls_eq_compose S hn,
    calendarCalls_timedCutsAt S epochOf rho hn hv he'] at hm
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | deliver v o u => simp at hm
  | restart v u => simp at hm
  | tick v u =>
    have hclock := timedCutsAt_clock S epochOf rho hn hv he' rfl (List.mem_of_getElem? hg)
    have hu : (nativeACTrace S epochOf rho hn).time k = u := by
      simpa only [nativeACTrace_time_eq, Model.Event.time, Prod.fst] using hclock
    have hevent : rho.events[i']? = some (.tick (rho.key y) u) := by
      simpa only [show v = rho.key y from hkey] using he'
    have hq : NativeTickQuery S epochOf rho hn y (nativeCutMap S epochOf rho hn i') u
        (S.sign (Model.pubOf E) y u) i' := by
      rw [nativeTickQuery_iff]
      exact ⟨hevent, rfl, hu ▸ hp, rfl⟩
    obtain ⟨l0, hl0, ht0⟩ := engineTickCuts_head S epochOf rho hn (rho.key y) u
      (rho.stateBefore i' (rho.key y)) (hv.in_horizon _ (List.mem_of_getElem? hevent)).1
      (hv.tick_awake _ _ (List.mem_of_getElem? hevent)) (hu ▸ hp)
      (engine_poll_selected S epochOf rho hv _) (engine_outbox_due S epochOf rho hn hv _ i').2
    have hz : (timedCutsAt S epochOf rho hn (rho.key y) i')[0]? = some (u, .ac l0) := by
      rw [timedCutsAt_tick S epochOf rho hn _ _ _ hevent, List.getElem?_map,
        ← List.head?_eq_getElem?, hl0]
      rfl
    have hcal := nativeTickQuery_calendar S epochOf rho hn hv hq
    have hnd : (Compose.calendarCalls
        ((timedCutsAt S epochOf rho hn (rho.key y) i').map Prod.snd)).Nodup := by
      rw [hcal]; split <;> simp
    have hq0 : q = 0 := tick_index_unique hnd
      (by rw [List.getElem?_map]
          simpa only [Model.Event.node, show v = rho.key y from hkey,
            Option.map_some, Prod.snd] using
            congrArg (Option.map Prod.snd) hg)
      (by rw [List.getElem?_map, hz]; rfl) htick ht0
    refine ⟨i', hu ▸ hevent, ?_⟩
    simpa only [hq0, Nat.add_zero] using hk

/-- A signing update is followed by a real same-clock source report. Native
FG admissions may intervene and change the frame; no other update by this
reader intervenes. -/
theorem projectedTrace_report_after_update (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k r : Nat}
    {ell : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    (hu : AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y k r ell)
    (hsign : S.sign (Model.pubOf E) y ((projectedTrace S epochOf rho hn).time k) = true) :
    ∃ j ell', k < j ∧ (projectedTrace S epochOf rho hn).projAC.CallAt y j ell' ∧
      ell'.call = .toFG ∧
      (projectedTrace S epochOf rho hn).time j = (projectedTrace S epochOf rho hn).time k ∧
      (∀ q, k < q → q < j → ∀ s ellq,
        ¬ AC.UpdateAt (projectedTrace S epochOf rho hn).projAC y q s ellq) := by
  have hp : (S.params (Model.pubOf E) hn).toParams.IsPublic
      ((projectedTrace S epochOf rho hn).time k) := by
    refine ⟨4 * (r : Int) + 6, ?_⟩
    change (projectedTrace S epochOf rho hn).time k = _
    rw [show (projectedTrace S epochOf rho hn).time k =
      (S.params (Model.pubOf E) hn).ts r + 6 * (S.params (Model.pubOf E) hn).Δ
      from hu.2.2.1]
    simp only [AC.ACParams.ts]; ring
  have hc := (projectedTrace_projAC_callAt S epochOf rho hn y k ell).mp hu.1
  have htimes (a : Nat) : (nativeACTrace S epochOf rho hn).time a =
      (projectedTrace S epochOf rho hn).time a := by
    rw [nativeACTrace_time_eq, projectedTrace_time]
  obtain ⟨i, he, hk⟩ := tick_at_event_start S epochOf rho hn hv hc hu.2.1
    (by simpa only [htimes] using hp)
  rw [htimes] at he
  have hq : NativeTickQuery S epochOf rho hn y (nativeCutMap S epochOf rho hn i)
      ((projectedTrace S epochOf rho hn).time k) true i := by
    rw [nativeTickQuery_iff]
    exact ⟨he, rfl, hp, hsign.symm⟩
  have hcal := nativeTickQuery_calendar S epochOf rho hn hv hq
  have hm : true ∈ Compose.calendarCalls
      ((timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd) := by
    rw [hcal]; simp
  obtain ⟨l, hl, hcall⟩ := (Compose.calendarCalls_mem _ true).mp hm
  obtain ⟨tc, htc, htc'⟩ := List.mem_map.mp hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp htc
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl htc
  have ha := nativeTrace_at S epochOf rho hn he hj
  have hjpos : 0 < j := by
    by_contra! hz
    have hzero : j = 0 := by omega
    obtain ⟨l0, hc0, ht0, _⟩ := nativeTickQuery_first_call S epochOf rho hn hv hq
    have hn0 := (nativeACTrace_callAt S epochOf rho hn y _ l0).mp hc0
    have hlab := ha.2.2.2.2.1
    rw [hzero, Nat.add_zero, hn0.2, Option.some.injEq] at hlab
    have heq : l0 = l := Cut.ac.inj (hlab.trans htc')
    rw [heq, hcall] at ht0
    cases ht0
  have hcall' : (projectedTrace S epochOf rho hn).projAC.CallAt y
      (nativeCutMap S epochOf rho hn i + j) l := by
    apply (projectedTrace_projAC_callAt S epochOf rho hn _ _ _).mpr
    apply (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simpa only [Model.Event.node, Model.Run.ownKey, rho.key.symm_apply_apply] using ha.1
    · rw [ha.2.2.2.2.1, htc']
  have htime : (projectedTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i + j) =
      (projectedTrace S epochOf rho hn).time k := by
    rw [projectedTrace_time, ha.2.1]
    simpa only [Model.Event.time] using hclock
  refine ⟨nativeCutMap S epochOf rho hn i + j, l, by omega, hcall',
    by simpa using hcall, htime, ?_⟩
  intro q hkq hqj s ellq huq
  have hqt : (projectedTrace S epochOf rho hn).time q =
      (projectedTrace S epochOf rho hn).time k := by
    apply le_antisymm
    · exact htime ▸ projectedTrace_time_mono S epochOf rho hn hv hqj.le
    · exact projectedTrace_time_mono S epochOf rho hn hv hkq.le
  obtain ⟨i', he', hq'⟩ := tick_at_event_start S epochOf rho hn hv
    ((projectedTrace_projAC_callAt S epochOf rho hn y q ellq).mp huq.1) huq.2.1
    (by rw [htimes, hqt]; exact hp)
  have he'' : rho.events[i']? = some (.tick (rho.key y)
      ((projectedTrace S epochOf rho hn).time k)) := by simpa only [htimes, hqt] using he'
  obtain ⟨_, hi⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨_, hi'⟩ := List.getElem?_eq_some_iff.mp he''
  have hii : i = i' := hv.nodup.getElem_inj_iff.mp (hi.trans hi'.symm)
  rw [← hii, ← hk] at hq'
  omega

end Consensus.Goldilocks.Dynasty.Simulation

end

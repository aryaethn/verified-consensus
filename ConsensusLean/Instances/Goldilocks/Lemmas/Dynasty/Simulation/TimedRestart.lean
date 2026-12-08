module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Wake events in the native dynasty cut history -/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A restart engine event contributes its native AC restart at the event
boundary, rather than a replay of a stock node event. -/
theorem nativeACTrace_restart_at {i : Nat} {v : V} {t : Time}
    (he : rho.events[i]? = some (.restart v t)) :
    (nativeACTrace S epochOf rho hn).RestartAt (rho.ownKey v) (nativeCutMap S epochOf rho hn i) ∧
      (nativeACTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i) = t := by
  let st := (stateAt S epochOf rho hn v i).node
  let l : ACLabel (goldilocksNode (S.params (pubOf E) hn)) :=
    ⟨.restart, st.fg.toStore.toFrame,
      ((goldilocksNode (S.params (pubOf E) hn)).step (rho.ownKey v) st.ac
        st.fg.toStore.toFrame t .restart).2⟩
  have hg : (timedCutsAt S epochOf rho hn v i)[0]? = some (t, .ac l) := by
    rw [timedCutsAt_restart S epochOf rho hn v i t he, restartCuts_eq]
    rfl
  have h := nativeTrace_at S epochOf rho hn he hg
  simp only [Nat.add_zero] at h
  exact ⟨⟨l, (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr ⟨h.1, h.2.2.2.2.1⟩, rfl⟩,
    (nativeACTrace_time_eq S epochOf rho hn _).trans h.2.1⟩

private theorem exists_native_wake (f : Time → Bool) {u t : Time}
    (hu : f u = false) (ht : f t = true) (h : u ≤ t) :
    ∃ w, u < w ∧ w ≤ t ∧ f w = true ∧ f (w - 1) = false := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, t = u + n := ⟨(t - u).toNat, by unfold Time at *; omega⟩
  clear h
  induction n with
  | zero => simp [hu] at ht
  | succ n ih =>
    by_cases hft : f (u + n) = true
    · obtain ⟨w, h1, h2, h3⟩ := ih hft
      exact ⟨w, h1, by push_cast at h2 ⊢; linarith only [h2], h3⟩
    · refine ⟨u + (n + 1 : Nat), by push_cast; linarith only [Int.natCast_nonneg n],
        le_rfl, ht, ?_⟩
      have he : u + ((n + 1 : Nat) : Int) - 1 = u + n := by unfold Time at *; omega
      rw [he]
      simpa using hft

/-- An honest reader awake after sleeping has an actual native AC restart
between the two observations. -/
theorem nativeACTrace_restart_at_wake (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {u v : Time}
    (hy : rho.key y ∉ rho.faultyAt v) (hu : 0 ≤ u) (huv : u < v)
    (hs : ¬ (nativeACTrace S epochOf rho hn).awake y u)
    (hw : (nativeACTrace S epochOf rho hn).awake y v) :
    ∃ k, (nativeACTrace S epochOf rho hn).RestartAt y k ∧
      u < (nativeACTrace S epochOf rho hn).time k ∧ (nativeACTrace S epochOf rho hn).time k ≤
          v := by
  obtain ⟨hwv, _, hvh⟩ := (nativeTrace_awake_iff S epochOf rho hn y v).mp
    ((nativeACTrace_awake_iff S epochOf rho hn y v).mp hw)
  have hwu : E.awake (rho.key y) u = false := by
    by_contra h
    exact hs ((nativeACTrace_awake_iff S epochOf rho hn y u).mpr
      ((nativeTrace_awake_iff S epochOf rho hn y u).mpr
        ⟨by simpa using h, hu, huv.le.trans hvh⟩))
  obtain ⟨w, huw, hwv', hw1, hw2⟩ := exists_native_wake _ hwu hwv huv.le
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp
    (hv.wake_restart (rho.key y) w (by linarith only [hu, huw]) (hwv'.trans hvh)
      (fun hf => hy (rho.faultyAt_mono hwv' hf)) ⟨hw1, hw2⟩)
  obtain ⟨hr, ht⟩ := nativeACTrace_restart_at S epochOf rho hn he
  rw [Model.Run.ownKey, Equiv.symm_apply_apply] at hr
  exact ⟨_, hr, ht ▸ huw, ht ▸ hwv'⟩

private theorem native_index_eq (hv : rho.ExecutionValid)
    {i j : Nat}
        {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hi : rho.events[i]? = some e) (hj : rho.events[j]? = some e) : i = j := by
  obtain ⟨_, hi'⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨_, hj'⟩ := List.getElem?_eq_some_iff.mp hj
  exact hv.nodup.getElem_inj_iff.mp (hi'.trans hj'.symm)

/-- Calls before a node's restart have strictly earlier clocks. The engine
phase order excludes a tick or receipt at the restart's time before it. -/
theorem nativeTrace_before_restart (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j i : Nat} {t : Time}
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).CallAt y j c)
    (hj : j < nativeCutMap S epochOf rho hn i)
    (he : rho.events[i]? = some (.restart (rho.key y) t)) :
    (nativeTrace S epochOf rho hn).time j < t := by
  obtain ⟨k, a, e, hk, haddr, ht, hnode, _⟩ := nativeTrace_time_event S epochOf rho hn hv hc.2
  have hki : k < i := by
    by_contra! h
    have := nativeCutMap_mono S epochOf rho hn h
    omega
  have hy : e.node = rho.key y := by
    rw [← hc.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  rw [ht]
  rcases Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hk he hki with h | ⟨hs, hp⟩
  · exact h
  · cases e with
    | tick => simp [Model.Event.phase] at hp
    | deliver => simp [Model.Event.phase] at hp
    | restart v s =>
      change v = rho.key y at hy
      change s = t at hs
      subst v s
      exact (hki.ne (native_index_eq S epochOf rho hv hk he)).elim

/-- A first AC call after sleeping is the native restart call generated by
the intervening wake event. -/
theorem nativeACTrace_restart_of_sleep (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))} {u : Time}
    (hy : rho.key y ∉ rho.faultyAt ((nativeACTrace S epochOf rho hn).time k))
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (hu : 0 ≤ u)
    (huk : u < (nativeACTrace S epochOf rho hn).time k)
    (hs : ¬ (nativeACTrace S epochOf rho hn).awake y u)
    (hprev : ∀ j < k, ∀ l', (nativeACTrace S epochOf rho hn).CallAt y j l' →
      (nativeACTrace S epochOf rho hn).time j < u) : l.call = .restart := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  have hw := nativeTrace_awake_of_call S epochOf rho hn hv hcn
  obtain ⟨hwk, _, hkh⟩ := (nativeTrace_awake_iff S epochOf rho hn y _).mp hw
  have hwu : E.awake (rho.key y) u = false := by
    by_contra h
    exact hs ((nativeACTrace_awake_iff S epochOf rho hn y u).mpr
      ((nativeTrace_awake_iff S epochOf rho hn y u).mpr
        ⟨by simpa using h, hu, huk.le.trans (by rwa [nativeACTrace_time_eq])⟩))
  rw [← nativeACTrace_time_eq S epochOf rho hn] at hwk
  obtain ⟨w, huw, hwk', hw1, hw2⟩ := exists_native_wake _ hwu hwk huk.le
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp
    (hv.wake_restart (rho.key y) w (by linarith only [hu, huw])
      (hwk'.trans (by rwa [nativeACTrace_time_eq]))
      (fun hf => hy (rho.faultyAt_mono hwk' hf)) ⟨hw1, hw2⟩)
  obtain ⟨⟨l', hr, hl'⟩, ht⟩ := nativeACTrace_restart_at S epochOf rho hn he
  have hkey : rho.ownKey (rho.key y) = y := rho.key.symm_apply_apply y
  rw [hkey] at hr
  have hkr : k ≤ nativeCutMap S epochOf rho hn i := by
    by_contra! h
    have := hprev _ h l' hr
    rw [ht] at this
    exact (not_lt_of_ge huw.le) this
  have heq : k = nativeCutMap S epochOf rho hn i := by
    by_contra h
    have hlt := nativeTrace_before_restart S epochOf rho hn hv hcn
      (lt_of_le_of_ne hkr h) he
    rw [← nativeACTrace_time_eq S epochOf rho hn] at hlt
    exact (not_lt_of_ge hwk') hlt
  rw [← heq] at hr
  cases Option.some.inj (hr.2.symm.trans hc.2)
  exact hl'

/-- A restart event has a preceding sleep strictly later than every earlier
AC call of the same node. -/
theorem nativeACTrace_sleep_at_restart (hv : rho.ExecutionValid)
    {i : Nat} {y : Fin (Fintype.card V)} {t : Time}
    (he : rho.events[i]? = some (.restart (rho.key y) t)) :
    ∃ u : Time, 0 ≤ u ∧ u <
        (nativeACTrace S epochOf rho hn).time (nativeCutMap S epochOf rho hn i) ∧
      ¬ (nativeACTrace S epochOf rho hn).awake y u ∧
      ∀ j < nativeCutMap S epochOf rho hn i, ∀ l,
        (nativeACTrace S epochOf rho hn).CallAt y j l → (nativeACTrace S epochOf rho hn).time j <
            u := by
  obtain ⟨_, ht⟩ := nativeACTrace_restart_at S epochOf rho hn he
  obtain ⟨ht0, _, hs⟩ := hv.restart_at_wake _ _ (List.mem_of_getElem? he)
  refine ⟨t - 1, Int.le_sub_one_of_lt ht0, ht ▸ sub_one_lt t, ?_, ?_⟩
  · intro h
    have hw := ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      ((nativeACTrace_awake_iff S epochOf rho hn y _).mp h)).1
    rw [hs] at hw
    cases hw
  · intro j hj l hc
    have hcn := (nativeACTrace_callAt S epochOf rho hn y j l).mp hc
    have hlt := nativeTrace_before_restart S epochOf rho hn hv hcn hj he
    have hw := ((nativeTrace_awake_iff S epochOf rho hn y _).mp
      (nativeTrace_awake_of_call S epochOf rho hn hv hcn)).1
    have hne : (nativeTrace S epochOf rho hn).time j ≠ t - 1 := by
      intro heq
      rw [heq, hs] at hw
      cases hw
    rw [nativeACTrace_time_eq]
    unfold Time at *
    omega

end Consensus.Goldilocks.Dynasty.Simulation

end

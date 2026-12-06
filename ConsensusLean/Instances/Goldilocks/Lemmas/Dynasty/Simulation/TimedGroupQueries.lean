module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels

public section

/-! # Origins of whole native groups

Matching projected groups cover exactly one native engine event. The
unconditional calendar distinguishes tick groups from receipts and restarts.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeCutMap_unique_nonempty {i i' : Nat}
    (hi : 0 < (nativeEventAddresses S P rho hn i).length)
    (hi' : 0 < (nativeEventAddresses S P rho hn i').length)
    (he : nativeCutMap S P rho hn i = nativeCutMap S P rho hn i') : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · have hm := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ] at hm
    omega
  · exact h
  · have hm := nativeCutMap_mono S P rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ] at hm
    omega

theorem nativeTrace_group_origin
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hg : tr.GroupAtWith labels y j t tag) :
    ∃ i e, rho.events[i]? = some e ∧ j = nativeCutMap S P rho hn i ∧
      rho.ownKey e.node = y ∧
      labels y j t tag = (timedCutsAt S P rho hn e.node i).map Prod.snd := by
  obtain ⟨hne, hat, hall⟩ := hg
  have hlen : 0 < (labels y j t tag).length := List.length_pos_iff.mpr hne
  obtain ⟨hnode, htime, hevent, hpos, hlabel⟩ := hat 0 hlen
  simp only [Nat.add_zero] at hnode htime hevent hpos hlabel
  rw [hnodes] at hnode
  rw [hpositions] at hpos
  rw [hlabels] at hlabel
  obtain ⟨i, q, e, he, hq, hj, hn'⟩ := nativeTrace_origin S P rho hn hlabel
  have ht := nativeTrace_at S P rho hn he hq
  have hq0 : q = 0 := by
    have hp := ht.2.2.2.1
    rw [← hj] at hp
    exact hp.symm.trans hpos
  subst q
  simp only [Nat.add_zero] at hj
  refine ⟨i, e, he, hj, hn'.symm.trans hnode, ?_⟩
  apply List.ext_getElem
  · have hid : (nativeTrace S P rho hn).event j = i := by
      rw [hj]
      simpa only [Nat.add_zero] using ht.2.2.1
    apply Nat.le_antisymm
    · have hlast := hat ((labels y j t tag).length - 1) (by omega)
      rw [hevents, hevents] at hlast
      obtain ⟨a, f, hf, ha, hidx⟩ := nativeTrace_event_origin S P rho hn
        (List.getElem?_eq_some_iff.mp he).1 (hlast.2.2.1.trans hid)
      cases he.symm.trans hf
      rw [List.length_map]
      omega
    · have hlast := nativeTrace_at S P rho hn he
        (List.getElem?_eq_getElem (show (timedCutsAt S P rho hn e.node i).length - 1 <
          (timedCutsAt S P rho hn e.node i).length from by
            have := (List.getElem?_eq_some_iff.mp hq).1
            omega))
      have heq : tr.event (nativeCutMap S P rho hn i +
          ((timedCutsAt S P rho hn e.node i).length - 1)) = tr.event j := by
        rw [hevents, hevents]
        exact hlast.2.2.1.trans hid.symm
      obtain ⟨_, hbound⟩ := hall _ heq
      rw [List.length_map]
      omega
  · intro k hk hk'
    have ht' := nativeTrace_at S P rho hn he
      (List.getElem?_eq_getElem (show k < (timedCutsAt S P rho hn e.node i).length from by
        simpa using hk'))
    have hl := (hat k hk).2.2.2.2
    rw [hlabels] at hl
    have heq : (j + k) = nativeCutMap S P rho hn i + k := congrArg (· + k) hj
    have hl' := (congrArg (fun z => (nativeTrace S P rho hn).label z) heq).symm.trans hl
    rw [ht'.2.2.2.2.1, Option.some.injEq] at hl'
    rw [List.getElem_map]
    exact hl'.symm

theorem nativeTrace_tick_origin (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    (hcal : Compose.TickCalendar labels)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool}
    (hg : tr.GroupAtWith labels y j t (.tick x due)) :
    ∃ i, NativeTickQuery S P rho hn y j t due i := by
  obtain ⟨i, e, he, hj, hn', hl⟩ :=
    nativeTrace_group_origin S P rho hn tr hnodes hevents hpositions hlabels labels hg
  have hclock : e.time = t := by
    have hlen : 0 < (labels y j t (.tick x due)).length :=
      List.length_pos_iff.mpr hg.1
    have hnlen : 0 < (timedCutsAt S P rho hn e.node i).length := by
      rw [hl, List.length_map] at hlen; exact hlen
    have hq := List.getElem?_eq_getElem hnlen
    have hz := nativeTrace_at S P rho hn he hq
    have hc' := timedCutsAt_clock S P rho hn hv he rfl (List.mem_of_getElem? hq)
    have htime := (hg.2.1 0 hlen).2.1
    simp only [Nat.add_zero] at htime hz
    rw [htimes, hj, hz.2.1] at htime
    exact hc'.symm.trans htime
  have hc := (Compose.tickCalendar_iff labels).mp hcal y j t x due
  rw [hl, ← calendarCalls_eq_compose S hn, calendarCalls_timedCutsAt S P rho hn hv he] at hc
  cases e with
  | deliver v o u => cases due <;> simp at hc
  | restart v u => cases due <;> simp at hc
  | tick v u =>
    have hvy : v = rho.key y := by
      change rho.key.symm v = y at hn'
      exact (rho.key.apply_symm_apply v).symm.trans (congrArg rho.key hn')
    change u = t at hclock
    subst v u
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · simp only [hp, ite_true, Model.Run.ownKey, rho.key.symm_apply_apply] at hc
      refine ⟨i, ?_⟩
      rw [nativeTickQuery_iff]
      refine ⟨he, hj, hp, ?_⟩
      cases hd : S.sign (pubOf E) y t <;> cases due <;> simp_all
    · simp only [hp, ite_false] at hc
      cases due <;> simp at hc

theorem nativeTickLabels_of_query (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool} {i : Nat}
    (hq : NativeTickQuery S P rho hn y j t due i)
    (hx : ∀ B acc, .fg (.block B acc) ∈
      (timedCutsAt S P rho hn (rho.key y) i).map Prod.snd → B.input = x) :
    nativeTickLabels S P rho hn tr proposer dg y j t x due =
      (timedCutsAt S P rho hn (rho.key y) i).map Prod.snd := by
  classical
  rw [nativeTickLabels_eq]
  have h : ∃ q, NativeTickQuery S P rho hn y j t due q ∧
      ∀ B acc, .fg (.block B acc) ∈
        (timedCutsAt S P rho hn (rho.key y) q).map Prod.snd → B.input = x := ⟨i, hq, hx⟩
  rw [dite_eq_left h]
  rw [nativeTickQuery_unique S P rho hn hv h.choose_spec.1 hq]

theorem nativeTrace_tick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool} {i : Nat}
    (hq : NativeTickQuery S P rho hn y j t due i)
    (hx : ∀ B acc, .fg (.block B acc) ∈
      (timedCutsAt S P rho hn (rho.key y) i).map Prod.snd → B.input = x) :
    tr.GroupAtWith (nativeEventLabels S P rho hn tr proposer dg) y j t (.tick x due) := by
  have hl := nativeTickLabels_of_query S P rho hn hv tr proposer dg hq hx
  have he := ((nativeTickQuery_iff S P rho hn y j t due i).mp hq).1
  have hj := ((nativeTickQuery_iff S P rho hn y j t due i).mp hq).2.1
  have hc := nativeTickQuery_calendar S P rho hn hv hq
  have hne : timedCutsAt S P rho hn (rho.key y) i ≠ [] := by
    intro h
    rw [h] at hc
    cases due <;> simp [Compose.calendarCalls_eq] at hc
  have hg := nativeTrace_groupAt S P rho hn hv tr hnodes htimes hevents hpositions hlabels
    (nativeEventLabels S P rho hn tr proposer dg) he hne (.tick x due)
    (by simpa only [nativeEventLabels_tick, Model.Run.ownKey,
      rho.key.symm_apply_apply, Model.Event.node, Model.Event.time, ← hj] using hl)
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply, Model.Event.node,
    Model.Event.time, ← hj] using hg

theorem nativeTrace_tick_unique (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    (hcal : Compose.TickCalendar labels)
    {y : Fin (Fintype.card V)} {j j' : Nat} {t : Time}
    (hg : tr.TickAtWith labels y j t) (hg' : tr.TickAtWith labels y j' t) : j = j' := by
  obtain ⟨x, due, hg⟩ := hg
  obtain ⟨x', due', hg'⟩ := hg'
  obtain ⟨i, hi⟩ := nativeTrace_tick_origin S P rho hn hv tr hnodes htimes hevents
    hpositions hlabels labels hcal hg
  obtain ⟨i', hi'⟩ := nativeTrace_tick_origin S P rho hn hv tr hnodes htimes hevents
    hpositions hlabels labels hcal hg'
  rw [nativeTickQuery_iff] at hi hi'
  obtain ⟨_, h1⟩ := List.getElem?_eq_some_iff.mp hi.1
  obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp hi'.1
  have he : i = i' := hv.nodup.getElem_inj_iff.mp (h1.trans h2.symm)
  exact hi.2.1.trans (he ▸ hi'.2.1.symm)

theorem nativeEventQuery_nonempty
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S P rho hn y j t tag i) :
    0 < (nativeEventAddresses S P rho hn i).length := by
  rw [nativeEventQuery_iff] at hq
  cases he : rho.events[i]? with
  | none => simp only [he] at hq; exact hq.2.elim
  | some e =>
    rw [nativeEventAddresses_length S P rho hn he]
    cases e with
    | tick v u =>
      simp only [he] at hq
      obtain ⟨c, hc, _⟩ := deliveryTag_source _ _ hq.2.2.2.2
      obtain ⟨a, ha, _⟩ := List.mem_map.mp hc
      exact List.length_pos_of_mem ha
    | restart v u =>
      dsimp only [Model.Event.node]
      rw [timedCutsAt_restart S P rho hn v i u he, restartCuts_eq]
      simp [Goldilocks.Dynasty.Node.restart, Goldilocks.Dynasty.Node.acCall]
    | deliver v o u =>
      simp only [he] at hq
      obtain ⟨c, hc, _⟩ := deliveryTag_source _ _ hq.2.2.2
      obtain ⟨a, ha, _⟩ := List.mem_map.mp hc
      exact List.length_pos_of_mem ha

theorem nativeNonTickLabels_of_query
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S P rho hn y j t tag i) :
    nativeNonTickLabels S P rho hn y j t tag =
      (timedCutsAt S P rho hn (rho.key y) i).map Prod.snd := by
  classical
  rw [nativeNonTickLabels_eq]
  have h : ∃ q, NativeEventQuery S P rho hn y j t tag q := ⟨i, hq⟩
  rw [dite_eq_left h]
  have hj := ((nativeEventQuery_iff S P rho hn y j t tag i).mp hq).1
  have hj' := ((nativeEventQuery_iff S P rho hn y j t tag h.choose).mp h.choose_spec).1
  rw [nativeCutMap_unique_nonempty S P rho hn
    (nativeEventQuery_nonempty S P rho hn h.choose_spec)
    (nativeEventQuery_nonempty S P rho hn hq) (hj'.symm.trans hj)]

theorem nativeTrace_nonTick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S P rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S P rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S P rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S P rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S P rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S P rho hn y j t tag i)
    (hnt : ∀ x due, tag ≠ .tick x due) :
    tr.GroupAtWith (nativeEventLabels S P rho hn tr proposer dg) y j t tag := by
  have hl := nativeNonTickLabels_of_query S P rho hn hq
  obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S P rho hn hq
  have hj := ((nativeEventQuery_iff S P rho hn y j t tag i).mp hq).1
  have ht : e.time = t := by
    rw [nativeEventQuery_iff] at hq
    cases e with
    | deliver v o u => simp only [he] at hq; exact hq.2.2.1
    | tick v u => simp only [he] at hq; exact hq.2.2.1
    | restart v u => simp only [he] at hq; exact hq.2.2.1
  have hne : timedCutsAt S P rho hn e.node i ≠ [] := by
    have hlen := nativeEventQuery_nonempty S P rho hn hq
    rw [nativeEventAddresses_length S P rho hn he] at hlen
    exact List.ne_nil_of_length_pos hlen
  have hls : nativeEventLabels S P rho hn tr proposer dg
      (rho.ownKey e.node) (nativeCutMap S P rho hn i) e.time tag =
      (timedCutsAt S P rho hn e.node i).map Prod.snd := by
    rw [hn', ht]
    simp only [Model.Run.ownKey, rho.key.symm_apply_apply]
    rw [← hj]
    rw [nativeEventLabels_nonTick S P rho hn tr proposer dg y j t tag hnt]
    exact hl
  have hg := nativeTrace_groupAt S P rho hn hv tr hnodes htimes hevents hpositions hlabels
    (nativeEventLabels S P rho hn tr proposer dg) he hne tag hls
  rw [hn', ht] at hg
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply, ← hj] using hg

end Consensus.Goldilocks.Dynasty.Simulation
end

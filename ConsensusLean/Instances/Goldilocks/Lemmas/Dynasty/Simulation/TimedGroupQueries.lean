module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEventLabels

public section

/-! # Origins of native segment groups

Matching projected groups cover exactly one native engine segment. The
unconditional calendar distinguishes tick groups from receipts and restarts.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeCutMap_unique_nonempty {i i' : Nat}
    (hi : 0 < (nativeEventAddresses S epochOf rho hn i).length)
    (hi' : 0 < (nativeEventAddresses S epochOf rho hn i').length)
    (he : nativeCutMap S epochOf rho hn i = nativeCutMap S epochOf rho hn i') : i = i' := by
  rcases lt_trichotomy i i' with h | h | h
  · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ] at hm
    omega
  · exact h
  · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ] at hm
    omega

theorem nativeTrace_group_origin
    (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hg : tr.GroupAtWith labels y j t tag) :
    ∃ i a e, rho.events[i]? = some e ∧ j = nativeCutMap S epochOf rho hn i + a ∧
      rho.ownKey e.node = y ∧ a < (timedCutsAt S epochOf rho hn e.node i).length ∧
      nativeSegmentStart S epochOf rho hn i a = a ∧
      labels y j t tag = nativeSegmentLabels S epochOf rho hn i a := by
  obtain ⟨hne, hat, hall⟩ := hg
  have hlen : 0 < (labels y j t tag).length := List.length_pos_iff.mpr hne
  obtain ⟨hnode, htime, hevent, hpos, hlabel⟩ := hat 0 hlen
  simp only [Nat.add_zero] at hnode htime hevent hpos hlabel
  rw [hnodes] at hnode
  rw [hpositions] at hpos
  rw [hlabels] at hlabel
  obtain ⟨i, q, e, he, hq, hj, hn'⟩ := nativeTrace_origin S epochOf rho hn hlabel
  have ht := nativeTrace_at S epochOf rho hn he hq
  have hqs : nativeSegmentStart S epochOf rho hn i q = q := by
    have hp := ht.2.2.2.1
    rw [← hj, hpos] at hp
    have := nativeSegmentStart_le S epochOf rho hn i q
    omega
  have hqa := (List.getElem?_eq_some_iff.mp hq).1
  have hbounds := nativeSegmentLength_bound S epochOf rho hn he hqa hqs
  have hseglen := nativeSegmentLabels_length S epochOf rho hn he hqa hqs
  refine ⟨i, q, e, he, hj, hn'.symm.trans hnode, hqa, hqs, ?_⟩
  apply List.ext_getElem
  · have hid : (nativeTrace S epochOf rho hn).event j = Nat.pair i q := by
      rw [hj, ht.2.2.1, hqs]
    apply Nat.le_antisymm
    · have hlast := hat ((labels y j t tag).length - 1) (by omega)
      rw [hevents, hevents] at hlast
      obtain ⟨a, f, hf, ha, hidx, hs⟩ := nativeTrace_event_origin S epochOf rho hn
        (List.getElem?_eq_some_iff.mp he).1 (hlast.2.2.1.trans hid)
      cases he.symm.trans hf
      have hb := (nativeSegmentStart_eq_iff S epochOf rho hn hv he hqa hqs ha).mp hs
      omega
    · have hlast := nativeTrace_at S epochOf rho hn he
        (List.getElem?_eq_getElem (show q + nativeSegmentLength S epochOf rho hn i q - 1 <
          (timedCutsAt S epochOf rho hn e.node i).length from by omega))
      have hs := (nativeSegmentStart_eq_iff S epochOf rho hn hv he hqa hqs
        (show q + nativeSegmentLength S epochOf rho hn i q - 1 <
          (timedCutsAt S epochOf rho hn e.node i).length from by omega)).mpr
          (show q ≤ q + nativeSegmentLength S epochOf rho hn i q - 1 ∧
            q + nativeSegmentLength S epochOf rho hn i q - 1 <
              q + nativeSegmentLength S epochOf rho hn i q from by omega)
      have heq : tr.event (nativeCutMap S epochOf rho hn i +
          (q + nativeSegmentLength S epochOf rho hn i q - 1)) = tr.event j := by
        rw [hevents, hevents, hlast.2.2.1, hs, hid]
      obtain ⟨_, hbound⟩ := hall _ heq
      omega
  · intro k hk hk'
    have ht' := nativeTrace_at S epochOf rho hn he
      (List.getElem?_eq_getElem (show q + k < (timedCutsAt S epochOf rho hn e.node i).length from by
        omega))
    have hl := (hat k hk).2.2.2.2
    rw [hlabels] at hl
    have heq : (j + k) = nativeCutMap S epochOf rho hn i + (q + k) := by omega
    have hl' := (congrArg (fun z => (nativeTrace S epochOf rho hn).label z) heq).symm.trans hl
    rw [ht'.2.2.2.2.1, Option.some.injEq] at hl'
    have hx := nativeSegmentLabels_getElem S epochOf rho hn he (show k <
      nativeSegmentLength S epochOf rho hn i q from by omega)
    rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by omega),
      Option.map_some, Option.some.injEq] at hx
    exact hl'.symm.trans hx.symm

theorem nativeTrace_tick_origin (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    (hcal : Compose.TickCalendar labels)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool}
    (hg : tr.GroupAtWith labels y j t (.tick x due)) :
    ∃ i, NativeTickQuery S epochOf rho hn y j t due i := by
  obtain ⟨i, a, e, he, hj, hn', ha, hs, hl⟩ :=
    nativeTrace_group_origin S epochOf rho hn hv tr hnodes hevents hpositions hlabels labels hg
  have hclock : e.time = t := by
    have hlen : 0 < (labels y j t (.tick x due)).length :=
      List.length_pos_iff.mpr hg.1
    have hq := List.getElem?_eq_getElem ha
    have hz := nativeTrace_at S epochOf rho hn he hq
    have hc' := timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hq)
    have htime := (hg.2.1 0 hlen).2.1
    simp only [Nat.add_zero] at htime hz
    rw [htimes, hj, hz.2.1] at htime
    exact hc'.symm.trans htime
  have hc := (Compose.tickCalendar_iff labels).mp hcal y j t x due
  have hfull : false ∈ calendarCalls ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd) := by
    have hmem : false ∈ calendarCalls (labels y j t (.tick x due)) := by
      rw [calendarCalls_eq_compose S hn, hc]
      cases due <;> simp
    obtain ⟨l, hm, hb⟩ := (calendarCalls_mem _ false).mp hmem
    apply (calendarCalls_mem _ false).mpr
    refine ⟨l, ?_, hb⟩
    rw [hl, nativeSegmentLabels_eq, he] at hm
    exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
  rw [calendarCalls_timedCutsAt S epochOf rho hn hv he] at hfull
  cases e with
  | deliver v o u => simp at hfull
  | restart v u => simp at hfull
  | tick v u =>
    have hvy : v = rho.key y := by
      change rho.key.symm v = y at hn'
      exact (rho.key.apply_symm_apply v).symm.trans (congrArg rho.key hn')
    change u = t at hclock
    subst v u
    by_cases hp : (S.params (pubOf E) hn).toParams.IsPublic t
    · have ha0 : a = 0 := by
        simpa only [nativeSegmentStart_eq, he, hp, ite_true] using hs.symm
      subst a
      simp only [Nat.add_zero] at hj
      have hwhole : nativeSegmentLabels S epochOf rho hn i 0 =
          (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd := by
        simp only [nativeSegmentLabels_eq, he, nativeSegmentLength_eq, hp, ite_true,
          List.drop_zero, List.take_length, Model.Event.node]
      rw [hl, hwhole, ← calendarCalls_eq_compose S hn] at hc
      have hcalendar := calendarCalls_timedCutsAt S epochOf rho hn hv he
      simp only [Model.Event.node] at hcalendar
      rw [hcalendar] at hc
      simp only [hp, ite_true, Model.Run.ownKey, rho.key.symm_apply_apply] at hc
      refine ⟨i, ?_⟩
      rw [nativeTickQuery_iff]
      refine ⟨he, hj, hp, ?_⟩
      cases hd : S.sign (pubOf E) y t <;> cases due <;> simp_all
    · simp only [hp, ite_false, List.not_mem_nil] at hfull

theorem nativeTickLabels_of_query (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool} {i : Nat}
    (hq : NativeTickQuery S epochOf rho hn y j t due i)
    (hx : ∀ B acc, .fg (.block B acc) ∈
      (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd → B.input = x) :
    nativeTickLabels S epochOf rho hn tr proposer dg y j t x due =
      (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd := by
  classical
  rw [nativeTickLabels_eq]
  have h : ∃ q, NativeTickQuery S epochOf rho hn y j t due q ∧
      ∀ B acc, .fg (.block B acc) ∈
        (timedCutsAt S epochOf rho hn (rho.key y) q).map Prod.snd → B.input = x := ⟨i, hq, hx⟩
  rw [dite_eq_left h]
  rw [nativeTickQuery_unique S epochOf rho hn hv h.choose_spec.1 hq]

theorem nativeTrace_tick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {x : Nat} {due : Bool} {i : Nat}
    (hq : NativeTickQuery S epochOf rho hn y j t due i)
    (hx : ∀ B acc, .fg (.block B acc) ∈
      (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd → B.input = x) :
    tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t (.tick x due) := by
  have hl := nativeTickLabels_of_query S epochOf rho hn hv tr proposer dg hq hx
  have he := ((nativeTickQuery_iff S epochOf rho hn y j t due i).mp hq).1
  have hj := ((nativeTickQuery_iff S epochOf rho hn y j t due i).mp hq).2.1
  have hc := nativeTickQuery_calendar S epochOf rho hn hv hq
  have hne : timedCutsAt S epochOf rho hn (rho.key y) i ≠ [] := by
    intro h
    rw [h] at hc
    cases due <;> simp [Compose.calendarCalls_eq] at hc
  have hg := nativeTrace_groupAt S epochOf rho hn hv tr hnodes htimes hevents hpositions hlabels
    (nativeEventLabels S epochOf rho hn tr proposer dg) he
    (a := 0) (List.length_pos_iff.mpr hne) (nativeSegmentStart_zero S epochOf rho hn i)
        (.tick x due)
    (by simpa only [nativeEventLabels_tick, Model.Run.ownKey,
      rho.key.symm_apply_apply, Model.Event.node, Model.Event.time, Nat.add_zero, ← hj,
      nativeSegmentLabels_eq, he, nativeSegmentLength_eq,
      ((nativeTickQuery_iff S epochOf rho hn y j t due i).mp hq).2.2.1, ite_true,
      List.drop_zero, List.take_length] using hl)
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply, Model.Event.node,
    Model.Event.time, ← hj, Nat.add_zero] using hg

theorem nativeTrace_tick_unique (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (labels : RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)))
    (hcal : Compose.TickCalendar labels)
    {y : Fin (Fintype.card V)} {j j' : Nat} {t : Time}
    (hg : tr.TickAtWith labels y j t) (hg' : tr.TickAtWith labels y j' t) : j = j' := by
  obtain ⟨x, due, hg⟩ := hg
  obtain ⟨x', due', hg'⟩ := hg'
  obtain ⟨i, hi⟩ := nativeTrace_tick_origin S epochOf rho hn hv tr hnodes htimes hevents
    hpositions hlabels labels hcal hg
  obtain ⟨i', hi'⟩ := nativeTrace_tick_origin S epochOf rho hn hv tr hnodes htimes hevents
    hpositions hlabels labels hcal hg'
  rw [nativeTickQuery_iff] at hi hi'
  obtain ⟨_, h1⟩ := List.getElem?_eq_some_iff.mp hi.1
  obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp hi'.1
  have he : i = i' := hv.nodup.getElem_inj_iff.mp (h1.trans h2.symm)
  exact hi.2.1.trans (he ▸ hi'.2.1.symm)

theorem nativeEventQuery_nonempty
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S epochOf rho hn y j t tag i) :
    0 < (nativeEventAddresses S epochOf rho hn i).length := by
  obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S epochOf rho hn hq
  obtain ⟨a, _, ha, _⟩ := ((nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp hq).1
  rw [nativeEventAddresses_length S epochOf rho hn he, hn']
  omega

theorem nativeNonTickLabels_of_query
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S epochOf rho hn y j t tag i) :
    nativeNonTickLabels S epochOf rho hn y j t tag =
      nativeSegmentLabels S epochOf rho hn i (j - nativeCutMap S epochOf rho hn i) := by
  classical
  rw [nativeNonTickLabels_eq]
  have h : ∃ q, NativeEventQuery S epochOf rho hn y j t tag q := ⟨i, hq⟩
  rw [dite_eq_left h]
  obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S epochOf rho hn hq
  obtain ⟨f, hf, hfnode⟩ := nativeEventQuery_origin S epochOf rho hn h.choose_spec
  obtain ⟨a, hj, ha, _⟩ := ((nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp hq).1
  obtain ⟨b, hj', hb, _⟩ := ((nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp h.choose_spec).1
  have haddr := nativeAddress_at S epochOf rho hn he (hn' ▸ ha)
  have haddr' := nativeAddress_at S epochOf rho hn hf (hfnode ▸ hb)
  rw [← hj] at haddr
  rw [← hj'] at haddr'
  have hi := congrArg Prod.fst (Option.some.inj (haddr'.symm.trans haddr))
  dsimp only at hi
  rw [hi]

theorem nativeTrace_nonTick_groupAt (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
    (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
    (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
    (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
    (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (hq : NativeEventQuery S epochOf rho hn y j t tag i)
    (hnt : ∀ x due, tag ≠ .tick x due) :
    tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t tag := by
  have hl := nativeNonTickLabels_of_query S epochOf rho hn hq
  obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S epochOf rho hn hq
  obtain ⟨a, hj, ha, hs⟩ := ((nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp hq).1
  have ht : e.time = t := by
    rw [nativeEventQuery_iff] at hq
    cases e with
    | deliver v o u => simp only [he] at hq; exact hq.2.2.1
    | tick v u => simp only [he] at hq; exact hq.2.2.1
    | restart v u => simp only [he] at hq; exact hq.2.2.1
  have hls : nativeEventLabels S epochOf rho hn tr proposer dg
      (rho.ownKey e.node) (nativeCutMap S epochOf rho hn i + a) e.time tag =
      nativeSegmentLabels S epochOf rho hn i a := by
    rw [hn', ht]
    simp only [Model.Run.ownKey, rho.key.symm_apply_apply]
    rw [← hj]
    rw [nativeEventLabels_nonTick S epochOf rho hn tr proposer dg y j t tag hnt]
    simpa only [hj, Nat.add_sub_cancel_left] using hl
  have hg := nativeTrace_groupAt S epochOf rho hn hv tr hnodes htimes hevents hpositions hlabels
    (nativeEventLabels S epochOf rho hn tr proposer dg) he (hn' ▸ ha) hs tag hls
  rw [hn', ht] at hg
  simpa only [Model.Run.ownKey, rho.key.symm_apply_apply, ← hj] using hg

end Consensus.Goldilocks.Dynasty.Simulation
end

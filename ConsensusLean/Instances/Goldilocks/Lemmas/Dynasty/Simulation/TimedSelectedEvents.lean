module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedVoteCalls
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MicroProposer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedSignSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedMessageOrigin

public section

/-! # Native selected event provenance

Accepted blocks are either received in a phase-two group or recorded by the
proposer at a slot start. Signing occurs in the actual public tick group;
earlier same-time calls of that node are restarts, not admissions.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)
  (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
  (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
  (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
  (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
  (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
  (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
  (proposer : Nat → Fin (Fintype.card V))
  (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))

include hnodes htimes hevents hpositions hlabels

/-- Acceptance has native phase or scheduled-proposal provenance at arbitrary times. -/
theorem nativeTrace_group_accepted (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j off : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    {W : (goldilocksNode (S.params (pubOf E) hn)).Blk}
    (hg : tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t tag)
    (hc : (nativeEventLabels S epochOf rho hn tr proposer dg y j t tag)[off]? =
      some (.fg (.block W true))) :
    tag.phase = 2 ∨ t = (S.params (pubOf E) hn).ts ((S.params (pubOf E) hn).slot t) := by
  classical
  cases tag with
  | block B => exact Or.inl rfl
  | message m => exact Or.inl rfl
  | attestation a => exact Or.inl rfl
  | restart =>
    rw [nativeEventLabels_nonTick S epochOf rho hn tr proposer dg _ _ _ _
      (fun _ _ h => by cases h)] at hc
    rw [nativeNonTickLabels_eq] at hc
    split at hc
    · rename_i h
      have hq := (nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp h.choose_spec
      cases he : rho.events[h.choose]? with
      | none => simp [he] at hq
      | some e =>
        cases e with
        | restart v u =>
          simp only [he] at hq
          obtain ⟨a, hj, _, hs⟩ := hq.1
          have ha : a = 0 := by simpa only [nativeSegmentStart_eq, he] using hs.symm
          subst a
          have hsub : j - nativeCutMap S epochOf rho hn h.choose = 0 := by omega
          simp only [hsub, nativeSegmentLabels_eq, he, List.drop_zero,
            nativeSegmentLength_eq, List.length_map, ← List.map_take,
            List.take_length, Model.Event.node] at hc
          rw [timedCutsAt_restart S epochOf rho hn v h.choose u he,
            List.map_map, restartCuts_eq] at hc
          cases off <;> simp [Node.restart, Node.acCall] at hc
        | tick v u =>
          simp only [he] at hq
          have hp := deliveryTag_not_tick S hn hq.2.2.2.2
          have hs := deliveryTag_source _ _ hq.2.2.2.2
          rcases hs with ⟨c, _, hs⟩
          cases c with
          | fg l => cases l <;> simp [admissionTag_eq] at hs
          | ac l => cases hl : l.call <;> simp [admissionTag_eq, hl] at hs
        | deliver v o u =>
          simp only [he] at hq
          rcases deliveryTag_source _ _ hq.2.2.2 with ⟨c, _, hs⟩
          cases c with
          | fg l => cases l <;> simp [admissionTag_eq] at hs
          | ac l => cases hl : l.call <;> simp [admissionTag_eq, hl] at hs
    · simp at hc
  | tick x due =>
    obtain ⟨i, hq⟩ := nativeTrace_tick_origin S epochOf rho hn hv tr hnodes htimes
      hevents hpositions hlabels _
      (nativeEventLabels_tickCalendar S epochOf rho hn hv tr proposer dg) hg
    have hq' := (nativeTickQuery_iff S epochOf rho hn _ _ _ _ _).mp hq
    obtain ⟨b, a, e, he, hj, _, ha, _, hl⟩ := nativeTrace_group_origin S epochOf rho hn hv tr
      hnodes hevents hpositions hlabels _ hg
    have hni : 0 < (nativeEventAddresses S epochOf rho hn i).length := by
      rw [nativeEventAddresses_length S epochOf rho hn hq'.1]
      have hcal := nativeTickQuery_calendar S epochOf rho hn hv hq
      by_contra! hzero
      have hempty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzero)
      change timedCutsAt S epochOf rho hn (rho.key y) i = [] at hempty
      rw [hempty] at hcal
      cases due <;> simp [Compose.calendarCalls_eq] at hcal
    have hbi : b = i := by
      rcases lt_trichotomy b i with h | h | h
      · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he] at hm
        omega
      · exact h
      · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [nativeCutMap_succ] at hm
        omega
    subst b
    cases he.symm.trans hq'.1
    have ha0 : a = 0 := by omega
    subst a
    simp only [hl, nativeSegmentLabels_eq, hq'.1, nativeSegmentLength_eq,
      hq'.2.2.1, ite_true, List.drop_zero, List.length_map, List.take_length,
      ← List.map_take, List.take_length, List.getElem?_map] at hc
    obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp hc
    have hztime := timedCutsAt_clock S epochOf rho hn hv hq'.1 rfl (List.mem_of_getElem? hz)
    have hblock : z = (t, .fg (.block W true)) := Prod.ext hztime hz'
    rw [hblock] at hz
    obtain ⟨_, _, hs⟩ := timedCutsAt_block_source S epochOf rho hn hq'.1 W hz
    rcases hs with ⟨hs, ho⟩ | ⟨o, he, _⟩
    · obtain ⟨_, _, ht, _⟩ := released_proposal_tick S epochOf rho hn hv hs ho
        (hd := headerOf (S.params (pubOf E) hn) W) rfl rfl
      apply Or.inr
      have ht' : t = (S.params (pubOf E) hn).ts W.slot := ht
      rw [ht']
      congr 1
      exact_mod_cast (AC.slot_of_mem (S.params (pubOf E) hn) W.slot le_rfl
        ((AC.ts_lt_iff _).mpr (by omega))).symm
    · cases he

omit hnodes htimes hevents hpositions hlabels in
private theorem call_before_tick (hv : rho.ExecutionValid)
    {v : V} {i k : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeTrace S epochOf rho hn).CallAt (rho.ownKey v) k (.ac l))
    (hk : k < nativeCutMap S epochOf rho hn i)
    (ht : (nativeTrace S epochOf rho hn).time k = t) : l.call = .restart := by
  obtain ⟨j, q, e, hj, hidx, htime, hnode, hg⟩ :=
    nativeTrace_time_event S epochOf rho hn hv hc.2
  have hji : j < i := by
    by_contra! h
    have hm := nativeCutMap_mono S epochOf rho hn h
    omega
  have hn' : e.node = v := by
    have h := hc.1.symm.trans hnode
    exact rho.key.symm.injective h.symm
  have hs := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hj he hji
  have het : e.time = t := htime.symm.trans ht
  rcases hs with hs | ⟨ht', hp⟩
  · exact (lt_irrefl _ (het ▸ hs)).elim
  · cases e with
    | deliver w o u => simp only [Model.Event.phase] at hp; omega
    | tick w u =>
      change w = v at hn'
      change u = t at het
      subst w u
      obtain ⟨_, hj'⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨_, hi'⟩ := List.getElem?_eq_some_iff.mp he
      have h := hv.nodup.getElem_inj_iff.mp (hj'.trans hi'.symm)
      omega
    | restart w u =>
      simp only [Model.Event.node, Model.Event.time] at hg
      rw [timedCutsAt_restart S epochOf rho hn w j u hj, restartCuts_eq] at hg
      have hm := List.mem_of_getElem? hg
      simp only [Node.restart, Node.acCall, List.mem_map, List.mem_singleton] at hm
      obtain ⟨c, rfl, heq⟩ := hm
      exact (congrArg (fun z => match z.2 with | .ac l => l.call | _ => .restart) heq).symm

omit hnodes htimes hevents hpositions hlabels in
private theorem signing_tick_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk} {a : FG.Att (Fintype.card V)}
    (hc : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.attest C (some a)))) :
    ∃ i, rho.events[i]? = some (.tick (rho.key y) ((nativeTrace S epochOf rho hn).time k)) ∧
      nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (S.params (pubOf E) hn).toParams.IsPublic ((nativeTrace S epochOf rho hn).time k) := by
  obtain ⟨i, q, e, he, hk, ht, hy, hg⟩ := nativeTrace_time_event S epochOf rho hn hv hc.2
  obtain ⟨b, _, l, hl, hcall, _, _⟩ :=
    timedMicroState_sign_source S epochOf rho hn e.node i q e.time C (some a) hg
  have hm : .ac l ∈ (timedCutsAt S epochOf rho hn e.node i).map Prod.snd :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? hl, rfl⟩
  have hcal : true ∈ calendarCalls ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd) :=
    (calendarCalls_mem _ true).mpr ⟨l, hm, by simpa using hcall⟩
  rw [calendarCalls_timedCutsAt S epochOf rho hn hv he] at hcal
  have hkey : e.node = rho.key y := by
    rw [← hc.1, hy]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | restart v t => simp at hcal
  | deliver v o t => simp at hcal
  | tick v t =>
    have hp : (S.params (pubOf E) hn).toParams.IsPublic t := by
      by_contra hn
      simp [hn] at hcal
    refine ⟨i, ?_, by omega, ?_, ht ▸ hp⟩
    · change v = rho.key y at hkey
      simpa only [ht, Model.Event.time, hkey] using he
    · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
      have hlen := (List.getElem?_eq_some_iff.mp hg).1
      omega

/-- A signing cut has one tick-group start supporting both prefix laws. -/
theorem nativeTrace_group_signing (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {C : (goldilocksNode (S.params (pubOf E) hn)).Blk} {a : FG.Att (Fintype.card V)}
    (hc : tr.CallAt y k (.fg (.attest C (some a)))) :
    ∃ j x due,
      tr.InGroupWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j k (tr.time k)
        (.tick x due) ∧
      (∀ q, j ≤ q → q ≤ k → ∀ l, (nativeACTrace S epochOf rho hn).CallAt y q l →
        ∀ m, l.call ≠ .message m) ∧
      ∀ q < j, ∀ l, (nativeACTrace S epochOf rho hn).CallAt y q l →
        tr.time q = tr.time k → l.call = .restart := by
  have hcn : (nativeTrace S epochOf rho hn).CallAt y k (.fg (.attest C (some a))) :=
    ⟨(hnodes k).symm.trans hc.1, (hlabels k).symm.trans hc.2⟩
  obtain ⟨i, he, hlo, hhi, hp⟩ := signing_tick_origin S epochOf rho hn hv hcn
  have hg := nativeTrace_actual_tick_groupAt S epochOf rho hn hv tr hnodes htimes
    hevents hpositions hlabels proposer dg he hp
  simp only [Model.Run.ownKey, rho.key.symm_apply_apply] at hg
  rw [← htimes] at hg
  refine ⟨nativeCutMap S epochOf rho hn i, _, _, ⟨hg, hlo, ?_⟩, ?_, ?_⟩
  · have hlabel := nativeTrace_at S epochOf rho hn he
      (List.getElem?_eq_getElem (show 0 < (timedCutsAt S epochOf rho hn
        (Model.Event.tick (rho.key y) ((nativeTrace S epochOf rho hn).time k)).node i).length
            from by
          rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he] at hhi
          omega))
    have hid : tr.event k = tr.event (nativeCutMap S epochOf rho hn i) := by
      obtain ⟨b, q, e, hb, hq, hk, _⟩ := nativeTrace_origin S epochOf rho hn hcn.2
      have hbi : b = i := by
        rcases lt_trichotomy b i with h | h | h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hb] at hm
          have := (List.getElem?_eq_some_iff.mp hq).1
          omega
        · exact h
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
          change nativeCutMap S epochOf rho hn (i + 1) ≤ nativeCutMap S epochOf rho hn b at hm
          omega
      subst b
      cases hb.symm.trans he
      rw [hevents, hevents, hk, (nativeTrace_at S epochOf rho hn he hq).2.2.1]
      simpa only [Nat.add_zero, nativeSegmentStart_eq, he, hp, ite_true] using
        hlabel.2.2.1.symm
    exact (hg.2.2 k hid).2
  · intro q hjq hqk l hq m hm
    have hqn := (nativeACTrace_callAt S epochOf rho hn y q l).mp hq
    obtain ⟨b, off, e, hb, hidx, htime, hnode, hcut⟩ :=
      nativeTrace_time_event S epochOf rho hn hv hqn.2
    have hbi : b = i := by
      rcases lt_trichotomy b i with h | h | h
      · have hbnd := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hb] at hbnd
        have := (List.getElem?_eq_some_iff.mp hcut).1
        omega
      · exact h
      · have hbnd := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
        change nativeCutMap S epochOf rho hn (i + 1) ≤ nativeCutMap S epochOf rho hn b at hbnd
        omega
    subst b
    cases hb.symm.trans he
    simp only [Model.Event.node, Model.Event.time] at hcut
    rw [timedCutsAt_tick S epochOf rho hn _ _ _ he] at hcut
    obtain ⟨c, hmem, hce⟩ := List.mem_map.mp (List.mem_of_getElem? hcut)
    cases Prod.mk.inj hce |>.2
    exact engineTickCuts_no_message S epochOf rho hn _ _ _ l hmem m hm
  · intro q hq l hcall ht
    apply call_before_tick S epochOf rho hn hv he
    · have h := (nativeACTrace_callAt S epochOf rho hn y q l).mp hcall
      simpa only [Model.Run.ownKey, rho.key.symm_apply_apply] using h
    · exact hq
    · rw [← htimes, ← htimes]
      exact ht

omit htimes in
/-- Only native restart groups contain restart calls. -/
theorem nativeTrace_group_restart (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j off : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hg : tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t tag)
    (hc : (nativeEventLabels S epochOf rho hn tr proposer dg y j t tag)[off]? = some (.ac l))
    (hr : l.call = .restart) : tag = .restart := by
  classical
  have hlen := (List.getElem?_eq_some_iff.mp hc).1
  have hcall := hg.2.1 off hlen
  have hcn : (nativeACTrace S epochOf rho hn).CallAt y (j + off) l := by
    apply (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr
    refine ⟨(hnodes _).symm.trans hcall.1, ?_⟩
    rw [← hlabels, hcall.2.2.2.2]
    congr 1
    exact (List.getElem?_eq_some_iff.mp hc).2
  obtain ⟨i, u, he, hk, _⟩ := nativeACTrace_restart_origin S epochOf rho hn ⟨l, hcn, hr⟩
  have ha := nativeACTrace_callAt S epochOf rho hn _ _ _ |>.mp hcn
  have hi : 0 < (nativeEventAddresses S epochOf rho hn i).length := by
    rw [nativeEventAddresses_length S epochOf rho hn he]
    simp only [Model.Event.node]
    rw [timedCutsAt_restart S epochOf rho hn _ _ _ he,
      List.length_map, restartCuts_eq]
    simp [Node.restart, Node.acCall]
  obtain ⟨b, a, e, hb, hj, _, ha', hs, hl⟩ := nativeTrace_group_origin S epochOf rho hn hv tr
    hnodes hevents hpositions hlabels _ hg
  have hcut : a + off < (timedCutsAt S epochOf rho hn e.node b).length := by
    have hbound := nativeSegmentLength_bound S epochOf rho hn hb ha' hs
    rw [hl, nativeSegmentLabels_length S epochOf rho hn hb ha' hs] at hlen
    omega
  have hbi : b = i := by
    rcases lt_trichotomy b i with h | h | h
    · -- The actual group member cannot reach the next engine boundary.
      have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hb] at hm
      omega
    · exact h
    · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
      rw [nativeCutMap_succ] at hm
      omega
  subst b
  cases hb.symm.trans he
  have ha0 : a = 0 := by simpa only [nativeSegmentStart_eq, he] using hs.symm
  subst a
  simp only [Nat.add_zero] at hj
  have hwhole : nativeSegmentLabels S epochOf rho hn i 0 =
      (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd := by
    simp only [nativeSegmentLabels_eq, he, nativeSegmentLength_eq,
      List.drop_zero, List.length_map, ← List.map_take, List.take_length, Model.Event.node]
  cases tag with
  | restart => rfl
  | tick x due =>
    have hcal := (Compose.tickCalendar_iff _).mp
      (nativeEventLabels_tickCalendar S epochOf rho hn hv tr proposer dg) y j t x due
    rw [hl, hwhole, ← calendarCalls_eq_compose S hn] at hcal
    have hcalendar := calendarCalls_timedCutsAt S epochOf rho hn hv he
    simp only [Model.Event.node] at hcalendar
    rw [hcalendar] at hcal
    cases due <;> simp at hcal
  | block B | message m | attestation a =>
    rw [nativeEventLabels_nonTick S epochOf rho hn tr proposer dg _ _ _ _
      (fun _ _ h => by cases h)] at hc
    rw [nativeNonTickLabels_eq] at hc
    split at hc
    · rename_i h
      obtain ⟨f, hf, hfnode⟩ := nativeEventQuery_origin S epochOf rho hn h.choose_spec
      have hq := (nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp h.choose_spec
      obtain ⟨a, hja, haa, _⟩ := hq.1
      have hqi : h.choose = i := by
        rcases lt_trichotomy h.choose i with hlt | heq | hlt
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hlt)
          rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn hf,
            hfnode] at hm
          omega
        · exact heq
        · have hm := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hlt)
          rw [nativeCutMap_succ] at hm
          omega
      rw [hqi, he] at hq
      simp at hq
    · simp at hc
end Consensus.Goldilocks.Dynasty.Simulation

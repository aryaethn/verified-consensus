module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedMessageOrigin

public section

/-! # Native AC tick driving

Honest awake validators run their actual tick at public times, and message
calls at that time follow the tick in native engine order.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

theorem nativeACTrace_tick_of_awake (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {t : Time}
    (hh : rho.key y ∉ rho.faultyAt t)
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hw : (nativeACTrace S epochOf rho hn).awake y t) :
    ∃ k l, (nativeACTrace S epochOf rho hn).CallAt y k l ∧ l.call = .tick ∧
      (nativeACTrace S epochOf rho hn).time k = t := by
  obtain ⟨haw, ht, hhor⟩ := (nativeTrace_awake_iff S epochOf rho hn y t).mp
    ((nativeACTrace_awake_iff S epochOf rho hn y t).mp hw)
  obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (hv.tick_total (rho.key y) t ht hhor hh haw)
  have hq : NativeTickQuery S epochOf rho hn y (nativeCutMap S epochOf rho hn i) t
      (S.sign (pubOf E) y t) i := by
    rw [nativeTickQuery_iff]
    exact ⟨he, rfl, hp, rfl⟩
  have hc := nativeTickQuery_calendar S epochOf rho hn hv hq
  have hm : false ∈ Compose.calendarCalls
      ((timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd) := by
    rw [hc]; simp
  obtain ⟨l, hl, hcall⟩ := (Compose.calendarCalls_mem _ false).mp hm
  obtain ⟨tc, htc, htc'⟩ := List.mem_map.mp hl
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp htc
  have hclock := timedCutsAt_clock S epochOf rho hn hv he rfl htc
  have ha := nativeTrace_at S epochOf rho hn he hj
  refine ⟨nativeCutMap S epochOf rho hn i + j, l, ?_, ?_, ?_⟩
  · apply (nativeACTrace_callAt S epochOf rho hn _ _ _).mpr
    refine ⟨?_, ?_⟩
    · simpa only [Model.Event.node, Model.Run.ownKey, rho.key.symm_apply_apply] using ha.1
    · rw [ha.2.2.2.2.1, htc']
  · simpa using hcall
  · rw [nativeACTrace_time_eq, ha.2.1]
    exact hclock

theorem nativeACTrace_tick_origin (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y k l) (htick : l.call = .tick) :
    ∃ i t, rho.events[i]? = some (.tick (rho.key y) t) ∧
      k < nativeCutMap S epochOf rho hn (i + 1) ∧ (nativeACTrace S epochOf rho hn).time k = t := by
  have hcn := (nativeACTrace_callAt S epochOf rho hn y k l).mp hc
  obtain ⟨i, j, e, he, hg, hk, hnode⟩ := nativeTrace_origin S epochOf rho hn hcn.2
  have hm : .ac l ∈ (timedCutsAt S epochOf rho hn e.node i).map Prod.snd :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? hg, rfl⟩
  have hm' : false ∈ calendarCalls ((timedCutsAt S epochOf rho hn e.node i).map Prod.snd) :=
    (calendarCalls_mem _ false).mpr ⟨l, hm, by simpa using htick⟩
  rw [calendarCalls_timedCutsAt S epochOf rho hn hv he] at hm'
  have hkey : e.node = rho.key y := by
    rw [← hcn.1, hnode]
    exact (rho.key.apply_symm_apply e.node).symm
  cases e with
  | deliver v o t => simp at hm'
  | restart v t => simp at hm'
  | tick v t =>
    refine ⟨i, t, ?_, ?_, ?_⟩
    · simpa only [show v = rho.key y from hkey] using he
    · rw [nativeCutMap_succ, nativeEventAddresses_length S epochOf rho hn he]
      have hlen := (List.getElem?_eq_some_iff.mp hg).1
      omega
    · rw [nativeACTrace_time_eq]
      exact timedCutsAt_clock S epochOf rho hn hv he rfl (List.mem_of_getElem? hg)

theorem nativeACTrace_tick_first (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {i j : Nat}
    {l l' : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hc : (nativeACTrace S epochOf rho hn).CallAt y i l)
    (hc' : (nativeACTrace S epochOf rho hn).CallAt y j l') (htick : l'.call = .tick)
    (ht : (nativeACTrace S epochOf rho hn).time i = (nativeACTrace S epochOf rho hn).time j)
    (hm : ∃ m, l.call = .message m) : j < i := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨a, o, t, he, hlo, htime⟩ := nativeACTrace_message_origin S epochOf rho hn hv hc hm
  obtain ⟨b, u, hb, hhi, htime'⟩ := nativeACTrace_tick_origin S epochOf rho hn hv hc' htick
  have htu : t = u := htime.symm.trans (ht.trans htime')
  subst u
  have hba : b < a := by
    rcases lt_trichotomy b a with h | h | h
    · exact h
    · rw [h, he] at hb; cases hb
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hb h
      simp [Model.Event.keyLe, Model.Event.time, Model.Event.phase] at horder
      exact (lt_irrefl _ (htu ▸ horder)).elim
  have hmono := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt hba)
  change nativeCutMap S epochOf rho hn (b + 1) ≤ nativeCutMap S epochOf rho hn a at hmono
  omega

theorem nativeACTrace_tick_driven (hv : rho.ExecutionValid)
    (ac : AC.GTrace (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V))))
    (ht : ∀ k, ac.time k = (nativeACTrace S epochOf rho hn).time k)
    (hc : ∀ y k l, ac.CallAt y k l ↔ (nativeACTrace S epochOf rho hn).CallAt y k l)
    (ha : ∀ y t, ac.awake y t ↔ (nativeACTrace S epochOf rho hn).awake y t)
    (H : Time → Set (Fin (Fintype.card V)))
    (hh : ∀ y t, y ∈ H t → rho.key y ∉ rho.faultyAt t) :
    ∀ y t, y ∈ H t → 0 ≤ t → (S.params (pubOf E) hn).toParams.IsPublic t →
      ac.awake y t → ∃ k l, ac.CallAt y k l ∧ l.call = .tick ∧ ac.time k = t := by
  intro y t hy _ hp hw
  obtain ⟨k, l, hk, hl, htime⟩ :=
    nativeACTrace_tick_of_awake S epochOf rho hn hv (hh y t hy) hp ((ha y t).mp hw)
  exact ⟨k, l, (hc y k l).mpr hk, hl, (ht k).trans htime⟩

theorem nativeACTrace_tick_first_driven (hv : rho.ExecutionValid)
    (ac : AC.GTrace (S.params (pubOf E) hn) (List (FG.Att (Fintype.card V))))
    (ht : ∀ k, ac.time k = (nativeACTrace S epochOf rho hn).time k)
    (hc : ∀ y k l, ac.CallAt y k l ↔ (nativeACTrace S epochOf rho hn).CallAt y k l)
    (H : Time → Set (Fin (Fintype.card V))) :
    ∀ y i j l l', y ∈ H (ac.time i) → ac.CallAt y i l → ac.CallAt y j l' →
      l'.call = .tick → ac.time i = ac.time j → (∃ m, l.call = .message m) → j < i := by
  intro y i j l l' _ hi hj hl htime hm
  exact nativeACTrace_tick_first S epochOf rho hn hv ((hc y i l).mp hi) ((hc y j l').mp hj) hl
    ((ht i).symm.trans (htime.trans (ht j))) hm

end Consensus.Goldilocks.Dynasty.Simulation
end

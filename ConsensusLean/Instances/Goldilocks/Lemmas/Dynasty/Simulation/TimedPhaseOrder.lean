module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGrouped
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- A delivery tag has engine phase 2. -/
theorem deliveryTag_phase
    {cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (h : deliveryTag cs = some tag) : tag.phase = 2 := by
  obtain ⟨c, _, hc⟩ := deliveryTag_source cs tag h
  cases c with
  | fg l => cases l <;> simp [admissionTag_eq] at hc <;> subst tag <;> rfl
  | ac l =>
    rw [admissionTag_eq] at hc
    cases hl : l.call <;> simp [hl] at hc
    subst tag
    rfl

/-- At public times native tags retain the actual engine phase, regardless
of the number of recursive receipt cuts inside a group. -/
theorem nativeEventQuery_phase
    {y : Fin (Fintype.card V)} {j i : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hq : NativeEventQuery S epochOf rho hn y j t tag i) :
    ∃ e, rho.events[i]? = some e ∧ e.time = t ∧ e.phase = tag.phase := by
  obtain ⟨e, he, _⟩ := nativeEventQuery_origin S epochOf rho hn hq
  rw [nativeEventQuery_iff] at hq
  cases e with
  | deliver v o u =>
    simp only [he] at hq
    exact ⟨_, he, hq.2.2.1, (deliveryTag_phase S hn hq.2.2.2).symm⟩
  | restart v u =>
    simp only [he] at hq
    exact ⟨_, he, hq.2.2.1, by rw [hq.2.2.2]; rfl⟩
  | tick v u =>
    simp only [he] at hq
    exact (hq.2.2.2.1 (hq.2.2.1 ▸ hp)).elim

variable
  (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
  (hnodes : ∀ k, tr.node k = (nativeTrace S epochOf rho hn).node k)
  (htimes : ∀ k, tr.time k = (nativeTrace S epochOf rho hn).time k)
  (hevents : ∀ k, tr.event k = (nativeTrace S epochOf rho hn).event k)
  (hpositions : ∀ k, tr.pos k = (nativeTrace S epochOf rho hn).pos k)
  (hlabels : ∀ k, tr.label k = (nativeTrace S epochOf rho hn).label k)
  (proposer : Nat → Fin (Fintype.card V))
  (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))

include hnodes htimes hevents hpositions hlabels

/-- Whole native groups at public times have the engine event's phase. -/
theorem nativeTrace_group_phase (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hg : tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t tag) :
    ∃ i a e, rho.events[i]? = some e ∧ j = nativeCutMap S epochOf rho hn i + a ∧
      e.time = t ∧ e.phase = tag.phase ∧
      a < (nativeEventAddresses S epochOf rho hn i).length := by
  cases tag with
  | tick x due =>
    obtain ⟨i, hq⟩ := nativeTrace_tick_origin S epochOf rho hn hv tr hnodes htimes
      hevents hpositions hlabels _
      (nativeEventLabels_tickCalendar S epochOf rho hn hv tr proposer dg) hg
    have hcal := nativeTickQuery_calendar S epochOf rho hn hv hq
    rw [nativeTickQuery_iff] at hq
    refine ⟨i, 0, _, hq.1, by simpa only [Nat.add_zero] using hq.2.1, rfl, rfl, ?_⟩
    rw [nativeEventAddresses_length S epochOf rho hn hq.1]
    by_contra! hz
    have hempty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    change timedCutsAt S epochOf rho hn (rho.key y) i = [] at hempty
    rw [hempty, List.map_nil, Compose.calendarCalls_eq, List.filterMap_nil] at hcal
    cases hcal
  | _ =>
    have hl := hg.1
    rw [nativeEventLabels_nonTick S epochOf rho hn tr proposer dg _ _ _ _
      (fun _ _ h => by cases h)] at hl
    rw [nativeNonTickLabels_eq] at hl
    split at hl
    · rename_i h
      obtain ⟨e, he, ht, hph⟩ := nativeEventQuery_phase S epochOf rho hn hp h.choose_spec
      obtain ⟨a, hj, ha, _⟩ :=
          ((nativeEventQuery_iff S epochOf rho hn _ _ _ _ _).mp h.choose_spec).1
      obtain ⟨f, hf, hnode⟩ := nativeEventQuery_origin S epochOf rho hn h.choose_spec
      cases he.symm.trans hf
      refine ⟨_, a, e, he, hj, ht, hph, ?_⟩
      rw [nativeEventAddresses_length S epochOf rho hn he, hnode]
      exact ha
    · exact (hl rfl).elim

/-- Native groups at a public time are ordered across nodes by engine phase.
No fixed proposal offset or stock FG replay is needed. -/
theorem nativeTrace_phase_order (hv : rho.ExecutionValid)
    {y y' : Fin (Fintype.card V)} {j j' : Nat} {t : Time}
    {tag tag' : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))}
    (hp : (S.params (pubOf E) hn).toParams.IsPublic t)
    (hg : tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y j t tag)
    (hg' : tr.GroupAtWith (nativeEventLabels S epochOf rho hn tr proposer dg) y' j' t tag')
    (hj : j < j') : tag.phase ≤ tag'.phase := by
  obtain ⟨i, a, e, he, rfl, ht, hph, ha⟩ := nativeTrace_group_phase S epochOf rho hn tr
    hnodes htimes hevents hpositions hlabels proposer dg hv hp hg
  obtain ⟨i', a', e', he', rfl, ht', hph', ha'⟩ := nativeTrace_group_phase S epochOf rho hn tr
    hnodes htimes hevents hpositions hlabels proposer dg hv hp hg'
  have hi : i ≤ i' := by
    by_contra! h
    have := nativeCutMap_mono S epochOf rho hn (Nat.succ_le_of_lt h)
    rw [nativeCutMap_succ] at this
    omega
  rcases hi.lt_or_eq with hi | rfl
  swap
  · cases he.symm.trans he'
    omega
  have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he he' hi
  rw [← hph, ← hph']
  rcases ho with ho | ⟨_, ho⟩
  · rw [ht, ht'] at ho
    exact (lt_irrefl _ ho).elim
  · exact ho

end Consensus.Goldilocks.Dynasty.Simulation
end

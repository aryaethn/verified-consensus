module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAdmissionTags

public section

/-! # Native event segment labels

Public ticks retain the unconditional calendar and restarts stay whole.
Delivery and private-tick queries select individual admission segments.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Non-tick queries identify one segment of an actual engine event. -/
def NativeEventQuery (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) (i : Nat) : Prop :=
  (∃ a, j = nativeCutMap S epochOf rho hn i + a ∧
    a < (timedCutsAt S epochOf rho hn (rho.key y) i).length ∧
    nativeSegmentStart S epochOf rho hn i a = a) ∧
    match rho.events[i]? with
    | some (.restart v u) => v = rho.key y ∧ u = t ∧ tag = .restart
    | some (.deliver v _ u) => v = rho.key y ∧ u = t ∧
        deliveryTag (nativeSegmentLabels S epochOf rho hn i (j - nativeCutMap S epochOf rho hn i)) =
            some tag
    | some (.tick v u) => v = rho.key y ∧ u = t ∧
        ¬ (S.params (pubOf E) hn).toParams.IsPublic u ∧
        deliveryTag (nativeSegmentLabels S epochOf rho hn i (j - nativeCutMap S epochOf rho hn i)) =
            some tag
    | _ => False

theorem nativeEventQuery_iff (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) (i : Nat) :
    NativeEventQuery S epochOf rho hn y j t tag i ↔
      (∃ a, j = nativeCutMap S epochOf rho hn i + a ∧
        a < (timedCutsAt S epochOf rho hn (rho.key y) i).length ∧
        nativeSegmentStart S epochOf rho hn i a = a) ∧
        match rho.events[i]? with
        | some (.restart v u) => v = rho.key y ∧ u = t ∧ tag = .restart
        | some (.deliver v _ u) => v = rho.key y ∧ u = t ∧
            deliveryTag (nativeSegmentLabels S epochOf rho hn i
              (j - nativeCutMap S epochOf rho hn i)) = some tag
        | some (.tick v u) => v = rho.key y ∧ u = t ∧
            ¬ (S.params (pubOf E) hn).toParams.IsPublic u ∧
            deliveryTag (nativeSegmentLabels S epochOf rho hn i
              (j - nativeCutMap S epochOf rho hn i)) = some tag
        | _ => False := by
  exact Iff.rfl

open Classical in
/-- Non-ticks have labels only at matching native engine-event queries. -/
noncomputable def nativeNonTickLabels (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  if h : ∃ i, NativeEventQuery S epochOf rho hn y j t tag i then
    nativeSegmentLabels S epochOf rho hn h.choose (j - nativeCutMap S epochOf rho hn h.choose)
  else []

open Classical in
theorem nativeNonTickLabels_eq (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) :
    nativeNonTickLabels S epochOf rho hn y j t tag =
      if h : ∃ i, NativeEventQuery S epochOf rho hn y j t tag i then
        nativeSegmentLabels S epochOf rho hn h.choose (j - nativeCutMap S epochOf rho hn h.choose)
      else [] := by rfl

/-- Public ticks stay whole; deliveries and private flushes split at admissions. -/
noncomputable def nativeEventLabels
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)) :=
  fun y j t tag => match tag with
    | .tick x due => nativeTickLabels S epochOf rho hn tr proposer dg y j t x due
    | _ => nativeNonTickLabels S epochOf rho hn y j t tag

theorem nativeEventLabels_nonTick
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn)))
    (hnt : ∀ x due, tag ≠ .tick x due) :
    nativeEventLabels S epochOf rho hn tr proposer dg y j t tag =
      nativeNonTickLabels S epochOf rho hn y j t tag := by
  cases tag with
  | tick x due => exact (hnt x due rfl).elim
  | _ => rfl

theorem nativeEventLabels_tick
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool) :
    nativeEventLabels S epochOf rho hn tr proposer dg y j t (.tick x due) =
      nativeTickLabels S epochOf rho hn tr proposer dg y j t x due := by rfl

theorem nativeEventLabels_tickCalendar (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    Compose.TickCalendar (nativeEventLabels S epochOf rho hn tr proposer dg) := by
  rw [Compose.tickCalendar_iff]
  intro y j t x due
  rw [nativeEventLabels_tick]
  exact nativeTickLabels_calendar S epochOf rho hn hv tr proposer dg y j t x due

theorem nativeEventQuery_origin {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (h : NativeEventQuery S epochOf rho hn y j t tag i) :
    ∃ e, rho.events[i]? = some e ∧ e.node = rho.key y := by
  obtain ⟨_, h⟩ := h
  cases he : rho.events[i]? with
  | none => simp only [he] at h
  | some e =>
    cases e <;> simp only [he] at h
    · exact ⟨_, rfl, h.1⟩
    · exact ⟨_, rfl, h.1⟩
    · exact ⟨_, rfl, h.1⟩

theorem nativeEventLabels_eventPairing
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    Compose.EventPairing (nativeEventLabels S epochOf rho hn tr proposer dg) := by
  classical
  constructor
  · intro y j t tag k B hc
    cases tag with
    | tick x due =>
      exact nativeTickLabels_accept_next S epochOf rho hn tr proposer dg y j t x due k B hc
    | _ =>
      change (nativeNonTickLabels S epochOf rho hn y j t _)[k]? = _ at hc
      change ∃ l, (nativeNonTickLabels S epochOf rho hn y j t _)[k + 1]? = _ ∧ _
      rw [nativeNonTickLabels_eq] at hc ⊢
      split at hc
      · rename_i h
        rw [dite_eq_left h]
        obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S epochOf rho hn h.choose_spec
        obtain ⟨a, hj, _, hs⟩ := h.choose_spec.1
        have hsub : j - nativeCutMap S epochOf rho hn h.choose = a := by omega
        rw [hsub] at hc ⊢
        exact nativeSegmentLabels_accept_next S epochOf rho hn he hs hc
      · simp at hc
  · intro y j t tag k l B hc hb
    cases tag with
    | tick x due =>
      exact nativeTickLabels_block_prev S epochOf rho hn tr proposer dg y j t x due k l B hc hb
    | _ =>
      change (nativeNonTickLabels S epochOf rho hn y j t _)[k]? = _ at hc
      change ∃ q, k = q + 1 ∧ (nativeNonTickLabels S epochOf rho hn y j t _)[q]? = _
      rw [nativeNonTickLabels_eq] at hc ⊢
      split at hc
      · rename_i h
        rw [dite_eq_left h]
        obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S epochOf rho hn h.choose_spec
        obtain ⟨a, hj, _, hs⟩ := h.choose_spec.1
        have hsub : j - nativeCutMap S epochOf rho hn h.choose = a := by omega
        rw [hsub] at hc ⊢
        exact nativeSegmentLabels_block_prev S epochOf rho hn he hs hc hb
      · simp at hc

end Consensus.Goldilocks.Dynasty.Simulation
end

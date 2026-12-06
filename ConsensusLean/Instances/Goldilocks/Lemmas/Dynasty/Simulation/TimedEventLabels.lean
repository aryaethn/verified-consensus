module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTickLabels
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedAdmissionTags

public section

/-! # Whole native event labels

Public ticks retain the unconditional calendar. Restart and admission queries
select whole native engine events, including private ticks that flush held votes.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Non-tick queries identify actual engine events and their canonical tag. -/
def NativeEventQuery (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) (i : Nat) : Prop :=
  j = nativeCutMap S P rho hn i ∧
    match rho.events[i]? with
    | some (.restart v u) => v = rho.key y ∧ u = t ∧ tag = .restart
    | some (.deliver v _ u) => v = rho.key y ∧ u = t ∧
        deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag
    | some (.tick v u) => v = rho.key y ∧ u = t ∧
        ¬ (S.params (pubOf E) hn).toParams.IsPublic u ∧
        deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag
    | _ => False

theorem nativeEventQuery_iff (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) (i : Nat) :
    NativeEventQuery S P rho hn y j t tag i ↔
      j = nativeCutMap S P rho hn i ∧
        match rho.events[i]? with
        | some (.restart v u) => v = rho.key y ∧ u = t ∧ tag = .restart
        | some (.deliver v _ u) => v = rho.key y ∧ u = t ∧
            deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag
        | some (.tick v u) => v = rho.key y ∧ u = t ∧
            ¬ (S.params (pubOf E) hn).toParams.IsPublic u ∧
            deliveryTag ((timedCutsAt S P rho hn v i).map Prod.snd) = some tag
        | _ => False := by
  exact Iff.rfl

open Classical in
/-- Non-ticks have labels only at matching native engine-event queries. -/
noncomputable def nativeNonTickLabels (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  if h : ∃ i, NativeEventQuery S P rho hn y j t tag i then
    (timedCutsAt S P rho hn (rho.key y) h.choose).map Prod.snd
  else []

open Classical in
theorem nativeNonTickLabels_eq (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))) :
    nativeNonTickLabels S P rho hn y j t tag =
      if h : ∃ i, NativeEventQuery S P rho hn y j t tag i then
        (timedCutsAt S P rho hn (rho.key y) h.choose).map Prod.snd else [] := by rfl

/-- The native supplier never splits an engine event at receipt or flush boundaries. -/
noncomputable def nativeEventLabels
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    RunTrace.EventLabels (goldilocksNode (S.params (pubOf E) hn)) :=
  fun y j t tag => match tag with
    | .tick x due => nativeTickLabels S P rho hn tr proposer dg y j t x due
    | _ => nativeNonTickLabels S P rho hn y j t tag

theorem nativeEventLabels_nonTick
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn)))
    (hnt : ∀ x due, tag ≠ .tick x due) :
    nativeEventLabels S P rho hn tr proposer dg y j t tag =
      nativeNonTickLabels S P rho hn y j t tag := by
  cases tag with
  | tick x due => exact (hnt x due rfl).elim
  | _ => rfl

theorem nativeEventLabels_tick
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool) :
    nativeEventLabels S P rho hn tr proposer dg y j t (.tick x due) =
      nativeTickLabels S P rho hn tr proposer dg y j t x due := by rfl

theorem nativeEventLabels_tickCalendar (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V))) :
    Compose.TickCalendar (nativeEventLabels S P rho hn tr proposer dg) := by
  rw [Compose.tickCalendar_iff]
  intro y j t x due
  rw [nativeEventLabels_tick]
  exact nativeTickLabels_calendar S P rho hn hv tr proposer dg y j t x due

theorem nativeEventQuery_origin {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {tag : Goldilocks.Node.Event (goldilocksNode (S.params (pubOf E) hn))} {i : Nat}
    (h : NativeEventQuery S P rho hn y j t tag i) :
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
    Compose.EventPairing (nativeEventLabels S P rho hn tr proposer dg) := by
  classical
  constructor
  · intro y j t tag k B hc
    cases tag with
    | tick x due => exact nativeTickLabels_accept_next S P rho hn tr proposer dg y j t x due k B hc
    | _ =>
      change (nativeNonTickLabels S P rho hn y j t _)[k]? = _ at hc
      change ∃ l, (nativeNonTickLabels S P rho hn y j t _)[k + 1]? = _ ∧ _
      rw [nativeNonTickLabels_eq] at hc ⊢
      split at hc
      · rename_i h
        rw [dite_eq_left h]
        obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S P rho hn h.choose_spec
        have hl := timedCutsAt_labels S P rho hn he
        rw [hn'] at hl
        rw [hl] at hc ⊢
        exact engineEventCuts_accept_next S P rho hn _ _ _
          (self_eq_ownKey S P rho hn _ _) hc
      · simp at hc
  · intro y j t tag k l B hc hb
    cases tag with
    | tick x due =>
      exact nativeTickLabels_block_prev S P rho hn tr proposer dg y j t x due k l B hc hb
    | _ =>
      change (nativeNonTickLabels S P rho hn y j t _)[k]? = _ at hc
      change ∃ q, k = q + 1 ∧ (nativeNonTickLabels S P rho hn y j t _)[q]? = _
      rw [nativeNonTickLabels_eq] at hc ⊢
      split at hc
      · rename_i h
        rw [dite_eq_left h]
        obtain ⟨e, he, hn'⟩ := nativeEventQuery_origin S P rho hn h.choose_spec
        have hl := timedCutsAt_labels S P rho hn he
        rw [hn'] at hl
        rw [hl] at hc ⊢
        exact engineEventCuts_block_prev S P rho hn _ _ _
          (self_eq_ownKey S P rho hn _ _) hc hb
      · simp at hc

end Consensus.Goldilocks.Dynasty.Simulation
end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCalendarEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedGroups
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers

public section

/-! # Native tick labels and their unconditional calendar

Matching engine queries retain the entire native tick. Unmatched queries
retain the stock calendar so that the calendar law holds at every query.
-/

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- A tick query locates one whole native engine event, not a sub-handler. -/
def NativeTickQuery (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (due : Bool) (i : Nat) : Prop :=
  rho.events[i]? = some (.tick (rho.key y) t) ∧
    j = nativeCutMap S epochOf rho hn i ∧
    (S.params (pubOf E) hn).toParams.IsPublic t ∧ due = S.sign (pubOf E) y t

theorem nativeTickQuery_iff (y : Fin (Fintype.card V)) (j : Nat) (t : Time)
    (due : Bool) (i : Nat) : NativeTickQuery S epochOf rho hn y j t due i ↔
    rho.events[i]? = some (.tick (rho.key y) t) ∧
      j = nativeCutMap S epochOf rho hn i ∧
      (S.params (pubOf E) hn).toParams.IsPublic t ∧ due = S.sign (pubOf E) y t := by
  exact Iff.rfl

theorem nativeTickQuery_unique {y : Fin (Fintype.card V)} {j : Nat} {t : Time}
    {due : Bool} {i i' : Nat}
    (hv : rho.ExecutionValid)
    (hi : NativeTickQuery S epochOf rho hn y j t due i)
    (hi' : NativeTickQuery S epochOf rho hn y j t due i') : i = i' := by
  obtain ⟨_, h1⟩ := List.getElem?_eq_some_iff.mp hi.1
  obtain ⟨_, h2⟩ := List.getElem?_eq_some_iff.mp hi'.1
  exact hv.nodup.getElem_inj_iff.mp (h1.trans h2.symm)

omit [DecidableEq V] in
theorem calendarCalls_eq_compose (cs : List (Cut (goldilocksNode (S.params (pubOf E) hn)))) :
    calendarCalls cs = Compose.calendarCalls cs := by
  rw [calendarCalls_eq, Compose.calendarCalls_eq]
  congr 1
  funext c
  cases c with
  | ac l =>
    rcases l with ⟨call, frame, emits⟩
    cases call <;> rfl
  | fg l => rfl

theorem nativeTickQuery_calendar (hv : rho.ExecutionValid)
    {y : Fin (Fintype.card V)} {j : Nat} {t : Time} {due : Bool} {i : Nat}
    (h : NativeTickQuery S epochOf rho hn y j t due i) :
    Compose.calendarCalls ((timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd) =
      [false] ++ if due then [true] else [] := by
  obtain ⟨he, _, hp, hd⟩ := h
  have hc := calendarCalls_timedCutsAt S epochOf rho hn hv he
  rw [calendarCalls_eq_compose S hn] at hc
  simp only [hp, ite_true, Model.Run.ownKey, rho.key.symm_apply_apply] at hc
  simpa only [hd, Model.Event.node] using hc

open Classical in
/-- Native tick lists are used on matching engine queries. Other tick queries
retain the stock calendar, rather than inventing an empty tick. -/
noncomputable def nativeTickLabels
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool) :
    List (Cut (goldilocksNode (S.params (pubOf E) hn))) :=
  if h : ∃ i, NativeTickQuery S epochOf rho hn y j t due i ∧
      ∀ B acc, .fg (.block B acc) ∈
        (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd → B.input = x then
    (timedCutsAt S epochOf rho hn (rho.key y) h.choose).map Prod.snd
  else tr.stockLabels proposer dg y j t (.tick x due)

open Classical in
theorem nativeTickLabels_eq
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool) :
    nativeTickLabels S epochOf rho hn tr proposer dg y j t x due =
      if h : ∃ i, NativeTickQuery S epochOf rho hn y j t due i ∧
          ∀ B acc, .fg (.block B acc) ∈
            (timedCutsAt S epochOf rho hn (rho.key y) i).map Prod.snd → B.input = x then
        (timedCutsAt S epochOf rho hn (rho.key y) h.choose).map Prod.snd
      else tr.stockLabels proposer dg y j t (.tick x due) := by rfl

theorem nativeTickLabels_calendar (hv : rho.ExecutionValid)
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool) :
    Compose.calendarCalls (nativeTickLabels S epochOf rho hn tr proposer dg y j t x due) =
      [false] ++ if due then [true] else [] := by
  classical
  rw [nativeTickLabels_eq]
  split
  · rename_i h
    exact nativeTickQuery_calendar S epochOf rho hn hv h.choose_spec.1
  · have h := Compose.stock_tickCalendar (tr := tr) (proposer := proposer) (dg := dg)
    rw [Compose.tickCalendar_iff] at h
    exact h y j t x due

theorem timedCutsAt_labels {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) :
    (timedCutsAt S epochOf rho hn e.node i).map Prod.snd =
      engineEventCuts S epochOf rho hn e.node (rho.stateBefore i) e := by
  rw [timedCutsAt_eq S epochOf rho hn _ he, List.map_map]
  exact congrFun List.map_id_fun _

theorem nativeTickLabels_accept_next
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool)
    (k : Nat) (B : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (nativeTickLabels S epochOf rho hn tr proposer dg y j t x due)[k]? =
      some (.fg (.block B true))) :
    ∃ l : ACLabel (goldilocksNode (S.params (pubOf E) hn)),
      (nativeTickLabels S epochOf rho hn tr proposer dg y j t x due)[k + 1]? =
        some (.ac l) ∧ l.call = .block B := by
  classical
  rw [nativeTickLabels_eq] at hc ⊢
  split at hc
  · rename_i h
    rw [dite_eq_left h]
    have he := h.choose_spec.1.1
    have hl := timedCutsAt_labels S epochOf rho hn he
    dsimp only [Model.Event.node] at hl
    rw [hl] at hc ⊢
    exact engineEventCuts_accept_next S epochOf rho hn _ _ _
      (self_eq_ownKey S epochOf rho hn _ _) hc
  · rename_i h
    rw [dite_eq_right h]
    exact (Compose.stock_eventPairing (tr := tr) (proposer := proposer) (dg := dg)).accept_next
      y j t (.tick x due) k B hc

theorem nativeTickLabels_block_prev
    (tr : RunTrace (goldilocksNode (S.params (pubOf E) hn)))
    (proposer : Nat → Fin (Fintype.card V))
    (dg : Digest (List (FG.Att (Fintype.card V))) (AC.Payload (Fintype.card V)))
    (y : Fin (Fintype.card V)) (j : Nat) (t : Time) (x : Nat) (due : Bool)
    (k : Nat) (l : ACLabel (goldilocksNode (S.params (pubOf E) hn)))
    (B : (goldilocksNode (S.params (pubOf E) hn)).Blk)
    (hc : (nativeTickLabels S epochOf rho hn tr proposer dg y j t x due)[k]? = some (.ac l))
    (hb : l.call = .block B) :
    ∃ q, k = q + 1 ∧
      (nativeTickLabels S epochOf rho hn tr proposer dg y j t x due)[q]? =
        some (.fg (.block B true)) := by
  classical
  rw [nativeTickLabels_eq] at hc ⊢
  split at hc
  · rename_i h
    rw [dite_eq_left h]
    have he := h.choose_spec.1.1
    have hl := timedCutsAt_labels S epochOf rho hn he
    dsimp only [Model.Event.node] at hl
    rw [hl] at hc ⊢
    exact engineEventCuts_block_prev S epochOf rho hn _ _ _
      (self_eq_ownKey S epochOf rho hn _ _) hc hb
  · rename_i h
    rw [dite_eq_right h]
    exact (Compose.stock_eventPairing (tr := tr) (proposer := proposer) (dg := dg)).block_prev
      y j t (.tick x due) k l B hc hb

end Consensus.Goldilocks.Dynasty.Simulation
end

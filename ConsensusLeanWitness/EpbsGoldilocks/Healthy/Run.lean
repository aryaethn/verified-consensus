module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Calls
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Params
public import ConsensusLean.Lemmas.Model.Canonical.Events

@[expose] public section

/-! # Healthy kit: the base run and engine steps

`baseH`: no fault, no transaction, horizon `18`, the selection `selH` and the slot hash. The run of
the kit is `runH es hz` for its event list `es` and horizon `hz` (default `18`); this file unfolds
one tick and one delivery of the engine for any event list. -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

noncomputable abbrev Loc := Family.Local epH pubH

/-- The base run: no fault, no transaction, no event. -/
noncomputable def baseH : Run FH envH where
  faultyAt _ := ∅
  faultyAt_mono _ _ _ := le_rfl
  horizon := 18
  events := []
  key := Equiv.refl _
  sel := selH
  submit _ _ := []
  relay _ _ := []
  hash := hashH
  issue q := q.2.2.elim
  verify _ _ := false

/-- The run with events `es`. -/
noncomputable abbrev runH (es : List (Event VH PH.Object)) (hz : Nat := 18) : Run FH envH :=
  {baseH with events := es, horizon := hz}

theorem ownKey_eq (v : VH) : baseH.ownKey v = v := rfl

theorem sel_univ {r : Role} (h : ∀ s, r ≠ .proposer s) (k : Fin N) : k ∈ baseH.sel r := by
  cases r with
  | proposer s => exact absurd rfl (h s)
  | _ => exact Finset.mem_univ k

theorem mempool_nil (v : VH) (t : Time) : mempool baseH.inbox v t = [] := by
  unfold mempool
  split
  · rfl
  · simp [Run.inbox, baseH]

theorem awake_true (v : VH) (t : Time) : envH.awake v t = true := rfl

/-! ## Stepping the world -/

variable {es : List (Event VH PH.Object)}

theorem stateBefore_tick {i : Nat} {w : VH} {t : Time}
    (he : (runH es hz).events[i]? = some (.tick w t)) (v : VH) :
    (runH es hz).stateBefore (i + 1) v =
      if v = w then (baseH.tick ((runH es hz).stateBefore i v) v t).1
      else (runH es hz).stateBefore i v := by
  rw [Run.stateBefore_succ (runH es hz) he]
  simp only [Run.step, Function.update_apply]
  split <;> rename_i h
  · subst h; rfl
  · rfl

theorem stateBefore_deliver {i : Nat} {w : VH} {o : PH.Object} {t : Time}
    (he : (runH es hz).events[i]? = some (.deliver w o t)) (v : VH) :
    (runH es hz).stateBefore (i + 1) v =
      if v = w then (baseH.deliver ((runH es hz).stateBefore i v) v o t).1
      else (runH es hz).stateBefore i v := by
  rw [Run.stateBefore_succ (runH es hz) he]
  simp only [Run.step, Function.update_apply]
  split <;> rename_i h
  · subst h; rfl
  · rfl

theorem releasesAt_tick {i : Nat} {w : VH} {t : Time}
    (he : (runH es hz).events[i]? = some (.tick w t)) :
    (runH es hz).releasesAt i = (baseH.tick ((runH es hz).stateBefore i w) w t).2 := by
  unfold Run.releasesAt
  rw [he]
  rfl

theorem releasesAt_deliver {i : Nat} {w : VH} {o : PH.Object} {t : Time}
    (he : (runH es hz).events[i]? = some (.deliver w o t)) :
    (runH es hz).releasesAt i = (baseH.deliver ((runH es hz).stateBefore i w) w o t).2 := by
  unfold Run.releasesAt
  rw [he]
  rfl

end Consensus.EpbsGoldilocks.Healthy

end

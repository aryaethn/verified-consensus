module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Engine
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Apply
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # The run trace of an ePBS run

The FG calls of an ePBS run, event by event (`calls`), flattened into cuts (`cuts`): cut `i`
is the `j`-th FG call of event `e`, at the event's node and time. `runTrace` is the Goldilocks
`RunTrace` over `epbsAC` whose labelled cuts are exactly these FG calls (every one an FG cut), and
whose post-states carry the FG state the call leaves. Its FG projection replays the run: before
the first cut of event `e`, every node's `(Σ, Λ)` is that of the engine world before `e`
(`state_offs`), and inside the event it is the fold of the event's earlier calls
(`state_within`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The AC parameters of the run's nodes. -/
noncomputable abbrev sp (ep : EpbsParams) (E : Env V) (hn : 0 < (pubOf E).n) :
    Goldilocks.AC.ACParams :=
  clock ep (pubOf E) hn

/-- The FG calls of event `e`, from the world before it. -/
noncomputable def calls (e : Nat) : List (Label ep (pubOf E) hn) :=
  match rho.events[e]? with
  | some ev => eventCalls rho hn (rho.stateBefore e) ev
  | none => []

/-- The cuts of the first `e` events: event index, position, call. -/
noncomputable def cutsUpTo (e : Nat) : List (Nat × Nat × Label ep (pubOf E) hn) :=
  (List.range e).flatMap fun e' => (calls rho hn e').zipIdx.map fun c => (e', c.2, c.1)

theorem cutsUpTo_succ (e : Nat) :
    cutsUpTo rho hn (e + 1) =
      cutsUpTo rho hn e ++ (calls rho hn e).zipIdx.map fun c => (e, c.2, c.1) := by
  simp only [cutsUpTo, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem cutsUpTo_add (e k : Nat) : ∃ l, cutsUpTo rho hn (e + k) = cutsUpTo rho hn e ++ l := by
  induction k with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l ++ (calls rho hn (e + k)).zipIdx.map fun c => (e + k, c.2, c.1), ?_⟩
    rw [← Nat.add_assoc, cutsUpTo_succ, hl, List.append_assoc]

/-- The index of the first cut of event `e`. -/
noncomputable def offs (e : Nat) : Nat := (cutsUpTo rho hn e).length

theorem offs_succ (e : Nat) : offs rho hn (e + 1) = offs rho hn e + (calls rho hn e).length := by
  simp [offs, cutsUpTo_succ]

theorem offs_mono {a b : Nat} (h : a ≤ b) : offs rho hn a ≤ offs rho hn b := by
  obtain ⟨l, hl⟩ := cutsUpTo_add rho hn a (b - a)
  rw [show a + (b - a) = b by omega] at hl
  simp only [offs, hl, List.length_append]
  omega

/-- All cuts of the run. -/
noncomputable def cuts : List (Nat × Nat × Label ep (pubOf E) hn) :=
  cutsUpTo rho hn rho.events.length

theorem cuts_length : (cuts rho hn).length = offs rho hn rho.events.length := by rfl

/-- The cut at `offs e + j` is the `j`-th call of event `e`. -/
theorem cuts_at {e j : Nat} (he : e < rho.events.length) (hj : j < (calls rho hn e).length) :
    (cuts rho hn)[offs rho hn e + j]? = some (e, j, (calls rho hn e)[j]) := by
  obtain ⟨l, hl⟩ := cutsUpTo_add rho hn (e + 1) (rho.events.length - (e + 1))
  rw [show e + 1 + (rho.events.length - (e + 1)) = rho.events.length by omega] at hl
  unfold cuts
  rw [hl, cutsUpTo_succ, List.append_assoc, offs, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

/-- Every cut is the call of some event at its position. -/
theorem cuts_inv {i : Nat} {c : Nat × Nat × Label ep (pubOf E) hn}
    (h : (cuts rho hn)[i]? = some c) :
    c.1 < rho.events.length ∧ ∃ hj : c.2.1 < (calls rho hn c.1).length,
      i = offs rho hn c.1 + c.2.1 ∧ c.2.2 = (calls rho hn c.1)[c.2.1] := by
  suffices H : ∀ n, n ≤ rho.events.length → ∀ i, (cutsUpTo rho hn n)[i]? = some c →
      c.1 < n ∧ ∃ hj : c.2.1 < (calls rho hn c.1).length,
        i = offs rho hn c.1 + c.2.1 ∧ c.2.2 = (calls rho hn c.1)[c.2.1] from
    H _ le_rfl i h
  intro n
  induction n with
  | zero => intro _ i h; simp [cutsUpTo] at h
  | succ n ih =>
    intro hn' i h
    rw [cutsUpTo_succ] at h
    by_cases hi : i < (cutsUpTo rho hn n).length
    · rw [List.getElem?_append_left hi] at h
      obtain ⟨h1, h2⟩ := ih (by omega) i h
      exact ⟨by omega, h2⟩
    · rw [List.getElem?_append_right (by omega)] at h
      have hj : i - (cutsUpTo rho hn n).length < (calls rho hn n).length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simpa using this
      simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hj,
        Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨by omega, by simpa using hj, ?_, by simp⟩
      simp only [offs]; omega


/-! ## The trace -/

/-- The validator of event `e`. -/
noncomputable def evNode (e : Nat) : V :=
  match rho.events[e]? with
  | some ev => ev.node
  | none => rho.key ⟨0, hn⟩

/-- The time of event `e`; past the last event, the horizon. -/
noncomputable def evTime (e : Nat) : Time :=
  match rho.events[e]? with
  | some ev => ev.time
  | none => rho.horizon

/-- The node state after the `j`-th call of event `e`: the node before the event, with the FG
state the event's first `j + 1` calls leave. -/
noncomputable def postAt (e j : Nat) : NodeState (epbsAC (sp ep E hn)) :=
  let L := (rho.stateBefore e (evNode rho hn e)).st
  let s := fgFold (key' hn L) (fgState hn L) ((calls rho hn e).take (j + 1))
  { (L.node : NodeState (epbsAC (sp ep E hn))) with fg := s.1, record := s.2 }

/-- The run trace of the run: its FG calls, cut by cut. -/
noncomputable def runTrace : RunTrace (epbsAC (sp ep E hn)) where
  init y := ((rho.initWorld (rho.key y)).st.node : NodeState (epbsAC (sp ep E hn)))
  node i := match (cuts rho hn)[i]? with
    | some c => rho.ownKey (evNode rho hn c.1)
    | none => ⟨0, hn⟩
  time i := match (cuts rho hn)[i]? with
    | some c => evTime rho c.1
    | none => rho.horizon
  event i := match (cuts rho hn)[i]? with
    | some c => c.1
    | none => rho.events.length
  pos i := match (cuts rho hn)[i]? with
    | some c => c.2.1
    | none => 0
  label i := (cuts rho hn)[i]?.map fun c => .fg c.2.2
  post i := match (cuts rho hn)[i]? with
    | some c => postAt rho hn c.1 c.2.1
    | none => ((rho.initWorld (rho.key ⟨0, hn⟩)).st.node : NodeState (epbsAC (sp ep E hn)))
  awake y t := E.awake (rho.key y) t = true

/-! ## Characterising lemmas -/

section Fields

variable {rho hn}

theorem node_of {i : Nat} {c : Nat × Nat × Label ep (pubOf E) hn}
    (hc : (cuts rho hn)[i]? = some c) :
    (runTrace rho hn).node i = rho.ownKey (evNode rho hn c.1) := by
  simp only [runTrace, hc]
  rfl

theorem label_of {i : Nat} {c : Nat × Nat × Label ep (pubOf E) hn}
    (hc : (cuts rho hn)[i]? = some c) : (runTrace rho hn).label i = some (.fg c.2.2) := by
  simp [runTrace, hc]

theorem label_none {i : Nat} (hc : (cuts rho hn)[i]? = none) :
    (runTrace rho hn).label i = none := by
  simp [runTrace, hc]

theorem time_of {i : Nat} {c : Nat × Nat × Label ep (pubOf E) hn}
    (hc : (cuts rho hn)[i]? = some c) : (runTrace rho hn).time i = evTime rho c.1 := by
  simp only [runTrace, hc]

theorem time_none {i : Nat} (hc : (cuts rho hn)[i]? = none) :
    (runTrace rho hn).time i = rho.horizon := by
  simp only [runTrace, hc]

theorem post_of {i : Nat} {c : Nat × Nat × Label ep (pubOf E) hn}
    (hc : (cuts rho hn)[i]? = some c) :
    (((runTrace rho hn).post i).fg, ((runTrace rho hn).post i).record) =
      fgFold (key' hn (rho.stateBefore c.1 (evNode rho hn c.1)).st)
        (fgState hn (rho.stateBefore c.1 (evNode rho hn c.1)).st)
        ((calls rho hn c.1).take (c.2.1 + 1)) := by
  simp only [runTrace, hc]
  rfl

theorem init_eq (y : Fin (Fintype.card V)) :
    (runTrace rho hn).init y = ((rho.initWorld (rho.key y)).st.node :
      NodeState (epbsAC (sp ep E hn))) := by
  rfl

omit [DecidableEq V] in
theorem evTime_of {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev) :
    evTime rho e = ev.time := by
  simp [evTime, he]

omit [DecidableEq V] in
theorem evTime_none {e : Nat} (he : rho.events[e]? = none) : evTime rho e = rho.horizon := by
  simp [evTime, he]

end Fields

/-! ## Keys -/

omit [DecidableEq V] in
theorem key_init (v : V) : (rho.initWorld v).st.key = rho.ownKey v := rfl

include hn in
/-- Every node keeps its own key. -/
theorem key_stateBefore (e : Nat) (v : V) : (rho.stateBefore e v).st.key = rho.ownKey v := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih =>
    cases he : rho.events[e]? with
    | none =>
      have h : rho.events.length ≤ e := List.getElem?_eq_none_iff.mp he
      simp only [Run.stateBefore, List.take_of_length_le h,
        List.take_of_length_le (by omega : rho.events.length ≤ e + 1)] at ih ⊢
      exact ih v
    | some ev =>
      rw [Run.stateBefore_succ rho he]
      by_cases hv : v = ev.node
      · subst hv
        have h := (event_fgChain rho hn (rho.stateBefore e) ev).2
        erw [key'_eq, key'_eq] at h
        exact h.trans (ih _)
      · rw [step_other rho (rho.stateBefore e) ev hv]
        exact ih v

/-! ## The FG projection replays the run -/

omit [DecidableEq V] in
theorem evNode_of {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev) :
    evNode rho hn e = ev.node := by
  simp [evNode, he]

theorem calls_of {e : Nat} {ev : Event V (Pr ep E).Object} (he : rho.events[e]? = some ev) :
    calls rho hn e = eventCalls rho hn (rho.stateBefore e) ev := by
  simp [calls, he]

theorem calls_none {e : Nat} (he : rho.events[e]? = none) : calls rho hn e = [] := by
  simp [calls, he]

/-- The projection's state of `y` inside event `e`, after its first `j` calls. -/
theorem state_within {e : Nat} (he : e < rho.events.length)
    (h0 : ∀ y, (runTrace rho hn).projFG.state y (offs rho hn e) =
      fgState hn (rho.stateBefore e (rho.key y)).st)
    {j : Nat} (hj : j ≤ (calls rho hn e).length) (y : Fin (Fintype.card V)) :
    (runTrace rho hn).projFG.state y (offs rho hn e + j) =
      if rho.key y = evNode rho hn e then
        fgFold (key' hn (rho.stateBefore e (evNode rho hn e)).st)
          (fgState hn (rho.stateBefore e (evNode rho hn e)).st) ((calls rho hn e).take j)
      else fgState hn (rho.stateBefore e (rho.key y)).st := by
  induction j with
  | zero =>
    rw [Nat.add_zero]
    refine (h0 y).trans ?_
    split
    · rename_i h; rw [h, List.take_zero, fgFold_nil]
    · rfl
  | succ j ih =>
    have hc := cuts_at rho hn he (j := j) (by omega)
    rw [← Nat.add_assoc]
    have hnode : (runTrace rho hn).projFG.node (offs rho hn e + j) =
        rho.ownKey (evNode rho hn e) := by
      simp only [RunTrace.projFG, runTrace, hc]
      rfl
    have hlabel : (runTrace rho hn).projFG.label (offs rho hn e + j) ≠ none := by
      simp [RunTrace.projFG, runTrace, hc, RunTrace.fgLabel]
    have hpost : (runTrace rho hn).projFG.post (offs rho hn e + j) =
        ((postAt rho hn e j).fg, (postAt rho hn e j).record) := by
      simp only [RunTrace.projFG, runTrace, hc]
    erw [Trace.state.eq_2]
    by_cases hy : rho.key y = evNode rho hn e
    · have hk : rho.ownKey (evNode rho hn e) = y := by
        rw [← hy]; exact rho.key.symm_apply_apply y
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnode.trans hk, hlabel⟩), hpost,
        ite_eq_left_of_eq_true _ _ (eq_true hy)]
      rfl
    · have hk : ¬ rho.ownKey (evNode rho hn e) = y := by
        intro h; apply hy; rw [← h]; exact rho.key.apply_symm_apply _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hk (hnode.symm.trans h.1))),
        ih (by omega), ite_eq_right_of_eq_false _ _ (eq_false hy),
        ite_eq_right_of_eq_false _ _ (eq_false hy)]

/-- Before the first cut of event `e`, the projection's state of every node is its engine
`(Σ, Λ)` before `e`. -/
theorem state_offs {e : Nat} (he : e ≤ rho.events.length) (y : Fin (Fintype.card V)) :
    (runTrace rho hn).projFG.state y (offs rho hn e) =
      fgState hn (rho.stateBefore e (rho.key y)).st := by
  induction e generalizing y with
  | zero => rfl
  | succ e ih =>
    have he' : e < rho.events.length := by omega
    obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
      ⟨rho.events[e], List.getElem?_eq_getElem he'⟩
    rw [offs_succ, state_within rho hn he' (fun y => ih (by omega) y) le_rfl,
      List.take_length, Run.stateBefore_succ rho hev]
    have hch := (event_fgChain rho hn (rho.stateBefore e) ev)
    rw [evNode_of rho hn hev, calls_of rho hn hev]
    split
    · rename_i hy
      rw [hy, ← hch.1.eq_fold]
    · rename_i hy
      rw [step_other rho (rho.stateBefore e) ev hy]

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end

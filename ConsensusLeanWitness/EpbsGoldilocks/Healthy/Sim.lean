module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Step

@[expose] public section

/-! # Healthy kit: simulating a run

A symbolic world gives each node a symbolic engine node (`Wd`). `stepE` runs one event on it,
and `SimOk` checks, decidably, that every event of a list is one the symbolic machine handles.
Under `SimOk`, the engine's worlds and releases are the simulated ones (`stateBefore_sim`,
`releasesAt_sim`). -/

namespace Consensus.EpbsGoldilocks.Healthy

variable {hz : Nat}

open Goldilocks Model

/-- A symbolic world. -/
abbrev Wd := VH → Nd
/-- An event of the kit's runs. -/
abbrev Ev := Event VH PH.Object

/-- The initial world. -/
noncomputable def w0 : Wd := fun v => ⟨S0 v, [], []⟩

/-- One event on a symbolic world: the new world and the released objects. -/
noncomputable def stepE (w : Wd) : Ev → Wd × List PH.Object
  | .tick v t => let r := tickN v t (w v); (Function.update w v r.1, r.2)
  | .deliver v o t => let r := deliverN v t (w v) o; (Function.update w v r.1, r.2)
  | .restart _ _ => (w, [])

/-- The event is one the symbolic machine handles. -/
def EvOk (w : Wd) : Ev → Prop
  | .tick v t => TickOk v t (w v)
  | .deliver v o t => DeliverOk v t (w v) o
  | .restart _ _ => False

noncomputable instance (w : Wd) (e : Ev) : Decidable (EvOk w e) := by
  cases e <;> unfold EvOk <;> infer_instance

/-- The world after a list of events. -/
noncomputable def simW (w : Wd) (es : List Ev) : Wd := es.foldl (fun w e => (stepE w e).1) w

/-- Every event of the list is handled. -/
def SimOk : Wd → List Ev → Prop
  | _, [] => True
  | w, e :: es => EvOk w e ∧ SimOk (stepE w e).1 es

noncomputable instance decSimOk : ∀ (w : Wd) (es : List Ev), Decidable (SimOk w es)
  | _, [] => isTrue trivial
  | w, e :: es => by
    unfold SimOk
    haveI := decSimOk (stepE w e).1 es
    infer_instance

/-- The engine world of a symbolic world. -/
noncomputable def ndW (w : Wd) : VH → Model.Node PH := fun v => (w v).nd

theorem good_w0 (v : VH) : Good (w0 v) :=
  ⟨S0_ok v, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    fun _ h => absurd h List.not_mem_nil⟩

theorem nd_update (w : Wd) (v : VH) (x : Nd) :
    ndW (Function.update w v x) = Function.update (ndW w) v x.nd := by
  funext u
  by_cases h : u = v
  · subst h; simp [ndW]
  · simp [ndW, Function.update_of_ne h]

theorem good_update {w : Wd} (hw : ∀ v, Good (w v)) {v : VH} {x : Nd} (hx : Good x) :
    ∀ u, Good (Function.update w v x u) := by
  intro u
  by_cases h : u = v
  · subst h; simpa using hx
  · rw [Function.update_of_ne h]; exact hw u

variable {es : List Ev}

theorem step_sim {w : Wd} (hw : ∀ v, Good (w v)) {e : Ev} (he : EvOk w e) :
    (runH es hz).step (ndW w) e = ndW (stepE w e).1 ∧ ∀ v, Good ((stepE w e).1 v) := by
  cases e with
  | tick v t =>
    obtain ⟨h1, h2⟩ := tick_eq (es := es) (hz := hz) (hw v) he
    refine ⟨?_, good_update hw h2⟩
    change Function.update (ndW w) v ((runH es hz).tick (w v).nd v t).1 = _
    rw [h1]
    exact (nd_update _ _ _).symm
  | deliver v o t =>
    obtain ⟨h1, h2⟩ := deliver_eq (es := es) (hz := hz) (hw v) he
    refine ⟨?_, good_update hw h2⟩
    change Function.update (ndW w) v ((runH es hz).deliver (w v).nd v o t).1 = _
    rw [h1]
    exact (nd_update _ _ _).symm
  | restart v t => exact he.elim

theorem releases_sim {w : Wd} (hw : ∀ v, Good (w v)) {e : Ev} (he : EvOk w e) :
    (match e with
      | .tick v t => ((runH es hz).tick (ndW w v) v t).2
      | .deliver v o t => ((runH es hz).deliver (ndW w v) v o t).2
      | .restart _ _ => []) = (stepE w e).2 := by
  cases e with
  | tick v t => exact congrArg Prod.snd (tick_eq (es := es) (hz := hz) (hw v) he).1
  | deliver v o t => exact congrArg Prod.snd (deliver_eq (es := es) (hz := hz) (hw v) he).1
  | restart v t => exact he.elim

theorem fold_sim : ∀ (l : List Ev) (w : Wd), (∀ v, Good (w v)) → SimOk w l →
    l.foldl (runH es hz).step (ndW w) = ndW (simW w l) ∧ ∀ v, Good (simW w l v)
  | [], w, hw, _ => ⟨rfl, hw⟩
  | e :: l, w, hw, h => by
    obtain ⟨s1, s2⟩ := step_sim (es := es) (hz := hz) hw h.1
    rw [List.foldl_cons, s1]
    exact fold_sim l _ s2 h.2

theorem simOk_take : ∀ (l : List Ev) (w : Wd) (i : Nat), SimOk w l → SimOk w (l.take i)
  | [], _, _, _ => by simp [SimOk]
  | _ :: _, _, 0, _ => trivial
  | e :: l, w, i + 1, h => ⟨h.1, simOk_take l _ i h.2⟩

theorem initWorld_nd : (runH es hz).initWorld = ndW w0 := funext fun v => initWorld_eq v

/-- The engine's world before event `i` is the simulated one. -/
theorem stateBefore_sim (h : SimOk w0 es) (i : Nat) :
    (runH es hz).stateBefore i = ndW (simW w0 (es.take i)) := by
  unfold Run.stateBefore
  rw [show (runH es hz).events = es from rfl, initWorld_nd]
  exact (fold_sim _ w0 good_w0 (simOk_take es w0 i h)).1

theorem good_sim (h : SimOk w0 es) (i : Nat) (v : VH) : Good (simW w0 (es.take i) v) :=
  (fold_sim (es := es) (hz := 18) _ w0 good_w0 (simOk_take es w0 i h)).2 v

theorem simOk_at : ∀ (l : List Ev) (w : Wd) (i : Nat) (e : Ev), SimOk w l → l[i]? = some e →
    EvOk (simW w (l.take i)) e
  | [], _, _, _, _, h => by simp at h
  | e' :: l, w, 0, e, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he; exact h.1
  | e' :: l, w, i + 1, e, h, he => simOk_at l _ i e h.2 he

/-- The objects released by event `i` are the simulated ones. -/
theorem releasesAt_sim (h : SimOk w0 es) {i : Nat} {e : Ev} (he : es[i]? = some e) :
    (runH es hz).releasesAt i = (stepE (simW w0 (es.take i)) e).2 := by
  unfold Run.releasesAt
  rw [show (runH es hz).events = es from rfl, he, stateBefore_sim h]
  have := releases_sim (es := es) (hz := hz) (good_sim h i) (simOk_at es w0 i e h he)
  cases e with
  | tick v t => exact this
  | deliver v o t => exact this
  | restart v t => exact (simOk_at es w0 i _ h he).elim

end Consensus.EpbsGoldilocks.Healthy

end

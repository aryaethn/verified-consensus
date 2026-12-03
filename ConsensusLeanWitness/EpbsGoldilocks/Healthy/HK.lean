module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Valid

@[expose] public section

/-! # Healthy kit: the run HK

At each time `t < 18`, `v0` ticks, then `v1`, then every released object is delivered to the
other node at `t`, in release order; right after an envelope reaches a node, an unsigned
observation of it is delivered there too (the sample of §2.3 of the M3 plan). `esH` is the event
list this produces, and `simOk_H` checks, in the kernel, that the symbolic machine handles every
event of it. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- The other node. -/
def other (v : VH) : VH := if v = 0 then 1 else 0

/-- The injected sample of an envelope. -/
def obsOf (o : PH.Object) : List PH.Object := match o.msg with
  | .data (.ac (.envelope e)) =>
    [⟨.none, .data (.ac (.observation ⟨e.slot, e.root, e.payload⟩)), []⟩]
  | _ => []

/-- Deliveries at `t`, in queue order, with fuel. -/
noncomputable def bfs (t : Time) : Nat → Wd → List (VH × PH.Object) → Wd × List Ev
  | 0, w, _ => (w, [])
  | _ + 1, w, [] => (w, [])
  | n + 1, w, (v, o) :: q =>
    let r := stepE w (.deliver v o t)
    let s := bfs t n r.1 ((obsOf o).map (fun o' => (v, o')) ++ q ++ r.2.map fun o' => (other v, o'))
    (s.1, .deliver v o t :: s.2)

/-- The events at `t`. -/
noncomputable def genT (w : Wd) (t : Time) : Wd × List Ev :=
  let a := stepE w (.tick 0 t)
  let b := stepE a.1 (.tick 1 t)
  let s := bfs t 80 b.1 (a.2.map (fun o => ((1 : VH), o)) ++ b.2.map (fun o => ((0 : VH), o)))
  (s.1, .tick 0 t :: .tick 1 t :: s.2)

/-- The events at the times `ts`, in order. -/
noncomputable def gen (w : Wd) : List Time → Wd × List Ev
  | [] => (w, [])
  | t :: ts => let a := genT w t; let b := gen a.1 ts; (b.1, a.2 ++ b.2)

/-- The events of HK. -/
noncomputable def esH : List Ev := (gen w0 ((List.range 19).map Int.ofNat)).2

/-- Whether an event is a restart. -/
def isRestart : Ev → Bool
  | .restart _ _ => true
  | _ => false

instance (e f : Ev) : Decidable (Event.keyLe e f) := by unfold Event.keyLe; infer_instance

/-- The schedule fields of validity, decidably. -/
def SchedOk (es : List Ev) : Prop :=
  es.Pairwise Event.keyLe ∧ es.Nodup ∧ (∀ e ∈ es, 0 ≤ e.time ∧ e.time ≤ 18) ∧
    (∀ e ∈ es, isRestart e = false) ∧
    ∀ v : VH, ∀ n ∈ List.range 19, Event.tick v (n : Time) ∈ es

noncomputable instance (es : List Ev) : Decidable (SchedOk es) := by
  unfold SchedOk; infer_instance

/-- Every release reaches the other node at its time. -/
def DelivAll (R : Rel) (es : List Ev) : Prop :=
  ∀ x ∈ R, Event.deliver (other x.1) x.2.2 x.2.1 ∈ es

noncomputable instance (R : Rel) (es : List Ev) : Decidable (DelivAll R es) := by
  unfold DelivAll; infer_instance

/-- Everything the kit decides about HK. Kernel check: about 17 GB peak memory on the box
(the reason the kit lives outside the default build). -/
def HKOk : Prop :=
  SimOk w0 esH ∧ ChkDel w0 [] esH ∧ ItemsOk (relOf w0 esH) ∧ SchedOk esH ∧
    DelivAll (relOf w0 esH) esH

noncomputable instance : Decidable HKOk := by unfold HKOk; infer_instance

end Consensus.EpbsGoldilocks.Healthy

end

module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.Valid

@[expose] public section

/-! # Healthy kit: the run HK

At each time `t ≤ hz`, `v0` ticks, then `v1`, then every released object is delivered to the
other node at `t`, in release order; right after an envelope reaches a node, an unsigned
observation of it is delivered there too (the sample of §2.3 of the M3 plan). `esOf hz` is the
event list this produces up to the horizon `hz`, and `HKOkOf hz` what the kit decides, in the
kernel, about it. HK is the run to `18` (`esH`, `HKOk`). -/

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
  let s := bfs t 160 b.1 (a.2.map (fun o => ((1 : VH), o)) ++ b.2.map (fun o => ((0 : VH), o)))
  (s.1, .tick 0 t :: .tick 1 t :: s.2)

/-- The events at the times `ts`, in order. -/
noncomputable def gen (w : Wd) : List Time → Wd × List Ev
  | [] => (w, [])
  | t :: ts => let a := genT w t; let b := gen a.1 ts; (b.1, a.2 ++ b.2)

/-- The events of the run to the horizon `hz`. -/
noncomputable def esOf (hz : Nat) : List Ev := (gen w0 ((List.range (hz + 1)).map Int.ofNat)).2

/-- The events of HK. -/
noncomputable abbrev esH : List Ev := esOf 18

/-- Whether an event is a restart. -/
def isRestart : Ev → Bool
  | .restart _ _ => true
  | _ => false

instance (e f : Ev) : Decidable (Event.keyLe e f) := by unfold Event.keyLe; infer_instance

/-- The schedule fields of validity at the horizon `hz`, decidably. -/
def SchedOk (hz : Nat) (es : List Ev) : Prop :=
  es.Pairwise Event.keyLe ∧ es.Nodup ∧ (∀ e ∈ es, 0 ≤ e.time ∧ e.time ≤ hz) ∧
    (∀ e ∈ es, isRestart e = false) ∧
    ∀ v : VH, ∀ n ∈ List.range (hz + 1), Event.tick v (n : Time) ∈ es

noncomputable instance (hz : Nat) (es : List Ev) : Decidable (SchedOk hz es) := by
  unfold SchedOk; infer_instance

/-- Every release reaches the other node at its time. -/
def DelivAll (R : Rel) (es : List Ev) : Prop :=
  ∀ x ∈ R, Event.deliver (other x.1) x.2.2 x.2.1 ∈ es

noncomputable instance (R : Rel) (es : List Ev) : Decidable (DelivAll R es) := by
  unfold DelivAll; infer_instance

/-- Everything the kit decides about the run to the horizon `hz`. -/
def HKOkOf (hz : Nat) : Prop :=
  SimOk w0 (esOf hz) ∧ ChkDel w0 [] (esOf hz) ∧ ItemsOk (relOf w0 (esOf hz)) ∧
    SchedOk hz (esOf hz) ∧ DelivAll (relOf w0 (esOf hz)) (esOf hz)

noncomputable instance (hz : Nat) : Decidable (HKOkOf hz) := by unfold HKOkOf; infer_instance

/-- Everything the kit decides about HK. Kernel check: about 10 GB peak memory on the box
(the reason the kit lives outside the default build). -/
abbrev HKOk : Prop := HKOkOf 18

end Consensus.EpbsGoldilocks.Healthy

end

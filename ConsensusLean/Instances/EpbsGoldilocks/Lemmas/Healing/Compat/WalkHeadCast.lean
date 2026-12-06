module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # Honest HEAD targets are presented walk heads

`tryHead` (Spec/AC.lean) emits `present x`, where `x` is the walk head `H` when every FULL edge
below `H` is sampled before the slot's deadline, and otherwise the deepest such ancestor (or the
floor). `HonestHeadPresented` states that the fallback never fires: for every honest emitted HEAD
there is a state `A` on which `tryHead` emits the ballot, whose walk head `H` is ready in that
sense, and the ballot targets `present H`. `HonestHeadWalkHead` adds, for casts in a
fixed-viability window, that `H`'s beacon is a viable head of the cast frame or has a viable
current-slot child. Both assume a run healthy from `g`, with `g` before the cast's previous slot
(the deadline cast is then the tick's, `deadline_cast_is_tick`). Both are named inputs here. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}

/-- **Honest HEAD targets are presented walk heads.** For every tally of an honest node that
emitted a HEAD ballot `a`, some state `A` on which `tryHead` emits `a` in the cast frame has every
FULL edge below its walk head `H` sampled before the deadline (so `tryHead` does not fall back),
and `a.target = present H`. -/
def HonestHeadPresented (r : (epbsSystem ep V).Run) (g : Time) : Prop :=
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
    g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time)

theorem honestHeadPresented_iff {r : (epbsSystem ep V).Run} {g : Time} :
    HonestHeadPresented r g ↔
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some a → r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
        let H := (AC.walk sp A q.frame q.time false).2.1
        (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
          ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
        a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) := Iff.rfl

/-- **Honest HEAD targets are presented walk heads at a viable head, for casts selected by `P`**
(`P y j`: the cast of `y` in event `j` lies in a window where FG viability is fixed, adv6 §49).
As `HonestHeadPresented`, and in addition `H`'s beacon is a viable head of the cast frame, or it
has a current-slot child that is (the fresh-FULL gate case: a FULL child whose envelope came
after the freeze stops the walk at its PENDING parent, adv6 §50). -/
def HonestHeadWalkHead (r : (epbsSystem ep V).Run) (g : Time) (P : V → Nat → Prop) : Prop :=
  (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
  ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
    P y j → q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
    r.2.point.HonestAt y q.time →
    g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
    let sp := Family.params (Reads.atCut r y j)
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) ∧
      (AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
          C.slot = sp.slot q.time)

theorem honestHeadWalkHead_iff {r : (epbsSystem ep V).Run} {g : Time} {P : V → Nat → Prop} :
    HonestHeadWalkHead r g P ↔
    (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (a : HeadVote (Fintype.card V)),
      P y j → q ∈ Reads.talliesAt r y j → q.emittedHead = some a →
      r.2.point.HonestAt y q.time →
      g ≤ 4 * r.1.ΔAC * (a.slot - 1 : Nat) → 0 < a.slot →
      let sp := Family.params (Reads.atCut r y j)
      ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
        let H := (AC.walk sp A q.frame q.time false).2.1
        (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
          ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
            (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
        a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) ∧
        (AC.beacon sp q.frame H ∈ q.frame.viableHeads ∨
          ∃ C ∈ q.frame.viableHeads, C.parent = some (AC.beacon sp q.frame H).root ∧
            C.slot = sp.slot q.time) := Iff.rfl


namespace AC

open Classical in
/-- **A `tryHead` ballot targets the presented walk head when the head is ready.** If `tryHead`
emits `v`, and the cast is before the deadline or every FULL edge below the walk head `H` is
sampled before the deadline, then `H` is so sampled and `v.target = present H`. -/
theorem tryHead_target_walkHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {e : Em sp} {v : HeadVote sp.n}
    (he : e ∈ (tryHead sp A Φ t self).2) (hv : e.msg = .head v)
    (readyOrEarly : t < sp.ts (sp.slot t) + sp.Δ ∨
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ (walk sp A Φ t false).2.1 →
        ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) :
    (∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ (walk sp A Φ t false).2.1 →
        ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
          (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) ∧
      v.target = present (walk sp A Φ t false).2.1
        ((beacon sp Φ (walk sp A Φ t false).2.1).slot == sp.slot t) := by
  unfold tryHead at he
  dsimp only at he
  split at he
  · simp at he
  generalize hw : walk sp A Φ t false = w at he readyOrEarly ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at he readyOrEarly ⊢
  split at he
  · simp at he
  rename_i hgate
  split at he
  · simp at he
  let ready := fun x => ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ x →
    ReadyPayload B A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id
  have hH : ready H := by
    rcases readyOrEarly with hearly | h
    · by_contra hn
      exact hgate ⟨hearly, Or.inr (Or.inr hn)⟩
    · exact h
  refine ⟨hH, ?_⟩
  obtain rfl := List.mem_singleton.mp he
  have h := congrArg Ballot.target (Message.head.inj hv).symm
  rw [h, ite_eq_left hH]

end AC


variable {r : (epbsSystem ep V).Run}

/-- **A cast before its slot's deadline targets the presented walk head**: `tryHead`'s guard
requires the walk head to be ready. -/
theorem honestHead_presented_early (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} {a : HeadVote (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r y j) (hqa : q.emittedHead = some a) :
    let sp := Family.params (Reads.atCut r y j)
    q.time < sp.ts (sp.slot q.time) + sp.Δ →
    ∃ A, (∃ self em, em ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ em.msg = .head a) ∧
      let H := (AC.walk sp A q.frame q.time false).2.1
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ H →
        ReadyPayload C A.holds (fun E => ∃ u < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, u) ∈ A.observations) id) ∧
      a.target = AC.present H ((AC.beacon sp q.frame H).slot == sp.slot q.time) := by
  intro sp hlt
  obtain ⟨A, -, -, -, -, -, -, -, -, -, -, -, ⟨self, em, hem, hm⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq hqa
  exact ⟨A, ⟨self, em, hem, hm⟩, AC.tryHead_target_walkHead hem hm (Or.inl hlt)⟩

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLeanWitness.EpbsGoldilocks.Healthy.G1b

@[expose] public section

/-! # Healthy kit: the G3 run

B1 (`v0`'s proposal at `4`) is paid by `C2` (`v1`'s proposal at `8`). The decided facts: events
after `cutH 5` are at times from `6`; every HEAD vote for B1 carried by an object released
up to time `5` is backed in `v1`'s seen log before its tick at `8`; `v0` holds both exact HEAD
signers of B1 at `5`; B1's bid is within the builder's collateral; and `C2` is on `v0`'s
confirmed chain at `12` and, with B1, on `v1`'s chain right after proposing it. -/

namespace Consensus.EpbsGoldilocks.Healthy

open Goldilocks Model

/-- Every part of `o` passes `p`, by structural recursion (`anyPart`). -/
def allPartB (p : PH.Object → Bool) (o : PH.Object) : Bool := !anyPart (fun q : Obj => !p q) o

theorem allPart_of {p : PH.Object → Bool} {o : PH.Object} (h : allPartB p o = true) :
    ∀ q ∈ o.parts, p q = true := fun q hq => by
  cases hp : p q
  · have := (anyPart_iff (fun q : Obj => !p q) o).2 ⟨q, hq, by rw [hp]; rfl⟩
    unfold allPartB at h
    rw [this] at h; cases h
  · rfl

/-- Every part of every object released by the events of the list, from the world before each,
passes `p`. -/
def AllParts (p : PH.Object → Bool) : Wd → List Ev → Prop
  | _, [] => True
  | w, e :: es => (∀ o ∈ (stepE w e).2, allPartB p o = true) ∧
      AllParts p (stepE w e).1 es

noncomputable instance decAllParts (p : PH.Object → Bool) :
    ∀ (w : Wd) (es : List Ev), Decidable (AllParts p w es)
  | _, [] => isTrue trivial
  | w, e :: es => by
    unfold AllParts
    haveI := decAllParts p (stepE w e).1 es
    infer_instance

theorem allParts_at {p : PH.Object → Bool} :
    ∀ (es : List Ev) (w : Wd) {i : Nat} {e : Ev}, AllParts p w es → es[i]? = some e →
      ∀ o ∈ (stepE (simW w (es.take i)) e).2, ∀ q ∈ o.parts, p q = true
  | [], _, _, _, _, he => by cases he
  | e' :: es, w, 0, e, h, he => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he
    subst he; unfold AllParts at h; exact fun o ho => allPart_of (h.1 o ho)
  | e' :: es, w, i + 1, e, h, he => by
    unfold AllParts at h; exact allParts_at es (stepE w e').1 h.2 he

-- Concrete `AllParts` terms must not be unfolded by the elaborator: that evaluates the run.
attribute [irreducible] AllParts

/-- A part that is a HEAD vote of slot 1 for `B` is backed in `seen`. -/
def headQ (B : Blk) (seen : List Obj) (q : PH.Object) : Bool :=
  (headOf q).all fun a => decide (a.slot = 1 → a.target.root = B.root → backedC seen (.head a))

/-- Every event after `cutH 5` is at a time from `6`. -/
def LateOk : Prop := ∀ e ∈ esH.drop (cutH 5), (6 : Time) ≤ e.time

noncomputable instance : Decidable LateOk := by unfold LateOk; infer_instance

/-- What G3 reads of `C2`, given B1. -/
def G3C (x y : Wire.Item N × Fin N × Nat) : Prop :=
  beaconOf x ∈ (W8' v1).S.cc.drop (W8' v1).S.fi ∧ beaconOf y ∈ (W8' v1).S.cc.drop (W8' v1).S.fi ∧
    ∃ p ∈ chainC (worldH 12 v0).S, p.1 = beaconOf y

noncomputable instance (x y : Wire.Item N × Fin N × Nat) : Decidable (G3C x y) := by
  unfold G3C; infer_instance

/-- What G3 reads of B1. -/
def G3B (x : Wire.Item N × Fin N × Nat) : Prop :=
  (beaconOf x).acPayload.bid.value ≤ epH.collateral (beaconOf x).acPayload.bid.builder.val ∧
  heldC (worldH 5 v0).S (beaconOf x).slot (beaconOf x) k0 ∧
  heldC (worldH 5 v0).S (beaconOf x).slot (beaconOf x) k1 ∧
  AllParts (headQ (beaconOf x) (W8 v1).S.seen) w0 (esH.take (cutH 5)) ∧
  ∀ o ∈ (stepE W8 (.tick v1 8)).2, (itemData o).all (fun y => decide (nextB y = true → G3C x y))
    = true

noncomputable instance (x : Wire.Item N × Fin N × Nat) : Decidable (G3B x) := by
  unfold G3B; infer_instance

/-- The decided facts of the G3 bundle. -/
def G3Facts : Prop :=
  LateOk ∧ ∀ o ∈ (stepE (worldH 3) (.tick v0 4)).2,
    (itemData o).all (fun x => decide (x.2.2 = 1 → G3B x)) = true

noncomputable instance : Decidable G3Facts := by unfold G3Facts; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- One kernel evaluation of HK to `12`.
theorem g3Facts : G3Facts := by decide +kernel

end Consensus.EpbsGoldilocks.Healthy

end

module
public import ConsensusLean.Dynamic.Spec.Binding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Light witness logs under canonical membership

Genesis membership is one unit per key slot, a deposit adds to its owner and an exit zeroes it.
A log is *light* at slot `z` (`LightAt`) when every request entry of it is a non-request or a
deposit by an owner other than `z`. Every applied set of a light log keeps `z` at its genesis
unit and every slot at one or more (`membersOn_light`), so with five or more slots `z` stays
below a third of every such table (`below_light`). The witnesses submit either the ownerless
transaction `0` (`decode_zero`) or a deposit of `1` by an honest slot (`depositTx`,
`decode_depositTx`). -/

namespace Consensus.Goldilocks.Dynasty.Realizable
open Consensus

/-- A deposit of amount `1` by key slot `q`, at nonce `0`. -/
def depositTx {n : Nat} (q : Fin n) : Tx := Nat.pair (q.val + 1) (Nat.pair 2 0)

theorem decode_depositTx {n : Nat} (q : Fin n) :
    Valset.Request.decode n (depositTx q) = some ⟨q, .deposit 1, 0⟩ := by
  have h : 0 < q.val + 1 ∧ q.val + 1 - 1 < n := ⟨by omega, by omega⟩
  simp only [Valset.Request.decode, depositTx, Nat.unpair_pair, h, and_self, ↓reduceDIte]
  rfl

/-- The transaction `0` is ownerless, so it is not a request. -/
theorem decode_zero (n : Nat) : Valset.Request.decode n 0 = none := by
  have h : Nat.unpair 0 = (0, 0) := Nat.unpair_zero
  unfold Valset.Request.decode
  rw [h]
  rfl

/-- Every request entry of `L` is a non-request or a deposit by an owner other than `z`. -/
def LightAt {n : Nat} (z : Fin n) (L : Valset.CommittedLog) : Prop :=
  ∀ x t, Valset.Entry.request x t ∈ L → ∀ q, Valset.Request.decode n x = some q →
    q.owner ≠ z ∧ ∃ a, q.kind = .deposit a

theorem lightAt_iff {n : Nat} (z : Fin n) (L : Valset.CommittedLog) :
    LightAt z L ↔ ∀ x t, Valset.Entry.request x t ∈ L → ∀ q,
      Valset.Request.decode n x = some q → q.owner ≠ z ∧ ∃ a, q.kind = .deposit a := Iff.rfl

/-- A log whose requests are all one transaction, which is not a request or a deposit by an
owner other than `z`, is light at `z`. -/
theorem lightAt_of_tx {n : Nat} {z : Fin n} {L : Valset.CommittedLog} {x : Tx}
    (hL : ∀ y t, Valset.Entry.request y t ∈ L → y = x)
    (hx : ∀ q, Valset.Request.decode n x = some q → q.owner ≠ z ∧ ∃ a, q.kind = .deposit a) :
    LightAt z L := fun y t hm q hq => hx q (hL y t hm ▸ hq)

/-- The membership invariant of a light log: `z` at one and every slot at one or more. -/
private def Unitlike {n : Nat} (z : Fin n) (s : Valset.MemberState n) : Prop :=
  s.1 z = 1 ∧ ∀ v, 1 ≤ s.1 v

private theorem unitlike_step {n : Nat} {z : Fin n} {L : Valset.CommittedLog} (hL : LightAt z L)
    {e : Valset.Entry} (he : e ∈ L) {s : Valset.MemberState n} (hs : Unitlike z s) :
    Unitlike z (Valset.memberStep s e) := by
  cases e with
  | handoff _ _ => exact hs
  | request x t =>
    change Unitlike z (match Valset.Request.decode n x with
      | some q => Valset.applyRequest s q
      | none => s)
    split
    · next q hq =>
      obtain ⟨hqz, a, ha⟩ := hL x t he q hq
      unfold Valset.applyRequest
      split
      · exact hs
      · refine ⟨?_, fun v => ?_⟩
        · change Function.update s.1 q.owner _ z = 1
          rw [Function.update_of_ne hqz.symm]
          exact hs.1
        · change 1 ≤ Function.update s.1 q.owner _ v
          by_cases hv : v = q.owner
          · subst hv
            rw [Function.update_self, ha]
            exact (hs.2 _).trans (Nat.le_add_right _ _)
          · rw [Function.update_of_ne hv]
            exact hs.2 v
    · exact hs

private theorem unitlike_fold {n : Nat} {z : Fin n} {L : Valset.CommittedLog} (hL : LightAt z L)
    (A : Finset Nat) (l : List (Valset.Entry × Nat)) (hl : ∀ p ∈ l, p.1 ∈ L)
    (s : Valset.MemberState n) (hs : Unitlike z s) :
    Unitlike z (l.foldl (fun s (p : Valset.Entry × Nat) =>
      if p.2 ∈ A then Valset.memberStep s p.1 else s) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons p l ih =>
    rw [List.foldl_cons]
    refine ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ ?_
    split
    · exact unitlike_step hL (hl p List.mem_cons_self) hs
    · exact hs

/-- **Membership of a light log.** Every applied set keeps `z` at its genesis unit and every
slot at one or more. -/
theorem membersOn_light {n : Nat} {z : Fin n} {L : Valset.CommittedLog} (hL : LightAt z L)
    (A : Finset Nat) :
    (Valset.membersOn L A : Weight (Fin n)) z = 1 ∧
      ∀ v, 1 ≤ (Valset.membersOn L A : Weight (Fin n)) v := by
  refine unitlike_fold hL A L.zipIdx (fun p hp => ?_) (Valset.genesis n, []) ⟨rfl, fun _ => le_rfl⟩
  obtain ⟨e, i⟩ := p
  exact List.mem_zipIdx' hp |>.2 ▸ List.getElem_mem _

variable {V : Type} [Fintype V]

/-- **A light table stays below a third at `z`**: with five or more slots, the pulled membership
of a light log charges every fault set inside `{e z}` less than a third of its total. -/
theorem below_light (e : Valset.Slot V ≃ V) (hn : 5 ≤ Fintype.card V) {z : Valset.Slot V}
    {L : Valset.CommittedLog} (hL : LightAt z L) (A : Finset Nat) {F : Finset V}
    (hF : F ⊆ {e z}) :
    Valset.Below (Valset.pull e (Valset.membersOn L A)) F (1 / 3) ∧
      Valset.Below (Valset.pull e (Valset.membersOn L A)) F (2 / 3) := by
  obtain ⟨hz, hone⟩ := membersOn_light hL A
  set w : Weight (Valset.Slot V) := Valset.membersOn L A
  have htot : total (Valset.pull e w) = total w := by
    unfold total mass Valset.pull
    exact Equiv.sum_comp e.symm (fun i => w i)
  have hge : Fintype.card V ≤ total w := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Valset.Slot V)))
      (f := fun _ => 1) (g := w) (fun v _ => hone v)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      total, mass] using h
  have hmass : mass (Valset.pull e w) F ≤ 1 := by
    calc mass (Valset.pull e w) F ≤ mass (Valset.pull e w) {e z} :=
          Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => Nat.zero_le _)
      _ = 1 := by
          simp only [mass, Finset.sum_singleton, Valset.pull, Equiv.symm_apply_apply, hz]
  have hm : (mass (Valset.pull e w) F : ℚ) ≤ 1 := by exact_mod_cast hmass
  have ht : (5 : ℚ) ≤ total (Valset.pull e w) := by
    rw [htot]; exact_mod_cast hn.trans hge
  have hpos : 0 < total (Valset.pull e w) := by
    have : (0 : ℚ) < total (Valset.pull e w) := by linarith
    exact_mod_cast this
  exact ⟨⟨hpos, by linarith⟩, ⟨hpos, by linarith⟩⟩

end Consensus.Goldilocks.Dynasty.Realizable

end

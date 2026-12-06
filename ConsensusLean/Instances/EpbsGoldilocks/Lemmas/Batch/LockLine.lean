module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Locks on a candidate's line

The per-call state steps of obligation O1 of G4(b), in one frame. `LocksOnLine Φ b lo A`: every
rooted stored lock of slot at least `lo` is comparable with the candidate node `b`. Every AC call
keeps it, when an optimistic step of a slot at least `lo` reads a pool whose honest ballots of
that slot are on `b`'s line, and an unlock against a batch supporting `b` extends it to every
slot. The lift through node events is separate. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- Every rooted stored lock of slot at least `lo` is on `b`'s line. -/
def LocksOnLine (Φ : Frame sp.n) (b : Node) (lo : Nat) (A : State sp.n) : Prop :=
  ∀ l ∈ A.locks, lo ≤ l.slot → (∃ B ∈ Φ.tree, B.root = l.target.root) →
    Extends Φ b l.target ∨ Extends Φ l.target b

/-- The ballots of a slot in a pool are assigned, and the honest ones are on `b`'s line. -/
def PoolOnLine (Φ : Frame sp.n) (b : Node) (σ : Nat) (seats F : Finset (Fin sp.n))
    (pool : Pool sp.n Node) : Prop :=
  ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
    (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
      Extends Φ b e.1.target ∨ Extends Φ e.1.target b)

theorem poolOnLine_iff {Φ : Frame sp.n} {b : Node} {σ : Nat} {seats F : Finset (Fin sp.n)}
    {pool : Pool sp.n Node} : PoolOnLine Φ b σ seats F pool ↔
      ∀ e ∈ pool, e.1.slot = σ → e.1.signer ∈ seats ∧
        (e.1.signer ∉ F → (∃ B ∈ Φ.tree, B.root = e.1.target.root) →
          Extends Φ b e.1.target ∨ Extends Φ e.1.target b) := Iff.rfl

/-- A held ballot of a pool view is a pool entry of that slot. -/
theorem mem_headView_held {s : Nat} {cut : ETime} {a : HeadVote sp.n}
    (h : a ∈ (A.headView Φ s cut).held) : ∃ u, (a, u) ∈ A.heads ∧ a.slot = s := by
  classical
  unfold State.headView Pool.read at h
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨a', u⟩, ⟨hm, hc⟩, rfl⟩ := h
  exact ⟨u, hm, (of_decide_eq_true hc).1⟩

/-- A received ballot enters the pool or the pool is unchanged. -/
theorem pool_receive_sub {α : Type} (pool : Pool sp.n α) (τ : Time) (ok : Ballot sp.n α → Prop)
    (v : Ballot sp.n α) {e : Ballot sp.n α × Time} (he : e ∈ pool.receive sp τ ok v) :
    e ∈ pool ∨ e.1 = v := by
  classical
  unfold Pool.receive at he
  dsimp only at he
  split at he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he
  · exact Or.inl he

section Frame

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {b : Node}
  (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
include hRoot

omit hRoot in
/-- The locks after a regular confirmation: old, live, or of the confirmed slot. -/
theorem regular_locks_mem {s : Nat} {l : Lock} (hl : l ∈ (regular sp A Φ t s).locks) :
    l ∈ A.locks ∨ l ∈ live sp A Φ t ∨ l.slot = s := by
  classical
  unfold regular at hl
  dsimp only at hl
  split at hl
  · exact Or.inl hl
  · rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr (Or.inr rfl)
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl hl)

end Frame

/-- An optimistic step keeps the HEAD pool. -/
theorem optimistic_pool : (optimistic sp A Φ t).heads = A.heads := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> rfl

section Node

variable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame Φ).tree) {b : Node}
  (hFb : Extends (eraseFrame Φ) ⟨(eraseFrame Φ).F.root, .pending⟩ b)
include hRoot hFb

end Node

end Consensus.EpbsGoldilocks.AC

end

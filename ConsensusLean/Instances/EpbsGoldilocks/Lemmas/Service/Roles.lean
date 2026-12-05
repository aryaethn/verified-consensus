module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # The AC's role flags never change

`mayHead` and `mayPtc` are set at initialisation from the node's role selection and no AC call
changes them (`step_roles`), so an emitted HEAD or PTC ballot is in a role that selects the
node. -/

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable (sp : ACParams)

/-- Same role flags. -/
def SameRoles {n : Nat} (A B : State n) : Prop := B.mayHead = A.mayHead ∧ B.mayPtc = A.mayPtc

theorem sameRoles_iff {n : Nat} (A B : State n) :
    SameRoles A B ↔ B.mayHead = A.mayHead ∧ B.mayPtc = A.mayPtc := Iff.rfl

theorem SameRoles.rfl' {n : Nat} {A B : State n} (hh : B.mayHead = A.mayHead)
    (hp : B.mayPtc = A.mayPtc) : SameRoles A B := ⟨hh, hp⟩

theorem SameRoles.trans {n : Nat} {A B C : State n} (h₁ : SameRoles A B) (h₂ : SameRoles B C) :
    SameRoles A C := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem SameRoles.refl {n : Nat} (A : State n) : SameRoles A A := ⟨rfl, rfl⟩

theorem receive_roles (A : State sp.n) (t : Time) (m : Message sp.n) :
    SameRoles A (receive sp A t m) := by
  unfold receive
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem record_roles (A : State sp.n) (Φ : Frame sp.n) (x : Node) :
    SameRoles A (record sp A Φ x) := by
  unfold record
  split <;> exact ⟨rfl, rfl⟩

theorem unlock_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) (V) (b) :
    SameRoles A (unlock sp A Φ t V b) := ⟨rfl, rfl⟩

theorem optimistic_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SameRoles A (optimistic sp A Φ t) := by
  unfold optimistic
  dsimp only
  split <;> split <;> first
    | exact ⟨rfl, rfl⟩
    | exact record_roles sp _ Φ _

theorem walk_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) (proposer atPtc : Bool) :
    SameRoles A (walk sp A Φ t proposer atPtc).1 := ⟨rfl, rfl⟩

theorem regular_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    SameRoles A (regular sp A Φ t s) := by
  simp only [regular]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · refine SameRoles.trans ?_ (record_roles sp _ Φ _)
      exact ⟨rfl, rfl⟩

theorem tryHead_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    SameRoles A (tryHead sp A Φ t self).1 := by
  unfold tryHead
  dsimp only
  split
  · exact .refl A
  split
  · exact .refl A
  split
  · exact ⟨rfl, rfl⟩
  · refine SameRoles.trans ?_ ((receive_roles sp _ t _).trans (optimistic_roles sp _ Φ t))
    exact ⟨rfl, rfl⟩

theorem tick_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    SameRoles A (tick sp A Φ t self).1 := by
  unfold tick
  dsimp only
  split
  · exact .refl A
  split
  · exact tryHead_roles sp A Φ t self
  split
  · have hU : SameRoles A (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) := by
      split
      · exact .refl A
      · exact regular_roles sp A Φ t _
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · refine hU.trans (SameRoles.trans ?_ ((receive_roles sp _ t _).trans ⟨rfl, rfl⟩))
      exact ⟨rfl, rfl⟩
    · exact hU
  · exact .refl A

theorem proposal_roles (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SameRoles A (proposal sp A Φ t).1 := by
  unfold proposal
  split <;> exact ⟨rfl, rfl⟩

/-- No AC call changes the role flags. -/
theorem step_roles (self : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) : SameRoles A ((epbsAC sp).step self A Φ t c).1 := by
  classical
  have he : SameRoles A (eraseState A) := ⟨rfl, rfl⟩
  cases c with
  | tick => exact he.trans (tick_roles sp (eraseState A) (eraseFrame Φ) t self)
  | proposal => exact he.trans (proposal_roles sp (eraseState A) (eraseFrame Φ) t)
  | toFG => exact ⟨rfl, rfl⟩
  | message m =>
    exact he.trans ((receive_roles sp (eraseState A) t m).trans
      ((optimistic_roles sp _ (eraseFrame Φ) t).trans (tryHead_roles sp _ (eraseFrame Φ) t self)))
  | block B =>
    refine he.trans (SameRoles.trans (B := if ∃ C u, (C,u) ∈ (eraseState A).blocks ∧
      C.root = (eraseBlock B).root then eraseState A else {eraseState A with blocks :=
      (eraseBlock B, t) :: (eraseState A).blocks}) ?_
      ((optimistic_roles sp _ (eraseFrame Φ) t).trans (tryHead_roles sp _ (eraseFrame Φ) t self)))
    split <;> exact ⟨rfl, rfl⟩
  | restart => exact ⟨rfl, rfl⟩

end AC

end Consensus.EpbsGoldilocks

end

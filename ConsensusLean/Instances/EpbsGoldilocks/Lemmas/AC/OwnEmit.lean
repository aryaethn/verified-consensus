module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

/-! # What the AC emits, and the voting permissions it keeps

Every AC call keeps the node's HEAD and PTC permissions (`mayHead`, `mayPtc`), and emits only
HEAD or PTC ballots of the clock's slot that its permissions allow (`step_emits`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- The permissions of an AC state. -/
def SameMay (A U : State sp.n) : Prop := U.mayHead = A.mayHead ∧ U.mayPtc = A.mayPtc

theorem sameMay_iff {A U : State sp.n} :
    SameMay A U ↔ U.mayHead = A.mayHead ∧ U.mayPtc = A.mayPtc := Iff.rfl

theorem SameMay.trans {A B U : State sp.n} (h1 : SameMay A B) (h2 : SameMay B U) :
    SameMay A U := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem SameMay.refl (A : State sp.n) : SameMay A A := ⟨rfl, rfl⟩

theorem receive_sameMay (A : State sp.n) (t : Time) (m : Message sp.n) :
    SameMay A (AC.receive sp A t m) := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem optimistic_sameMay (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SameMay A (AC.optimistic sp A Φ t) := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> exact ⟨rfl, rfl⟩

theorem tryHead_sameMay (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    SameMay A (AC.tryHead sp A Φ t k).1 := by
  unfold AC.tryHead
  dsimp -zeta only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : SameMay A U := by
    rw [← show (AC.walk sp A Φ t false).1 = U by rw [hw]]
    exact ⟨rfl, rfl⟩
  extract_lets
  split
  · exact SameMay.refl A
  split
  · exact SameMay.refl A
  split
  · exact ⟨hU.1, hU.2⟩
  exact ⟨(optimistic_sameMay _ _ _).1.trans ((receive_sameMay _ _ _).1.trans hU.1),
    (optimistic_sameMay _ _ _).2.trans ((receive_sameMay _ _ _).2.trans hU.2)⟩

/-- `tryHead` emits only a HEAD ballot of the clock's slot that the node may cast. -/
theorem tryHead_emits' (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t k).2, ∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧
      A.mayHead a.slot = true := by
  classical
  intro e he
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rename_i hmay
  rw [List.mem_singleton] at he
  subst he
  exact ⟨_, rfl, rfl, by simpa using hmay⟩

theorem regular_sameMay (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    SameMay A (AC.regular sp A Φ t s) := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact SameMay.refl A
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl, rfl⟩

theorem tick_sameMay_emits (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    SameMay A (AC.tick sp A Φ t k).1 ∧ ∀ e ∈ (AC.tick sp A Φ t k).2,
      (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
      (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true) := by
  classical
  have hreg : SameMay A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) := by
    split
    · exact SameMay.refl A
    · exact regular_sameMay _ _ _ _
  unfold AC.tick
  dsimp only
  split
  · exact ⟨SameMay.refl A, fun e he => by cases he⟩
  split
  · exact ⟨tryHead_sameMay A Φ t k, fun e he => Or.inl (tryHead_emits' A Φ t k e he)⟩
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hreg
    split
    · rename_i hc
      refine ⟨hreg.trans ((show SameMay U {U with tallies := _} from ⟨rfl, rfl⟩).trans
        (show SameMay _ ({AC.receive sp _ t _ with sampledSlot := sp.slot t} : State sp.n) from
          ⟨(receive_sameMay _ _ _).1, (receive_sameMay _ _ _).2⟩)), fun e he => ?_⟩
      obtain rfl := List.mem_singleton.mp he
      refine Or.inr ⟨_, rfl, rfl, ?_⟩
      rw [← hreg.2]
      exact hc.1
    · exact ⟨hreg, fun e he => by cases he⟩
  · exact ⟨SameMay.refl A, fun e he => by cases he⟩

/-- **Every AC call but a restart** keeps the permissions and emits only HEAD or PTC ballots of
the clock's slot that the permissions allow. -/
theorem step_emits (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) (hc : c ≠ .restart) :
    SameMay A ((epbsAC sp).step self A Ψ t c).1 ∧ ∀ e ∈ ((epbsAC sp).step self A Ψ t c).2,
      (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
      (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true) := by
  classical
  have hE : SameMay A (eraseState A) := ⟨rfl, rfl⟩
  have head : ∀ U : State sp.n, SameMay A U →
      SameMay A (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 ∧
      ∀ e ∈ (AC.tryHead sp (AC.optimistic sp U (eraseFrame Ψ) t) (eraseFrame Ψ) t self).2,
        (∃ a, e.msg = .head a ∧ a.slot = sp.slot t ∧ A.mayHead a.slot = true) ∨
        (∃ b, e.msg = .ptc b ∧ b.slot = sp.slot t ∧ A.mayPtc b.slot = true) := by
    intro U hU
    have hO := hU.trans (optimistic_sameMay U (eraseFrame Ψ) t)
    refine ⟨hO.trans (tryHead_sameMay _ _ _ _), fun e he => Or.inl ?_⟩
    obtain ⟨a, h1, h2, h3⟩ := tryHead_emits' _ _ _ _ e he
    exact ⟨a, h1, h2, by rw [← hO.1]; exact h3⟩
  cases c with
  | tick =>
    obtain ⟨h1, h2⟩ := tick_sameMay_emits (eraseState A) (eraseFrame Ψ) t self
    exact ⟨hE.trans h1, h2⟩
  | proposal =>
    refine ⟨?_, fun e he => by cases he⟩
    change SameMay A (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | toFG => exact ⟨hE, fun e he => by cases he⟩
  | restart => exact absurd rfl hc
  | message m => exact head _ (hE.trans (receive_sameMay _ _ _))
  | block B => exact head _ (by split <;> exact ⟨rfl, rfl⟩)

end Consensus.EpbsGoldilocks.Family

end

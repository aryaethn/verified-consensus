module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family

public section

/-! # A newly held message is the call's message or an emission

An AC call newly holds a message (in its HEAD or PTC pool, its offers or its envelopes) only by
receiving it as the call's message or by receiving its own emission: the optimistic, regular,
walk, proposal and decision steps keep the pools, and a restart empties the ballot pools
(`step_newHeld`). At the node, the same holds for every AC cut of a handler, against the node's
AC state before and after the handler (`cuts_newHeld`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

namespace AC

variable (sp : ACParams)

/-- Two AC states with the same pools of networked messages. -/
def SamePools (A B : State sp.n) : Prop :=
  A.heads = B.heads ∧ A.ptc = B.ptc ∧ A.offers = B.offers ∧ A.envelopes = B.envelopes ∧
    A.observations = B.observations

theorem samePools_iff {A B : State sp.n} : SamePools sp A B ↔
    A.heads = B.heads ∧ A.ptc = B.ptc ∧ A.offers = B.offers ∧ A.envelopes = B.envelopes ∧
      A.observations = B.observations :=
  Iff.rfl

theorem holdsMsg_samePools {A B : State sp.n} (h : SamePools sp A B) (m : Message sp.n) :
    (epbsAC sp).holdsMsg A m ↔ (epbsAC sp).holdsMsg B m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases m <;> simp only [epbsAC, State.holds, h1, h2, h3, h4, h5]

theorem samePools_optimistic (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SamePools sp (optimistic sp A Φ t) A := by
  classical
  unfold optimistic
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    (unfold record; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem samePools_regular (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    SamePools sp (regular sp A Φ t s) A := by
  classical
  unfold regular
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [record]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem samePools_walk (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p q : Bool) :
    SamePools sp (walk sp A Φ t p q).1 A := by
  classical
  unfold walk unlock
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem samePools_proposal (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    SamePools sp (proposal sp A Φ t).1 A := by
  classical
  unfold proposal
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Receiving `m` newly holds only `m`. -/
theorem receive_newHeld (A : State sp.n) (t : Time) (m m' : Message sp.n)
    (hn : ¬ (epbsAC sp).holdsMsg A m') (hh : (epbsAC sp).holdsMsg (receive sp A t m) m') :
    m' = m := by
  classical
  have pool : ∀ {α : Type} (P : Pool sp.n α) (v w : Ballot sp.n α) (u : Time),
      (w, u) ∈ P.receive sp t (fun _ => True) v → (w, u) ∈ P ∨ w = v := by
    intro α P v w u h
    unfold Pool.receive at h
    dsimp only at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inr (Prod.mk.inj h).1
      · exact Or.inl h
    · exact Or.inl h
  cases m with
  | head v =>
    cases m' with
    | head w =>
      obtain ⟨u, hu⟩ := hh
      rcases pool _ v w u hu with h | h
      · exact (hn ⟨u, h⟩).elim
      · rw [h]
    | ptc w => exact (hn hh).elim
    | bid b => exact (hn hh).elim
    | envelope p => exact (hn hh).elim
    | observation o => exact (hn hh).elim
  | ptc v =>
    cases m' with
    | ptc w =>
      obtain ⟨u, hu⟩ := hh
      rcases pool _ v w u hu with h | h
      · exact (hn ⟨u, h⟩).elim
      · rw [h]
    | head w => exact (hn hh).elim
    | bid b => exact (hn hh).elim
    | envelope p => exact (hn hh).elim
    | observation o => exact (hn hh).elim
  | bid b =>
    simp only [receive] at hh
    split at hh
    · exact (hn hh).elim
    · cases m' with
      | bid b' =>
        rcases List.mem_append.mp hh with h | h
        · exact (hn h).elim
        · rw [List.mem_singleton.mp h]
      | head w => exact (hn hh).elim
      | ptc w => exact (hn hh).elim
      | envelope p => exact (hn hh).elim
      | observation o => exact (hn hh).elim
  | envelope p =>
    simp only [receive] at hh
    split at hh
    · exact (hn hh).elim
    · cases m' with
      | envelope p' =>
        obtain ⟨u, hu⟩ := hh
        rcases List.mem_cons.mp hu with h | h
        · rw [(Prod.mk.inj h).1]
        · exact (hn ⟨u, h⟩).elim
      | head w => exact (hn hh).elim
      | ptc w => exact (hn hh).elim
      | bid b => exact (hn hh).elim
      | observation o => exact (hn hh).elim
  | observation o =>
    simp only [receive] at hh
    split at hh
    · exact (hn hh).elim
    · cases m' with
      | observation o' =>
        obtain ⟨u, hu⟩ := hh
        rcases List.mem_cons.mp hu with h | h
        · rw [(Prod.mk.inj h).1]
        · exact (hn ⟨u, h⟩).elim
      | head w => exact (hn hh).elim
      | ptc w => exact (hn hh).elim
      | bid b => exact (hn hh).elim
      | envelope p => exact (hn hh).elim

/-- `tryHead` newly holds only its emission. -/
theorem tryHead_newHeld (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (m : Message sp.n) (hn : ¬ (epbsAC sp).holdsMsg A m)
    (hh : (epbsAC sp).holdsMsg (tryHead sp A Φ t k).1 m) :
    ∃ em ∈ (tryHead sp A Φ t k).2, em.msg = m := by
  classical
  unfold tryHead at hh ⊢
  dsimp only at hh ⊢
  split at hh
  · exact (hn hh).elim
  rename_i h1
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  rcases hW : walk sp A Φ t false with ⟨U, H, d⟩
  have hU : SamePools sp U A := by
    have := samePools_walk sp A Φ t false false
    rw [hW] at this; exact this
  rw [hW] at hh
  dsimp only at hh ⊢
  split at hh
  · exact (hn hh).elim
  rename_i h2
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
  split at hh
  · exact (hn ((holdsMsg_samePools sp hU m).mp hh)).elim
  rename_i h3
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  have hh' := (holdsMsg_samePools sp (samePools_optimistic sp _ Φ t) m).mp hh
  refine (receive_newHeld sp _ t _ m ?_ hh').symm
  intro h
  exact hn ((holdsMsg_samePools sp hU m).mp h)

/-- `tryHead` emits only a HEAD ballot of its own key. -/
theorem tryHead_emits_self (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ em ∈ (tryHead sp A Φ t k).2, ∃ a, em.msg = .head a ∧ a.signer = k := by
  classical
  intro em he
  unfold tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  exact ⟨_, rfl, rfl⟩

/-- The AC tick newly holds only its emission. -/
theorem tick_newHeld (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (m : Message sp.n) (hn : ¬ (epbsAC sp).holdsMsg A m)
    (hh : (epbsAC sp).holdsMsg (tick sp A Φ t k).1 m) :
    ∃ em ∈ (tick sp A Φ t k).2, em.msg = m := by
  classical
  have hreg : SamePools sp (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) A := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact samePools_regular _ _ _ _ _
  unfold tick at hh ⊢
  dsimp only at hh ⊢
  split at hh
  · exact (hn hh).elim
  rename_i h1
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  split at hh
  · rename_i h2
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact tryHead_newHeld sp A Φ t k m hn hh
  rename_i h2
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
  split at hh
  · rename_i h3
    rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
    generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at hreg hh ⊢
    split at hh
    · rename_i h4
      rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      refine (receive_newHeld sp _ t _ m ?_ hh).symm
      intro h
      exact hn ((holdsMsg_samePools sp hreg m).mp h)
    · exact (hn ((holdsMsg_samePools sp hreg m).mp hh)).elim
  · exact (hn hh).elim

/-- The AC tick emits only ballots of its own key. -/
theorem tick_emits_self (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    ∀ em ∈ (tick sp A Φ t k).2, (∃ a, em.msg = .head a ∧ a.signer = k) ∨
      (∃ b, em.msg = .ptc b ∧ b.signer = k) := by
  classical
  intro em he
  unfold tick at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · exact Or.inl (tryHead_emits_self sp A Φ t k em he)
  split at he
  · generalize (if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)) = U at he
    split at he
    · obtain rfl := List.mem_singleton.mp he
      exact Or.inr ⟨_, rfl, rfl⟩
    · cases he
  · cases he

/-- **An AC call newly holds only its message or an emission.** -/
theorem step_newHeld (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (m : Message sp.n) (hn : ¬ (epbsAC sp).holdsMsg A m)
    (hh : (epbsAC sp).holdsMsg ((epbsAC sp).step self A Ψ t c).1 m) :
    c = .message m ∨ ∃ em ∈ ((epbsAC sp).step self A Ψ t c).2, em.msg = m := by
  classical
  have hE : SamePools sp (eraseState A) A := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hnE : ¬ (epbsAC sp).holdsMsg (eraseState A) m :=
    fun h => hn ((holdsMsg_samePools sp hE m).mp h)
  cases c with
  | tick =>
    exact Or.inr (tick_newHeld sp (eraseState A) (eraseFrame Ψ) t self m hnE hh)
  | proposal =>
    exfalso
    exact hnE ((holdsMsg_samePools sp (samePools_proposal sp _ _ t) m).mp hh)
  | toFG =>
    exfalso
    exact hnE hh
  | message m' =>
    change (epbsAC sp).holdsMsg (tryHead sp (optimistic sp (receive sp (eraseState A) t m')
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 m at hh
    by_cases hr : (epbsAC sp).holdsMsg (receive sp (eraseState A) t m') m
    · left
      exact congrArg _ (receive_newHeld sp _ t m' m hnE hr).symm
    · right
      exact tryHead_newHeld sp _ _ t self m
        (fun h => hr ((holdsMsg_samePools sp (samePools_optimistic sp _ _ t) m).mp h)) hh
  | block B =>
    right
    change (epbsAC sp).holdsMsg (tryHead sp (optimistic sp (if ∃ C u, (C, u) ∈
      (eraseState A).blocks ∧ C.root = (eraseBlock B).root then eraseState A else
        {eraseState A with blocks := (eraseBlock B, t) :: (eraseState A).blocks})
      (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 m at hh
    refine tryHead_newHeld sp _ _ t self m (fun h => hnE ?_) hh
    have h' := (holdsMsg_samePools sp (samePools_optimistic sp _ _ t) m).mp h
    split at h'
    · exact h'
    · exact (holdsMsg_samePools sp ⟨rfl, rfl, rfl, rfl, rfl⟩ m).mp h'
  | restart =>
    exfalso
    cases m with
    | head v => obtain ⟨u, hu⟩ := hh; cases hu
    | ptc v => obtain ⟨u, hu⟩ := hh; cases hu
    | bid b => exact hnE hh
    | envelope p => exact hnE hh
    | observation o => exact hnE hh

/-- **An AC call emits only ballots of its own key.** -/
theorem step_emits_self (self : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) :
    ∀ em ∈ ((epbsAC sp).step self A Ψ t c).2, (∃ a, em.msg = .head a ∧ a.signer = self) ∨
      (∃ b, em.msg = .ptc b ∧ b.signer = self) := by
  classical
  intro em he
  cases c with
  | tick => exact tick_emits_self sp _ _ t self em he
  | proposal => cases he
  | toFG => cases he
  | message m => exact Or.inl (tryHead_emits_self sp _ _ t self em he)
  | block B => exact Or.inl (tryHead_emits_self sp _ _ t self em he)
  | restart => cases he

end AC

end Consensus.EpbsGoldilocks

end

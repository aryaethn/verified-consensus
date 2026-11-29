module
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Confirmation

public section

/-! # Confirmation write footprints -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-! ## Stock confirmation footprints

These footprints belong to the stock confirmation rule. They delimit writes but do not
abstract over a different confirmed-head policy; the values selected by that policy remain
in Spec. Untouched-field guarantees below do not prescribe any written value. -/

open Classical in
/-- The record update changes only `latestConfirmed`. -/
theorem updateLatestConfirmed_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (C : Blk sp.n FGP) :
    updateLatestConfirmed sp A Φ C =
      { A with latestConfirmed := (updateLatestConfirmed sp A Φ C).latestConfirmed } := by
  unfold updateLatestConfirmed
  split_ifs <;> rfl

theorem updateLatestConfirmed_mem (A : ACState sp.n) (Φ : Frm sp.n FGP) (C : Blk sp.n FGP) :
    (updateLatestConfirmed sp A Φ C).latestConfirmed = A.latestConfirmed ∨
      (updateLatestConfirmed sp A Φ C).latestConfirmed = C.root := by
  unfold updateLatestConfirmed
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem updateLatestConfirmed_recAbove {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {C : Blk sp.n FGP} (hC : C ∈ Φ.tree) :
    AncR Φ C (updateLatestConfirmed sp A Φ C).latestConfirmed := by
  unfold updateLatestConfirmed
  split_ifs with h
  · exact h
  · exact ⟨C, hC, rfl, .refl⟩

/-- Optimistic confirmation can write only the locks and the record. -/
theorem optimisticConfirmation_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) :
    let B := optimisticConfirmation sp A Φ t
    B = { A with locks := B.locks, latestConfirmed := B.latestConfirmed } := by
  unfold optimisticConfirmation
  split
  · rfl
  · rw [updateLatestConfirmed_state]

theorem optimisticConfirmation_locks_of_none {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : optimisticSelect sp A Φ t = none) :
    (optimisticConfirmation sp A Φ t).locks = A.locks := by
  simp only [optimisticConfirmation, h]

theorem optimisticConfirmation_locks_of_some {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    (optimisticConfirmation sp A Φ t).locks = addLocks sp A.locks Φ t (sp.slot t)
      {(B.root, true, fastExpiry sp A.locks Φ t (sp.slot t))} := by
  simp only [optimisticConfirmation, h]
  rw [updateLatestConfirmed_state]

theorem optimisticConfirmation_latestConfirmed_of_none {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} (h : optimisticSelect sp A Φ t = none) :
    (optimisticConfirmation sp A Φ t).latestConfirmed = A.latestConfirmed := by
  simp only [optimisticConfirmation, h]

theorem optimisticConfirmation_latestConfirmed_of_some {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {B : Blk sp.n FGP} (h : optimisticSelect sp A Φ t = some B) :
    (optimisticConfirmation sp A Φ t).latestConfirmed =
      (updateLatestConfirmed sp A Φ B).latestConfirmed := by
  simp only [optimisticConfirmation, h, updateLatestConfirmed]
  split_ifs <;> rfl

/-- A confirmation update can write the saved result, the record and the locks. -/
theorem updateConfirmation_state (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) :
    let B := updateConfirmation sp A Φ t s
    B = { A with saved := B.saved, latestConfirmed := B.latestConfirmed, locks := B.locks } := by
  unfold updateConfirmation
  dsimp only
  split
  · rfl
  · split_ifs <;> first | rfl | rw [updateLatestConfirmed_state]

theorem updateConfirmation_latestConfirmed_of_none {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} (h : getConfirmation sp A Φ s = none) :
    (updateConfirmation sp A Φ t s).latestConfirmed = A.latestConfirmed := by
  simp only [updateConfirmation, h]

theorem updateConfirmation_latestConfirmed_of_veto {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} {C : Blk sp.n FGP} (h : getConfirmation sp A Φ s = some C)
    (hv : conflictsWithLock sp A.locks Φ t C) :
    (updateConfirmation sp A Φ t s).latestConfirmed = A.latestConfirmed := by
  simp only [updateConfirmation, h, hv, ↓reduceIte]

theorem updateConfirmation_latestConfirmed_of_some {A : ACState sp.n} {Φ : Frm sp.n FGP}
    {t : Time} {s : Nat} {C : Blk sp.n FGP} (h : getConfirmation sp A Φ s = some C)
    (hv : ¬ conflictsWithLock sp A.locks Φ t C) :
    (updateConfirmation sp A Φ t s).latestConfirmed =
      (updateLatestConfirmed sp A Φ C).latestConfirmed := by
  simp only [updateConfirmation, h, hv, ↓reduceIte, updateLatestConfirmed]
  split_ifs <;> rfl

/-! ## Untouched fields -/

theorem updateLatestConfirmed_keeps {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).votedSlot = A.votedSlot ∧
      (updateLatestConfirmed sp A Φ C).restartTime = A.restartTime := by
  rw [updateLatestConfirmed_state]
  exact ⟨rfl, rfl⟩

theorem updateLatestConfirmed_keeps_locks {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP)
    (C : Blk sp.n FGP) : (updateLatestConfirmed sp A Φ C).locks = A.locks := by
  rw [updateLatestConfirmed_state]

theorem updateConfirmation_keeps {FGP : Type} {sp : ACParams}
    (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time)
    (s : Nat) : (updateConfirmation sp A Φ t s).votedSlot = A.votedSlot ∧
      (updateConfirmation sp A Φ t s).restartTime = A.restartTime := by
  rw [updateConfirmation_state]
  exact ⟨rfl, rfl⟩

end Consensus.Goldilocks.AC

end

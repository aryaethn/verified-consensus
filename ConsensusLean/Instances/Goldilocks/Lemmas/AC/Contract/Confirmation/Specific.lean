module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Confirmation.Stable

public section

/-! # The ancestor guard on the confirmation record -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

open Classical in
/-- Do not move the record back along its chain. -/
theorem updateLatestConfirmed_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (C : Blk sp.n FGP) :
    updateLatestConfirmed sp A Φ C = if AncR Φ C A.latestConfirmed then A
      else { A with latestConfirmed := C.root } := by
  rfl

open Classical in
/-- A selected result is saved even when vetoed; locks use only unvetoed path blocks. -/
theorem updateConfirmation_eq (A : ACState sp.n) (Φ : Frm sp.n FGP) (t : Time) (s : Nat) :
    updateConfirmation sp A Φ t s =
      let C := getConfirmation sp A Φ s
      let B := { A with saved := Function.update A.saved s (C.map Block.root) }
      match C with
      | none => B
      | some C =>
        let R := if conflictsWithLock sp B.locks Φ t C then B
          else updateLatestConfirmed sp B Φ C
        let path := {D | D ∈ confirmationPath sp Φ C ∧ ¬ conflictsWithLock sp B.locks Φ t D}
        let slow := fun D : Blk sp.n FGP => ∀ j : Int, (s : Int) - sp.k < j → j < s →
          ∃ S ∈ Φ.tree, B.saved j = some S.root ∧ Φ.Anc D S
        let D := deepest Φ {D | D ∈ path ∧ FastTest sp A Φ s D}
        let X := deepest Φ {D | D ∈ path ∧ slow D}
        let N : Set (Nat × Bool × Nat) :=
          {p | (∃ D', D = some D' ∧ p = (D'.root, true, fastExpiry sp R.locks Φ t s)) ∨
            (∃ X', X = some X' ∧ p = (X'.root, false, s + sp.k))}
        { R with locks := addLocks sp R.locks Φ t s N } := by
  unfold updateConfirmation
  dsimp only
  cases getConfirmation sp A Φ s <;> rfl

end Consensus.Goldilocks.AC

end

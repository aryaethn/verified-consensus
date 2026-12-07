module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.ConfirmationLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WriteMode
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.FastExpiry

public section

namespace Consensus.Goldilocks.Healing.Growing

variable {sp : AC.ACParams}

/-- The raw fast selection writes a live fast lock through the second following slot. -/
theorem fastLock_mem_updateConfirmation_of_select {FGP : Type} {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n FGP} {t : Time} {s : Nat} {C D : AC.Blk sp.n FGP}
    (hconf : AC.getConfirmation sp A Φ s = some C)
    (hD : AC.deepest Φ {X | X ∈ AC.confirmationPath sp Φ C ∧
      ¬ AC.conflictsWithLock sp A.locks Φ t X ∧ AC.FastTest sp A Φ s X} = some D)
    (hDt : D ∈ Φ.tree) (hlive : sp.slot t ≤ s + 2)
    (hcap : ∀ l ∈ A.locks, l.expiry ≤ l.slot + sp.k) (hs : s ≤ sp.slot t) :
    ∃ e, s + 2 ≤ e ∧ (⟨(Φ.viableAncestor D).root, s, true, e⟩ : AC.Lock) ∈
      (AC.updateConfirmation sp A Φ t s).locks := by
  classical
  have hD' : AC.deepest Φ {B | B ∈ {B | B ∈ AC.confirmationPath sp Φ C ∧
      ¬ AC.conflictsWithLock sp A.locks Φ t B} ∧ AC.FastTest sp A Φ s B} = some D := by
    rw [← hD]
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, and_assoc]
  rw [AC.updateConfirmation_locks_of_some hconf]
  exact ⟨_, AC.le_fastExpiry sp _ Φ t s hcap hs, ⟨D.root, s, true, _⟩,
    Or.inr ⟨_, AC.mem_newLocksM.2 (Or.inl ⟨rfl, D, hD', rfl⟩), rfl⟩, D, hDt, rfl,
    hlive.trans (AC.le_fastExpiry sp _ Φ t s hcap hs), rfl⟩

end Consensus.Goldilocks.Healing.Growing

end

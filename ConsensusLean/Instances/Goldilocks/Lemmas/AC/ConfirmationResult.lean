module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain

public section

/-! # Confirmation from an upper block of the strict-majority candidates -/

namespace Consensus.Goldilocks.AC

/-- A strict-majority candidate extending every candidate is the confirmation. -/
theorem getConfirmation_eq_of_upper {sp : ACParams} {FGP : Type}
    {A : ACState sp.n} {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ)
    {s : Nat} {P : Blk sp.n FGP} (hPt : P ∈ Φ.tree) (hFP : Φ.Anc Φ.F P)
    (hmaj : (voters {v | v ∈ A.pool s}).ncard < 2 * confirmationScore sp A Φ s P)
    (hupper : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B →
      (voters {v | v ∈ A.pool s}).ncard < 2 * confirmationScore sp A Φ s B → Φ.Anc B P) :
    getConfirmation sp A Φ s = some P := by
  have hPS : P ∈ {B | B ∈ Φ.tree ∧ Φ.Anc Φ.F B ∧
      (voters {v | v ∈ A.pool s}).ncard < 2 * confirmationScore sp A Φ s B} :=
    ⟨hPt, hFP, hmaj⟩
  have hall : ∀ B ∈ {B | B ∈ Φ.tree ∧ Φ.Anc Φ.F B ∧
      (voters {v | v ∈ A.pool s}).ncard < 2 * confirmationScore sp A Φ s B}, Φ.Anc B P :=
    fun B hB => hupper B hB.1 hB.2.1 hB.2.2
  obtain ⟨D, hD⟩ := exists_deepest hΦ (fun B hB => hB.1) ⟨P, hPS⟩
  have hDP := hall D (deepest_mem hD).1
  have hPD := anc_deepest hΦ (fun B hB => hB.1)
    (fun B hB C hC => anc_total hΦ.coherent (hall B hB) (hall C hC)) hD P hPS
  exact (Anc.antisymm hΦ.coherent hDP hPD) ▸ hD

end Consensus.Goldilocks.AC

end

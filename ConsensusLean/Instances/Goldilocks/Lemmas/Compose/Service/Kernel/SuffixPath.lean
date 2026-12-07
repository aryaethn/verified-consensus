module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule

public section

/-! # The winning child stays on the proposal walk -/

namespace Consensus.Goldilocks.Compose.ServiceKernel

open AC (ACParams Payload)

/-- A best child before the terminal head remains on the successful proposal walk. -/
theorem winner_on_path {sp : ACParams} {FGP : Type} {A : AC.ACState sp.n}
    {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) {s : Nat} {t : Time}
    {d : DutyHead sp.n FGP (Payload sp.n)} {pay : Payload sp.n}
    (hd : (AC.acProposal sp A Φ t).2 = some (d, pay)) (hti : t = sp.ts s)
    {X C : AC.Blk sp.n FGP} (hsX : Φ.Anc d.start X) (hXQ : Φ.Anc X d.head)
    (hne : X ≠ d.head)
    (hC : AC.IsBest sp (AC.headScore sp Φ (AC.View.ofLists pay) ((s : Int) - 1))
      {B | B ∈ Φ.viableTree Φ.tree ∧ B.parent = some X.root ∧
        AC.headEligible sp Φ t (AC.View.ofLists pay) ((s : Int) - 1) B} C) :
    Φ.Anc C d.head := by
  have hslot : sp.slot t = s := by
    rw [hti]; exact AC.slot_of_mem sp s le_rfl ((AC.ts_lt_iff sp).2 (by push_cast; omega))
  set T := Φ.viableTree Φ.tree
  have hT : T ⊆ Φ.tree := fun B hB => hB.1
  have hhead : d.head = AC.ghost sp T
      (AC.headScore sp Φ (AC.View.ofLists pay) ((s : Int) - 1))
      (AC.headEligible sp Φ t (AC.View.ofLists pay) ((s : Int) - 1)) Φ.tree.ncard d.start := by
    obtain ⟨rfl, rfl⟩ := AC.acProposal_data hd
    simp only [hslot]
    rfl
  have hw := AC.walkEnd_ghost (sc := AC.headScore sp Φ (AC.View.ofLists pay) ((s : Int) - 1))
    (el := AC.headEligible sp Φ t (AC.View.ofLists pay) ((s : Int) - 1)) hΦ.coherent hT
    (hΦ.finite.subset hT) (Set.ncard_le_ncard hT hΦ.finite) d.start
  rw [← hhead] at hw
  obtain ⟨f, hf, -⟩ := AC.walkEnd_iff.1 (hw.of_anc hΦ.coherent hT hsX hXQ)
  cases f with
  | zero => exact absurd hf hne
  | succ f =>
    have h1 : AC.ghost sp T (AC.headScore sp Φ (AC.View.ofLists pay) ((s : Int) - 1))
        (AC.headEligible sp Φ t (AC.View.ofLists pay) ((s : Int) - 1)) 1 X = C :=
      AC.ghost_succ_of_best 0 X hC
    rw [show f + 1 = 1 + f by omega, AC.ghost_add, h1] at hf
    exact hf ▸ AC.anc_ghost hT f (hT hC.1.1)

end Consensus.Goldilocks.Compose.ServiceKernel

end

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.WalkEnd
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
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

/-- A held viable proposal witnesses voter-tree viability of each ancestor above the anchor. -/
theorem winner_voter_tree {sp : ACParams} {FGP : Type} {U : Set (AC.Blk sp.n FGP)}
    (hU : Coherent U) {Φ : AC.Frm sp.n FGP} (hΦ : FrameOK Φ) (hΦU : Φ.tree ⊆ U)
    {A : AC.ACState sp.n} {t : Time} {s : Nat} {P X C : AC.Blk sp.n FGP}
    (hP : P ∈ Φ.tree) (hPs : P.slot = s) (hPv : P ∈ Φ.viableHeads)
    (hanc : Anc U (AC.getAnchor sp A Φ t) X) (hX : X ∈ U) (hC : C ∈ U)
    (hCX : C.parent = some X.root) (hCP : Anc U C P) :
    C ∈ Φ.viableTree (AC.voterBlockTree sp A Φ s) := by
  have hXC : Anc U X C := .single ⟨hX, hC, hCX⟩
  have hfC : Anc U Φ.F C :=
    ((AC.finalized_anc_getAnchor hΦ A t).mono hΦU).trans (hanc.trans hXC)
  have hCt : C ∈ Φ.tree := AC.frame_mem_of_between sp hU hΦ hΦU hP hCP hfC
  have hCPy : Φ.Anc C P := ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hCt hCP hP
  have hfCy : Φ.Anc Φ.F C :=
    ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hΦ.rooted.1 hfC hCt
  exact Frame.mem_viableTree_iff.mpr ⟨⟨hCt, Or.inr ⟨P, hP, hPs, hCPy⟩⟩,
    hfCy, P, ⟨hP, Or.inr ⟨P, hP, hPs, .refl⟩⟩, hPv, hCPy⟩

end Consensus.Goldilocks.Compose.ServiceKernel

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.HeadViability.Main

public section

namespace Consensus.EpbsGoldilocks.Test.HeadViability

def g : Beacon 1 := ⟨0, none, 0, 0, 0, [], ⟨none, ⟨0, 0, 7, 0⟩, ⟨∅, ∅⟩, []⟩⟩
def b : Beacon 1 := ⟨1, some 0, 1, 0, 0, [], ⟨some 7, ⟨1, 0, 8, 0⟩, ⟨∅, ∅⟩, []⟩⟩
def Φ : Frame 1 := ⟨{g, b}, g, {b}⟩
def noHeads : Declaration 1 Node := ⟨∅, ∅⟩
def noPtc (B : Beacon 1) : PtcCount 1 := ⟨⟨B.root, B.acPayload.bid.digest, true⟩, ∅, 0⟩
def held (E : Envelope 1) : Prop := E = ⟨0, 0, 0, 7⟩

/-- At the next slot, zero PTC votes select EMPTY even with a matching envelope and a
viable FULL-binding child. The refined result is G/EMPTY, not a viable beacon head. -/
theorem empty_tie_refined_viable :
    FullHeld held id g ∧ ChildBinds g b .full ∧ Φ.viableHeads = {b} ∧ g ∉ Φ.viableHeads ∧
    RefinedHead Φ ⟨g.root, .pending⟩ 1 noHeads noPtc noHeads (fun _ => True) held
      g .pending ⟨g.root, .empty⟩ := by
  classical
  refine ⟨⟨⟨0, 0, 0, 7⟩, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, by decide, rfl⟩, rfl, ?_, ?_⟩
  · intro hg
    have h := congrArg Goldilocks.Block.root (Set.mem_singleton_iff.mp hg)
    exact Nat.zero_ne_one h
  · apply RefinedHead.stop
    · exact Set.mem_insert g _
    · intro _
      simp [chooseStatus, directMajority, g, noHeads, noPtc, PtcCount.score, Declaration.score]
    · exact fun h => (h rfl).elim
    · intro C hC
      have hC := followable_iff.mp hC
      rcases Set.mem_insert_iff.mp hC.1 with h | h
      · subst C
        exact (Nat.lt_irrefl _) hC.2.2.1.2.1
      · obtain rfl : C = b := Set.mem_singleton_iff.mp h
        exact Option.some_ne_none _ hC.2.2.1.2.2

private theorem terminal_slot {n : Nat} {Ψ : Frame n} {a s H P V D held B status tip}
    (h : RefinedHead Ψ a s H P V D held B status tip) :
    ∃ C ∈ Ψ.tree, C.root = tip.root ∧ B.slot ≤ C.slot := by
  induction h with
  | stop hB => exact ⟨_, hB, rfl, le_rfl⟩
  | descend _ _ _ follows _ _ ih =>
    obtain ⟨C, hC, hroot, hslot⟩ := ih
    exact ⟨C, hC, hroot, (followable_iff.mp follows).2.2.1.2.1.le.trans hslot⟩

/-- With FULL already selected, the current-slot binding child is followable even with
zero votes; returning its parent would skip that child. -/
theorem cannot_skip_followable_child :
    ¬ RefinedHead Φ ⟨g.root, .full⟩ 1 noHeads noPtc noHeads (fun _ => True) held
      g .full ⟨g.root, .full⟩ := by
  intro h
  cases h with
  | stop _ _ _ noChild =>
    exact noChild b (followable_iff.mpr
      ⟨Set.mem_insert_of_mem _ rfl, trivial, ⟨rfl, by decide, rfl⟩, Or.inr (Or.inl rfl)⟩)
  | descend _ _ _ follows _ child =>
    obtain ⟨C, hC, hroot, hslot⟩ := terminal_slot child
    rcases Set.mem_insert_iff.mp hC with h | h
    · subst C
      exact (followable_iff.mp follows).2.2.1.2.1.not_ge hslot
    · obtain rfl : C = b := Set.mem_singleton_iff.mp h
      exact Nat.one_ne_zero hroot

/-- A joined non-signer at its deadline completes preparation: the previous-slot unlock
persists and its actual tally is visible, without a HEAD signature or own receipt. -/
theorem nonseat_prepares (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Ψ : Frame sp.n)
    (t : Time) (i : Fin sp.n) (hj : AC.joined sp A t) (hn : A.voted ≠ sp.slot t)
    (hd : t = sp.ts (sp.slot t) + sp.Δ) (hs : A.mayHead (sp.slot t) = false) :
    let out := AC.tryHead sp A Ψ t i
    let V := AC.views sp A Ψ t false
    out.1.locks = (AC.unlock sp A Ψ t V).locks ∧ out.1.voted = sp.slot t ∧
      out.2 = [] ∧ out.1.heads = A.heads ∧ ∃ q, out.1.tallies = q :: A.tallies ∧
        q.kind = .voter ∧ q.heads = V ∧
          q.ptc = AC.recordedPtc sp A Ψ (sp.slot t) false
            (AC.anchor sp (AC.unlock sp A Ψ t V) Ψ t) (AC.walk sp A Ψ t false).2.1 ∧
          q.emittedHead = none := by
  classical
  dsimp only
  simp only [AC.tryHead, hj, hn, not_true_eq_false, false_or, hd.le.not_gt, hd.ge.not_gt,
    false_and, ite_false, hs, Bool.false_eq_true, not_false_eq_true, ite_true]
  exact ⟨rfl, trivial, trivial, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

end Consensus.EpbsGoldilocks.Test.HeadViability

end

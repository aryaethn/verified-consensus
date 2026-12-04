module
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit

@[expose] public section

/-! # Unresolved FULL votes cannot form an optimistic lock

Eight seats vote on sibling blocks X and Y. Three honest seats vote X EMPTY, two vote Y EMPTY,
and three faulty seats vote X FULL without releasing the envelope. -/

namespace Consensus.EpbsGoldilocks.Test.G4aRejection.CampsRegression

open G4bRejection

def hdr10 (k : Fin 10) : Header 10 := ⟨none, ⟨1, k, 0, 0⟩, ⟨∅, ∅⟩, []⟩
def G : Beacon 10 := ⟨0, none, 0, 0, 0, [], hdr10 0⟩
def X : Beacon 10 := ⟨1, some 0, 1, 7, 1, [], hdr10 7⟩
def Y : Beacon 10 := ⟨2, some 0, 1, 8, 2, [], hdr10 8⟩
def Φ : Frame 10 := ⟨{G, X, Y}, G, {G, X, Y}⟩
abbrev xP : Node := ⟨1, .pending⟩
abbrev xE : Node := ⟨1, .empty⟩
abbrev xF : Node := ⟨1, .full⟩
abbrev yE : Node := ⟨2, .empty⟩
def hv (i : Fin 10) (x : Node) : HeadVote 10 := ⟨i, 5, x⟩
def honest : Finset (HeadVote 10) := {hv 0 xE, hv 1 xE, hv 2 xE, hv 3 yE, hv 4 yE}
def faulty : Finset (HeadVote 10) := {hv 7 xF, hv 8 xF, hv 9 xF}
def V : Declaration 10 Node := ⟨honest ∪ faulty, honest⟩

private theorem ext_xP_xE : Extends Φ xP xE :=
  Relation.ReflTransGen.single ⟨X, Or.inr (Or.inl rfl), rfl, Or.inl ⟨rfl, rfl, by decide⟩⟩

private theorem not_ext_xP_yE : ¬Extends Φ xP yE := fun h => by
  have hr := root_of_extended (R := {xP.root}) (Φ := Φ) (fun B hB C hC hBR hp => by
    rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;> contradiction)
    h rfl
  exact (by decide : yE.root ≠ xP.root) hr

/-- Under (a′), camp X's quorum count is the 3 resolved honest `X'` votes. -/
theorem actual_resolved_xP :
    (Confirmation.actual Φ { V with held := V.support } xP).card = 3 := by
  classical
  have hx : ∃ B ∈ Φ.tree, B.root = 1 := ⟨X, Or.inr (Or.inl rfl), rfl⟩
  have hy : ∃ B ∈ Φ.tree, B.root = 2 := ⟨Y, Or.inr (Or.inr rfl), rfl⟩
  have h : Confirmation.actual Φ { V with held := V.support } xP = {0, 1, 2} := by
    unfold Confirmation.actual
    simp only [V, honest, Finset.filter_insert, Finset.filter_singleton, hv, ext_xP_xE,
      not_ext_xP_yE, hx, hy, true_and, false_and, ite_true, ite_false]
    decide
  rw [h]; rfl

/-- **No lock.** `3 · 8 > 4 · 3`: camp X's optimistic test fails under (a′). -/
theorem camp_x_no_quorum :
    ¬ 3 * 8 ≤ 4 * (Confirmation.actual Φ { V with held := V.support } xP).card := by
  rw [actual_resolved_xP]; decide

/-- Even without a veto, no candidate reaches six signatures: only five ballots resolve. -/
theorem camp_x_select_none (sp : Goldilocks.AC.ACParams) (hn : sp.n = 10)
    (hc : sp.committeeSize = 8) (t : Time) :
    Confirmation.optimisticSelect sp (hn.symm ▸ Φ) t True (fun _ => False) (hn.symm ▸ V) =
      none := by
  classical
  unfold Confirmation.optimisticSelect Confirmation.deepest
  dsimp only
  split <;> [skip; rfl]
  split <;> [skip; rfl]
  rename_i h
  obtain ⟨x, ⟨-, -, hq⟩, -⟩ := h
  have bound {n} (F : Frame n) (D : Declaration n Node) :
      (Confirmation.actual F { D with held := D.support } x).card ≤ D.support.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hle := bound (n := sp.n) (hn.symm ▸ Φ) (hn.symm ▸ V)
  have hcard : ((hn.symm ▸ V : Declaration sp.n Node).support).card = 5 := by
    generalize sp.n = n at hn ⊢
    subst n
    decide
  omega

end Consensus.EpbsGoldilocks.Test.G4aRejection.CampsRegression

end

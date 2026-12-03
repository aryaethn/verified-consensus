module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC

public section

namespace Consensus.EpbsGoldilocks

private theorem present_full {x : Node} {k : Bool} (h : (AC.present x k).status = .full) :
    AC.present x k = x := by
  obtain ⟨r,s⟩ := x
  unfold AC.present at h ⊢
  cases s <;> cases k <;> first | rfl | cases h

/-- A HEAD naming a FULL tip must pass the readiness check, whether the walk selects it
directly or retreats to an eligible ancestor. The default PENDING checkpoint cannot vote FULL. -/
theorem tryHead_full_envelope (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) {B : Beacon sp.n} (hB : B ∈ Φ.tree)
    (ht : a.target = ⟨B.root,.full⟩) : ∃ P, A.holds P ∧ P.Binds B id := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  let observed := fun (P : Envelope sp.n) => ∃ u < sp.ts (sp.slot t) + sp.Δ,
    (⟨P.slot, P.root, P.payload⟩, u) ∈ A.observations
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds observed id
  let H := (AC.walk sp A Φ t false).2.1
  let pick := Confirmation.deepest Φ fun x => Extends Φ ⟨Φ.F.root,.pending⟩ x ∧
    Extends Φ x H ∧ ready x
  let x := if ready H then H else pick.getD ⟨Φ.F.root,.pending⟩
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he)
  have htarget : AC.present x ((AC.beacon sp Φ x).slot == sp.slot t) = ⟨B.root,.full⟩ :=
    (congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))).trans ht
  have hx : x = ⟨B.root,.full⟩ :=
    (present_full (congrArg Node.status htarget)).symm.trans htarget
  have hr : ready x := by
    by_cases h : ready H
    · simpa only [x, ite_eq_left h] using h
    · have hnot : pick ≠ none := by
        intro hnone
        simp only [x, ite_eq_right h, hnone, Option.getD_none] at hx
        cases congrArg Node.status hx
      unfold x
      rw [ite_eq_right h]
      unfold pick Confirmation.deepest at hnot ⊢
      split
      · rename_i hchoice
        exact hchoice.choose_spec.1.2.2
      · rename_i hchoice
        exact (hnot (dite_eq_right hchoice)).elim
  obtain ⟨P, hh, hb, _⟩ := hr B hB (hx.symm ▸ Relation.ReflTransGen.refl)
  exact ⟨P, hh, hb⟩

/-- Separate actual extending signatures into a vote for this exact FULL node or a
path whose first edge witnesses a FULL-binding child. This does not assume support. -/
theorem head_full_actual_or_child {n : Nat} {Φ : Frame n} {V : Declaration n Node}
    {B : Beacon n} (unique : ∀ D ∈ Φ.tree, D.root = B.root → D = B)
    (h : V.participants.card < 2 * (Confirmation.actual Φ V ⟨B.root,.full⟩).card) :
    (∃ a ∈ V.held, a.target = ⟨B.root,.full⟩) ∨ ∃ C ∈ Φ.tree, ChildBinds B C .full := by
  classical
  have hcard : 0 < (Confirmation.actual Φ V ⟨B.root,.full⟩).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hk
  obtain ⟨ha', hpath, _⟩ := Finset.mem_filter.mp ha
  rcases hpath.cases_head with hEq | ⟨_, ⟨D, hD, hroot, hstep⟩, _⟩
  · exact Or.inl ⟨a, ha', hEq.symm⟩
  · rcases hstep with hstep | ⟨_, C, hC, _, hbc⟩
    · cases hstep.1
    · exact Or.inr ⟨C, hC, unique D hD hroot ▸ hbc⟩

end Consensus.EpbsGoldilocks

end

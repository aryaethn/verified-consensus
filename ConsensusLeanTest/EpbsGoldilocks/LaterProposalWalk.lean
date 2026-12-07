module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
public import ConsensusLeanTest.EpbsGoldilocks.Singleton.Frames

@[expose] public section

/-! # G5(b) at s+2: the proposer walk reaches a FULL ancestor

Walk-level witnesses for `LaterProposalRejectsUnavailableFull` (`spec.tex` §Fork choice), on the
Spec's proposer walk `AC.walk … true` at slot `3`, for any AC parameters.

* `walk_extends_full_ancestor` (non-vacuity): `B` (slot `1`, digest `7`) has its envelope and a
  matching sample; `D` (slot `2`) binds `B` FULL and is the only viable head. The walk takes the
  older split of `B` to FULL, descends into `D` and stops at `(D, EMPTY)`, which extends
  `(B, FULL)` through `D`'s FULL binding. So the antecedent of the claim holds at the walk, with
  `B.slot + 2 ≤ 3` and `ReadyPayload B`.
* `walk_without_envelope_binds_empty` (control): `B` alone, no envelope released. FULL is not in
  the domain, so the walk stops at `(B, EMPTY)`; the header binds EMPTY and does not extend
  `(B, FULL)`.
* The premise set of the replaced statement has no instance (`laterProposal_premises_unsat` in
  `MultiNode.Bundles`).

Open: these are walk-level, not run-level. The run-level witnesses (one validator over three
slots: `B` self-built and released, a slot-2 PTC YES, `D` binding `B` FULL and the slot-3
proposal on `D`; and the never-release control) need per-tick invariants for HEAD and PTC votes on
`(B, FULL)`, locks and FG attestations through slot `3` that no current kit provides (an estimated
3–6k lines each); they belong with the multi-slot Healthy kit. -/

namespace Consensus.EpbsGoldilocks.Test.LaterProposalWalk

open Goldilocks

variable (sp : Goldilocks.AC.ACParams)

def k0 : Fin sp.n := ⟨0, sp.toParams.hn⟩

def hdr (s pp digest : Nat) : Header sp.n :=
  ⟨if pp = 0 then none else some pp, ⟨s, k0 sp, digest, 0⟩, ⟨∅, ∅⟩, []⟩

/-- `B`: root `1` at slot `1` on root `0`, digest `7`. -/
def B : Beacon sp.n := ⟨1, some 0, 1, k0 sp, 0, [], hdr sp 1 0 7⟩

/-- `D`: root `2` at slot `2`, binding `B` FULL, digest `8`. -/
def D : Beacon sp.n := ⟨2, some 1, 2, k0 sp, 0, [], hdr sp 2 7 8⟩

/-- `B` finalized, `D` its only child and the only viable head. -/
def Φ : Frame sp.n := ⟨{B sp, D sp}, B sp, {D sp}⟩

/-- `B`'s envelope, signed by its builder. -/
def P : Envelope sp.n := ⟨k0 sp, 1, 1, 7⟩

/-- The proposer holds `B`'s envelope and its own sample of it; nothing else. -/
def A : State sp.n :=
  { latestConfirmed := ⟨1, .pending⟩, proposerKey := k0 sp,
    envelopes := [(P sp, 0)], observations := [(⟨1, 1, 7⟩, 0)] }

/-- The control: `B` alone, no envelope released. -/
def Φ0 : Frame sp.n := ⟨{B sp}, B sp, {B sp}⟩

def A0 : State sp.n := { latestConfirmed := ⟨1, .pending⟩, proposerKey := k0 sp }

theorem B_ne_D : B sp ≠ D sp := fun h => by cases congrArg Goldilocks.Block.root h

theorem ready_B : ReadyPayload (B sp) (A sp).holds (A sp).sampled id :=
  ⟨P sp, ⟨0, List.mem_singleton_self _⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨0, List.mem_singleton_self _⟩⟩

theorem unlock_locks {A' : State sp.n} (h : A'.locks = []) (Ψ : Frame sp.n) (t : Time)
    (V : Declaration sp.n Node) (b : Nat) : (AC.unlock sp A' Ψ t V b).locks = [] := by
  unfold AC.unlock AC.live
  simp [h]

theorem anchor_root {A' : State sp.n} (h : A'.locks = []) (Ψ : Frame sp.n) (t : Time) :
    AC.anchor sp A' Ψ t = ⟨Ψ.F.root, .pending⟩ := by
  unfold AC.anchor AC.live Confirmation.deepest
  simp [h]

theorem mem_tree {X : Beacon sp.n} : X ∈ (Φ sp).tree ↔ X = B sp ∨ X = D sp := by
  change X ∈ ({B sp, D sp} : Set (Beacon sp.n)) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

theorem B_not_head : B sp ∉ (Φ sp).viableHeads := by
  intro h
  change B sp ∈ ({D sp} : Set (Beacon sp.n)) at h
  exact B_ne_D sp h

theorem status_B (a : Node) (heads votes : Declaration sp.n Node) (ptc : PtcCount sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hF : dom ⟨1, .full⟩) (hE : ¬ dom ⟨1, .empty⟩) :
    chooseStatus (Φ sp) a 3 (B sp) heads ptc dom signed id votes = .full := by
  unfold chooseStatus
  rw [ite_eq_right (show ¬ 3 ≤ (B sp).slot by simp [B]),
    ite_eq_right (show ¬ 3 = (B sp).slot + 1 by simp [B])]
  unfold ForkChoice.olderStatus
  dsimp only
  rw [ite_eq_left ⟨⟨hF, Or.inl hE⟩, Or.inl hE⟩]

theorem status_D (a : Node) (heads votes : Declaration sp.n Node) (ptc : PtcCount sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hDE : dom ⟨2, .empty⟩) (hDF : ¬ FullHeld signed id (D sp)) :
    chooseStatus (Φ sp) a 3 (D sp) heads ptc dom signed id votes = .empty := by
  unfold chooseStatus
  rw [ite_eq_right (show ¬ 3 ≤ (D sp).slot by simp [D]),
    ite_eq_left (show 3 = (D sp).slot + 1 by simp [D])]
  dsimp only
  rw [ite_eq_right (fun h => hDF h.2)]
  exact ite_eq_left hDE

theorem eq_D {C : Beacon sp.n} (hC : C ∈ (Φ sp).tree) (hp : C.parent = some (B sp).root) :
    C = D sp := by
  rcases (mem_tree sp).1 hC with rfl | rfl
  · cases hp
  · rfl

/-- The walk from `(B, PENDING)` takes FULL at the older split and stops at `(D, EMPTY)`. -/
theorem headWalk_BD (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hF : dom ⟨1, .full⟩) (hE : ¬ dom ⟨1, .empty⟩) (hDp : dom ⟨2, .pending⟩)
    (hDE : dom ⟨2, .empty⟩) (hDF : ¬ FullHeld signed id (D sp)) :
    headWalk (Φ sp) a 3 heads ptc votes dom signed id 2 (B sp) .pending = ⟨2, .empty⟩ := by
  rw [headWalk]
  dsimp only
  generalize hg : @ite _ (Status.pending = Status.pending) _
    (chooseStatus (Φ sp) a 3 (B sp) heads (ptc (B sp)) dom signed id votes) Status.pending = st
  rw [ite_eq_left rfl, status_B sp a heads votes (ptc (B sp)) dom signed hF hE] at hg
  subst hg
  split
  · rename_i h
    rw [eq_D sp h.choose_spec.1.1 h.choose_spec.1.2.2.1.1, headWalk]
    dsimp only
    generalize hg : @ite _ (Status.pending = Status.pending) _
      (chooseStatus (Φ sp) a 3 (D sp) heads (ptc (D sp)) dom signed id votes) Status.pending = st
    rw [ite_eq_left rfl, status_D sp a heads votes (ptc (D sp)) dom signed hDE hDF] at hg
    subst hg
    split
    · rename_i h'
      rcases (mem_tree sp).1 h'.choose_spec.1.1 with he | he <;>
        · have hp := h'.choose_spec.1.2.2.1.1
          rw [he] at hp
          cases hp
    · rfl
  · rename_i h
    refine (h ⟨D sp, ⟨(mem_tree sp).2 (Or.inr rfl), hDp, ⟨rfl, by simp [B, D], rfl⟩,
      Or.inl (B_not_head sp)⟩, fun D' hD' => ?_⟩).elim
    rw [eq_D sp hD'.1 hD'.2.2.1.1]
    exact Or.inr ⟨rfl, le_rfl⟩

theorem B_viable : B sp ∈ (Φ sp).viableTree (Φ sp).tree :=
  ⟨(mem_tree sp).2 (Or.inl rfl), Relation.ReflTransGen.refl, D sp, (mem_tree sp).2 (Or.inr rfl),
    rfl, Relation.ReflTransGen.single ⟨(mem_tree sp).2 (Or.inl rfl), (mem_tree sp).2 (Or.inr rfl),
      rfl⟩⟩

theorem D_viable : D sp ∈ (Φ sp).viableTree (Φ sp).tree :=
  ⟨(mem_tree sp).2 (Or.inr rfl), Relation.ReflTransGen.single ⟨(mem_tree sp).2 (Or.inl rfl),
    (mem_tree sp).2 (Or.inr rfl), rfl⟩, D sp, (mem_tree sp).2 (Or.inr rfl), rfl,
    Relation.ReflTransGen.refl⟩

theorem binds_BD : ChildBinds (B sp) (D sp) .full := ⟨rfl, by simp [B, D], rfl⟩

theorem beacon_B : AC.beacon sp (Φ sp) ⟨1, .pending⟩ = B sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨B sp, (mem_tree sp).2 (Or.inl rfl), rfl⟩]
  generalize_proofs h
  rcases (mem_tree sp).1 h.choose_spec.1 with he | he
  · exact he
  · have hr := h.choose_spec.2
    rw [he] at hr
    cases hr

/-- **Non-vacuity at the walk.** At slot `3` the proposer walk returns `(D, EMPTY)`, which
extends `(B, FULL)` for `B` of slot `1` in the frame, and the proposer is ready for `B`'s payload:
the antecedent of `LaterProposalRejectsUnavailableFull` in its descendant case. -/
theorem walk_extends_full_ancestor (t : Time) (hs : sp.slot t = 3) :
    (AC.walk sp (A sp) (Φ sp) t true).2.1 = ⟨2, .empty⟩ ∧
    Extends (Φ sp) ⟨(B sp).root, .full⟩ (AC.walk sp (A sp) (Φ sp) t true).2.1 ∧
    B sp ∈ (Φ sp).tree ∧ (B sp).slot + 2 ≤ 3 ∧
    ReadyPayload (B sp) (A sp).holds (A sp).sampled id := by
  have hwalk : (AC.walk sp (A sp) (Φ sp) t true).2.1 = ⟨2, .empty⟩ := by
    unfold AC.walk
    dsimp only
    rw [anchor_root sp (unlock_locks sp rfl _ _ _ _), hs,
      show (Φ sp).tree.ncard = 2 from Set.ncard_pair (B_ne_D sp)]
    rw [show (⟨(Φ sp).F.root, .pending⟩ : Node) = ⟨1, .pending⟩ from rfl, beacon_B]
    refine headWalk_BD sp _ _ _ _ _ _ ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩ (fun h => ?_)
      ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩
      ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩ ?_
    · rw [ite_eq_left (Or.inl rfl)]
      exact ⟨B sp, B_viable sp, rfl, Or.inr ⟨fun _ => ready_B sp,
        Or.inr ⟨D sp, D_viable sp, binds_BD sp⟩⟩⟩
    · obtain ⟨X, hX, hr, hrest⟩ : AC.domain sp _ (Φ sp) (Φ sp).tree _ := by
        rcases h.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
        · rwa [ite_eq_left (Or.inl rfl)] at hd
        · exact hd
      rcases (mem_tree sp).1 hX.1 with rfl | rfl
      · rcases hrest with hp | ⟨-, hh | ⟨C, hC, hb⟩⟩
        · cases hp
        · exact B_not_head sp hh
        · rcases (mem_tree sp).1 hC.1 with rfl | rfl
          · cases hb.1
          · cases hb.2.2
      · cases hr
    · rw [ite_eq_left (Or.inl rfl)]
      exact ⟨D sp, D_viable sp, rfl, Or.inl rfl⟩
    · rw [ite_eq_left (Or.inl rfl)]
      exact ⟨D sp, D_viable sp, rfl, Or.inr ⟨(fun h => by cases h), Or.inl rfl⟩⟩
    · rintro ⟨Q, ⟨u, hu⟩, hb⟩
      change (Q, u) ∈ [(P sp, 0)] at hu
      rw [List.mem_singleton] at hu
      cases hu
      cases hb.2.2.1
  refine ⟨hwalk, ?_, (mem_tree sp).2 (Or.inl rfl), by simp [B], ready_B sp⟩
  rw [hwalk]
  exact Relation.ReflTransGen.head (b := ⟨2, .pending⟩) ⟨B sp, (mem_tree sp).2 (Or.inl rfl), rfl,
      Or.inr ⟨rfl, D sp, (mem_tree sp).2 (Or.inr rfl), rfl, binds_BD sp⟩⟩
    (Relation.ReflTransGen.single ⟨D sp, (mem_tree sp).2 (Or.inr rfl), rfl,
      Or.inl ⟨rfl, rfl, (fun h => by cases h)⟩⟩)

/-! ## The control: no envelope released -/

theorem mem_tree0 {X : Beacon sp.n} : X ∈ (Φ0 sp).tree ↔ X = B sp := Set.mem_singleton_iff

theorem B_viable0 : B sp ∈ (Φ0 sp).viableTree (Φ0 sp).tree :=
  ⟨rfl, Relation.ReflTransGen.refl, B sp, rfl, rfl, Relation.ReflTransGen.refl⟩

theorem not_ready0 : ¬ ReadyPayload (B sp) (A0 sp).holds (A0 sp).sampled id := by
  rintro ⟨Q, ⟨u, hu⟩, -⟩
  cases hu

theorem beacon_B0 : AC.beacon sp (Φ0 sp) ⟨1, .pending⟩ = B sp := by
  unfold AC.beacon
  rw [dite_eq_left ⟨B sp, rfl, rfl⟩]
  generalize_proofs h
  exact (mem_tree0 sp).1 h.choose_spec.1

theorem headWalk_B0 (a : Node) (heads votes : Declaration sp.n Node)
    (ptc : Beacon sp.n → PtcCount sp.n)
    (dom : Node → Prop) (signed : Envelope sp.n → Prop)
    (hF : ¬ dom ⟨1, .full⟩) (hE : dom ⟨1, .empty⟩) :
    headWalk (Φ0 sp) a 3 heads ptc votes dom signed id 1 (B sp) .pending = ⟨1, .empty⟩ := by
  have hst : chooseStatus (Φ0 sp) a 3 (B sp) heads (ptc (B sp)) dom signed id votes = .empty := by
    unfold chooseStatus
    rw [ite_eq_right (show ¬ 3 ≤ (B sp).slot by simp [B]),
      ite_eq_right (show ¬ 3 = (B sp).slot + 1 by simp [B])]
    unfold ForkChoice.olderStatus
    dsimp only
    rw [ite_eq_right (fun h => hF h.1.1)]
    exact ite_eq_left hE
  rw [headWalk]
  dsimp only
  generalize hg : @ite _ (Status.pending = Status.pending) _
    (chooseStatus (Φ0 sp) a 3 (B sp) heads (ptc (B sp)) dom signed id votes) Status.pending = st
  rw [ite_eq_left rfl, hst] at hg
  subst hg
  split
  · rename_i h
    have hp := h.choose_spec.1.2.2.1.1
    rw [(mem_tree0 sp).1 h.choose_spec.1.1] at hp
    cases hp
  · rfl

/-- **Control.** Without a released envelope for `B`, the walk at slot `3` stops at
`(B, EMPTY)`: the proposal binds EMPTY, its parent does not extend `(B, FULL)`, and the proposer
is not ready for `B`'s payload. -/
theorem walk_without_envelope_binds_empty (t : Time) (hs : sp.slot t = 3) :
    (AC.walk sp (A0 sp) (Φ0 sp) t true).2.1 = ⟨1, .empty⟩ ∧
    ¬ Extends (Φ0 sp) ⟨(B sp).root, .full⟩ (AC.walk sp (A0 sp) (Φ0 sp) t true).2.1 ∧
    ¬ ReadyPayload (B sp) (A0 sp).holds (A0 sp).sampled id := by
  have hwalk : (AC.walk sp (A0 sp) (Φ0 sp) t true).2.1 = ⟨1, .empty⟩ := by
    unfold AC.walk
    dsimp only
    rw [anchor_root sp (unlock_locks sp rfl _ _ _ _), hs,
      show (Φ0 sp).tree.ncard = 1 from Set.ncard_singleton _]
    rw [show (⟨(Φ0 sp).F.root, .pending⟩ : Node) = ⟨1, .pending⟩ from rfl, beacon_B0]
    refine headWalk_B0 sp _ _ _ _ _ _ (fun h => ?_) ⟨Or.inl ⟨?_, Or.inl (Or.inl rfl)⟩, Or.inl rfl⟩
    · obtain ⟨X, hX, -, hrest⟩ : AC.domain sp _ (Φ0 sp) (Φ0 sp).tree _ := by
        rcases h.1 with ⟨hd, -⟩ | ⟨-, -, -, hd⟩
        · rwa [ite_eq_left (Or.inl rfl)] at hd
        · exact hd
      rw [(mem_tree0 sp).1 hX.1] at hrest
      rcases hrest with hp | ⟨hr, -⟩
      · cases hp
      · exact not_ready0 sp (hr rfl)
    · rw [ite_eq_left (Or.inl rfl)]
      exact ⟨B sp, B_viable0 sp, rfl, Or.inr ⟨(fun h => by cases h), Or.inl rfl⟩⟩
  refine ⟨hwalk, ?_, not_ready0 sp⟩
  rw [hwalk]
  intro h
  rcases h.cases_head with he | ⟨c, ⟨X, hX, -, hp | ⟨-, C, hC, -, hb⟩⟩, -⟩
  · cases congrArg Node.status he
  · cases hp.1
  · rw [(mem_tree0 sp).1 hX, (mem_tree0 sp).1 hC] at hb
    cases hb.1

/-! ## Concrete parameters -/

/-- One validator with `Δ = 1`: time `12` starts slot `3`. -/
theorem slot_twelve : Singleton.sp1.slot 12 = 3 := by decide

theorem walk_extends_full_ancestor_sp1 :
    (AC.walk Singleton.sp1 (A Singleton.sp1) (Φ Singleton.sp1) 12 true).2.1 = ⟨2, .empty⟩ ∧
    Extends (Φ Singleton.sp1) ⟨(B Singleton.sp1).root, .full⟩
      (AC.walk Singleton.sp1 (A Singleton.sp1) (Φ Singleton.sp1) 12 true).2.1 ∧
    ReadyPayload (B Singleton.sp1) (A Singleton.sp1).holds (A Singleton.sp1).sampled id :=
  let h := walk_extends_full_ancestor Singleton.sp1 12 slot_twelve
  ⟨h.1, h.2.1, h.2.2.2.2⟩

theorem walk_without_envelope_binds_empty_sp1 :
    (AC.walk Singleton.sp1 (A0 Singleton.sp1) (Φ0 Singleton.sp1) 12 true).2.1 = ⟨1, .empty⟩ :=
  (walk_without_envelope_binds_empty Singleton.sp1 12 slot_twelve).1

end Consensus.EpbsGoldilocks.Test.LaterProposalWalk

end

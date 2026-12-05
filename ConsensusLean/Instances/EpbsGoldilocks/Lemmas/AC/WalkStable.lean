module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LiveStable
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WalkCongr
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.QuietRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # The HEAD walk ignores a current-slot FULL child

Two AC states that agree on everything the HEAD walk reads, except the held envelope and sample of
a beacon `X` of the walk's slot, with the same live lock members, give the same walk head. The walk
reads `X`'s payload only at the FULL child `z = ⟨X.root, FULL⟩`, and that node has no refined
extension in a frame whose blocks are at most the walk's slot. Used for the final own-record
suffix of an event (`final_recordOwn_outbox_stable`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {Φ : Frame sp.n} {t : Time}

/-- **Live lock members ignore the list order and a domain change at an unreachable node.** -/
theorem live_mem_congr {A B : State sp.n} (hl : ∀ l, l ∈ B.locks ↔ l ∈ A.locks) {z : Node}
    (hd : ∀ x, x ≠ z → (domain sp B Φ Φ.tree x ↔ domain sp A Φ Φ.tree x))
    (hz : ∀ l ∈ A.locks, ¬ Extends Φ z l.target) :
    ∀ l, l ∈ live sp B Φ t ↔ l ∈ live sp A Φ t := by
  classical
  have hp : ∀ l ∈ A.locks, (fun x => domain sp B Φ Φ.tree x ∧ Extends Φ x l.target) =
      (fun x => domain sp A Φ Φ.tree x ∧ Extends Φ x l.target) := by
    intro l hl'
    funext x
    by_cases hx : x = z
    · subst hx
      exact propext ⟨fun h => (hz l hl' h.2).elim, fun h => (hz l hl' h.2).elim⟩
    · exact propext (and_congr_left fun _ => hd x hx)
  intro l
  unfold live
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    have ha' := (hl a).mp ha
    exact ⟨a, ha', by rw [← hp a ha']; exact he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (hl a).mpr ha, by rw [hp a ha]; exact he⟩

/-- The anchor of equal live lock members is equal. -/
theorem anchor_of_mem {A B : State sp.n} (h : ∀ l, l ∈ live sp B Φ t ↔ l ∈ live sp A Φ t) :
    anchor sp B Φ t = anchor sp A Φ t :=
  anchor_congr fun _ => ⟨fun ⟨l, hl, he⟩ => ⟨l, (h l).mp hl, he⟩,
    fun ⟨l, hl, he⟩ => ⟨l, (h l).mpr hl, he⟩⟩

/-- Unlock maps each live lock by a rule that reads only the frame, the time, the declaration and
the batch, so equal live lock members give equal unlocked lock members. -/
theorem unlock_mem_congr {A B : State sp.n} (h : ∀ l, l ∈ live sp B Φ t ↔ l ∈ live sp A Φ t)
    (V : Declaration sp.n Node) (batch : Nat) :
    ∀ l, l ∈ (unlock sp B Φ t V batch).locks ↔ l ∈ (unlock sp A Φ t V batch).locks := by
  classical
  intro l
  unfold unlock
  simp only [List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, (h a).mp ha, he⟩, fun ⟨a, ha, he⟩ => ⟨a, (h a).mpr ha, he⟩⟩

/-- Unlock keeps the held envelopes and samples. -/
theorem unlock_holds (A : State sp.n) (V : Declaration sp.n Node) (batch : Nat) :
    (unlock sp A Φ t V batch).holds = A.holds ∧ (unlock sp A Φ t V batch).sampled = A.sampled := by
  unfold unlock
  exact ⟨rfl, rfl⟩

/-- Entries the predicate rejects in front of a list do not move the stamp. -/
theorem stamp_append_of_not {α : Type} {es L : List (α × Time)} {p : α → Prop}
    (hes : ∀ e ∈ es, ¬ p e.1) : State.stamp (es ++ L) p = State.stamp L p := by
  classical
  unfold State.stamp
  rw [List.foldl_append]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ite_eq_right_of_eq_false _ _ (eq_false (hes e List.mem_cons_self))]
    exact ih fun e h => hes e (List.mem_cons_of_mem _ h)

section Agree

variable {A B : State sp.n} {Xr : Nat}
  (hE : ∃ es, B.envelopes = es ++ A.envelopes ∧ ∀ e ∈ es, e.1.root = Xr)
  (hblk : B.blocks = A.blocks)

include hE hblk in
/-- **Target stamps ignore new envelopes of root `Xr` except at `⟨Xr, FULL⟩`.** -/
theorem targetStamp_agree (x : Node) (hx : x ≠ ⟨Xr, .full⟩) :
    B.targetStamp x = A.targetStamp x := by
  classical
  obtain ⟨es, he, hes⟩ := hE
  unfold State.targetStamp
  rw [hblk]
  dsimp only
  split
  · rename_i hfull
    congr 1
    rw [he]
    refine stamp_append_of_not fun e he' => ?_
    rintro ⟨C, u, hC, hr, hb⟩
    apply hx
    have : x.root = Xr := hr.symm.trans (hb.2.2.1.symm.trans (hes e he'))
    cases x
    simp_all
  · rfl

include hE in
/-- Held envelopes agree away from root `Xr`. -/
theorem holds_agree (P : Envelope sp.n) (hP : P.root ≠ Xr) : B.holds P ↔ A.holds P := by
  obtain ⟨es, he, hes⟩ := hE
  unfold State.holds
  rw [he]
  simp only [List.mem_append]
  constructor
  · rintro ⟨u, h | h⟩
    · exact (hP (hes _ h)).elim
    · exact ⟨u, h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, Or.inr h⟩

end Agree

/-- A merged declaration reads the resolution test only at votes of its slot. -/
theorem merge_congr {n : Nat} {α : Type} (base : Declaration n α) (slot : Nat)
    (decls : List (Declaration n α)) (va : Ballot n α → Prop) {r₁ r₂ : Ballot n α → Prop}
    (h : ∀ v, v.slot = slot → (r₁ v ↔ r₂ v)) :
    base.merge slot decls va r₁ = base.merge slot decls va r₂ := by
  classical
  unfold Declaration.merge
  induction decls generalizing base with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 2
    congr 1
    apply Finset.filter_congr
    intro v hv
    exact h v (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2.1

section Agree

variable {A B : State sp.n} {Xr : Nat}
  (hE : ∃ es, B.envelopes = es ++ A.envelopes ∧ ∀ e ∈ es, e.1.root = Xr)
  (hblk : B.blocks = A.blocks)
  (hX : ∀ C ∈ Φ.tree, C.root = Xr → sp.slot t ≤ C.slot)

include hE hblk hX in
/-- Vote stamps of earlier slots ignore new envelopes of root `Xr`. -/
theorem headStamp_agree (v : HeadVote sp.n) (hv : v.slot < sp.slot t) :
    B.headStamp Φ v = A.headStamp Φ v := by
  classical
  unfold State.headStamp
  by_cases hz : v.target = ⟨Xr, .full⟩
  · have hno : ¬ ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ v.slot ∧
        (C.slot = v.slot → v.target.status = .pending) := by
      rintro ⟨C, hC, hr, hle, -⟩
      rw [hz] at hr
      have := hX C hC hr
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hno), ite_eq_right_of_eq_false _ _ (eq_false hno)]
  · split
    · exact targetStamp_agree hE hblk _ hz
    · rfl

include hE hblk hX in
/-- **The voter's views ignore new envelopes of root `Xr`.** -/
theorem views_agree (hh : B.heads = A.heads) (hdec : B.declarations = A.declarations)
    (hrc : B.proposalReceipts = A.proposalReceipts) :
    views sp B Φ t false = views sp A Φ t false := by
  classical
  have hu : ∀ C, uniqueProposal sp B Φ (sp.slot t) C = uniqueProposal sp A Φ (sp.slot t) C := by
    intro C; unfold uniqueProposal; rw [hrc]
  unfold views
  dsimp only
  split
  · rfl
  · rename_i h0
    have hview : B.headView Φ (sp.slot t - 1) (Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze sp (sp.slot t))) = A.headView Φ (sp.slot t - 1)
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t))) :=
      State.headView_congr hh fun e _ hs => headStamp_agree hE hblk hX _ (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hview, hblk, hdec, hh]
    simp only [hu]
    exact merge_congr _ _ _ _ fun v hv => by
      rw [headStamp_agree hE hblk hX v (by omega)]

end Agree

end Consensus.EpbsGoldilocks.AC

end

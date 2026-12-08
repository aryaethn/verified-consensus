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
theorem unlock_holds_sampled (A : State sp.n) (V : Declaration sp.n Node) (batch : Nat) :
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
theorem headStamp_agree (v : HeadVote sp.n) (hv : v.slot ≤ sp.slot t) :
    B.headStamp Φ v = A.headStamp Φ v := by
  classical
  unfold State.headStamp
  by_cases hz : v.target = ⟨Xr, .full⟩
  · have hno : ¬ ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ v.slot ∧
        (C.slot = v.slot → v.target.status = .pending) := by
      rintro ⟨C, hC, hr, hle, hpend⟩
      rw [hz] at hr hpend
      have := hX C hC hr
      cases hpend (by omega)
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

section Payload

variable {A B : State sp.n} {Xr : Nat}
  (hE : ∃ es, B.envelopes = es ++ A.envelopes ∧ ∀ e ∈ es, e.1.root = Xr)
  (hO : ∃ os, B.observations = os ++ A.observations ∧ ∀ o ∈ os, o.1.root = Xr)

include hO in
/-- Samples agree away from root `Xr`. -/
theorem sampled_agree (P : Envelope sp.n) (hP : P.root ≠ Xr) : B.sampled P ↔ A.sampled P := by
  obtain ⟨os, ho, hos⟩ := hO
  unfold State.sampled
  rw [ho]
  simp only [List.mem_append]
  constructor
  · rintro ⟨u, h | h⟩
    · exact (hP (hos _ h)).elim
    · exact ⟨u, h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, Or.inr h⟩

include hE hO in
/-- Payload readiness agrees for beacons of another root. -/
theorem ready_agree (C : Beacon sp.n) (hC : C.root ≠ Xr) :
    ReadyPayload C B.holds B.sampled id ↔ ReadyPayload C A.holds A.sampled id := by
  unfold ReadyPayload
  refine exists_congr fun P => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hP : P.root ≠ Xr := h2.2.2.1 ▸ hC
    exact ⟨(holds_agree hE P hP).mp h1, h2, (sampled_agree hO P hP).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hP : P.root ≠ Xr := h2.2.2.1 ▸ hC
    exact ⟨(holds_agree hE P hP).mpr h1, h2, (sampled_agree hO P hP).mpr h3⟩

include hE hO in
/-- **The walk domain agrees away from `⟨Xr, FULL⟩`.** -/
theorem domain_agree (S : Set (Beacon sp.n)) (x : Node) (hx : x ≠ ⟨Xr, .full⟩) :
    domain sp B Φ S x ↔ domain sp A Φ S x := by
  have hr : ∀ C : Beacon sp.n, C.root = x.root → x.status = .full → C.root ≠ Xr := by
    intro C hC hf he
    apply hx
    cases x
    simp_all
  unfold domain
  constructor
  · rintro ⟨C, hC, hrC, h | ⟨h1, h2⟩⟩
    · exact ⟨C, hC, hrC, Or.inl h⟩
    · exact ⟨C, hC, hrC, Or.inr ⟨fun hf => (ready_agree hE hO C (hr C hrC hf)).mp (h1 hf), h2⟩⟩
  · rintro ⟨C, hC, hrC, h | ⟨h1, h2⟩⟩
    · exact ⟨C, hC, hrC, Or.inl h⟩
    · exact ⟨C, hC, hrC, Or.inr ⟨fun hf => (ready_agree hE hO C (hr C hrC hf)).mpr (h1 hf), h2⟩⟩

include hE hO in
/-- Fresh FULL readiness agrees away from `⟨Xr, FULL⟩`. -/
theorem freshFullReady_agree (hblk : B.blocks = A.blocks)
    (hrc : B.proposalReceipts = A.proposalReceipts) (s : Nat) (x : Node)
    (hx : x ≠ ⟨Xr, .full⟩) : freshFullReady sp B Φ s x ↔ freshFullReady sp A Φ s x := by
  obtain ⟨es, he, hes⟩ := hE
  obtain ⟨os, ho, hos⟩ := hO
  have hfb : ∀ C, fullBound sp B Φ s C ↔ fullBound sp A Φ s C := by
    intro C; unfold fullBound uniqueProposal; rw [hrc]
  unfold freshFullReady
  refine forall_congr' fun C => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hxC => ?_
  have hC : C.root ≠ Xr := by
    intro h; apply hx; rw [hxC, h]
  rw [hfb, hblk, he, ho]
  refine or_congr_right (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨e, hem, hb, hlt, o, hom, hpo, hlo⟩
    rcases List.mem_append.mp hem with hem | hem
    · exact (hC (hb.2.2.1 ▸ hes e hem)).elim
    rcases List.mem_append.mp hom with hom | hom
    · have := hos o hom
      rw [hpo] at this
      exact (hC this).elim
    exact ⟨e, hem, hb, hlt, o, hom, hpo, hlo⟩
  · rintro ⟨e, hem, hb, hlt, o, hom, hpo, hlo⟩
    exact ⟨e, List.mem_append_right _ hem, hb, hlt, o, List.mem_append_right _ hom, hpo, hlo⟩

end Payload

/-- The beacon a node names is in the frame, or is the finalized root. -/
theorem beacon_mem_of_F (hF : Φ.F ∈ Φ.tree) (x : Node) : beacon sp Φ x ∈ Φ.tree := by
  classical
  unfold beacon
  split
  · rename_i h; exact h.choose_spec.1
  · exact hF

/-- **The voter's HEAD walk ignores new envelopes and samples of a beacon of its slot.** Two
states agree on the pool, declarations, blocks, proposal receipts, PTC pool and live lock members;
the second adds only envelopes and observations of root `Xr`, every frame block of that root is
at least the walk's slot, and no unlocked target reaches `⟨Xr, FULL⟩`. Then the walk heads are
equal. -/
theorem walk_head_agree {A B : State sp.n} {Xr : Nat}
    (hE : ∃ es, B.envelopes = es ++ A.envelopes ∧ ∀ e ∈ es, e.1.root = Xr)
    (hO : ∃ os, B.observations = os ++ A.observations ∧ ∀ o ∈ os, o.1.root = Xr)
    (hblk : B.blocks = A.blocks) (hh : B.heads = A.heads) (hdec : B.declarations = A.declarations)
    (hrc : B.proposalReceipts = A.proposalReceipts) (hptc : B.ptc = A.ptc)
    (hX : ∀ C ∈ Φ.tree, C.root = Xr → sp.slot t ≤ C.slot) (hF : Φ.F ∈ Φ.tree)
    (hlive : ∀ l, l ∈ live sp B Φ t ↔ l ∈ live sp A Φ t)
    (hzU : ∀ l ∈ (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)).locks,
      ¬ Extends Φ ⟨Xr, .full⟩ l.target) :
    (walk sp B Φ t false).2.1 = (walk sp A Φ t false).2.1 := by
  classical
  have hV := views_agree hE hblk hX hh hdec hrc
  have hUmem := unlock_mem_congr (Φ := Φ) (t := t) hlive (views sp A Φ t false) (sp.slot t - 1)
  have hdU : ∀ x, x ≠ ⟨Xr, .full⟩ →
      (domain sp (unlock sp B Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ Φ.tree x ↔
        domain sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ Φ.tree x) := by
    intro x hx
    have h1 : domain sp (unlock sp B Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ Φ.tree =
        domain sp B Φ Φ.tree := by
      funext y; unfold domain; rw [(unlock_holds_sampled B _ _).1, (unlock_holds_sampled B _ _).2]
    have h2 : domain sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ Φ.tree =
        domain sp A Φ Φ.tree := by
      funext y; unfold domain; rw [(unlock_holds_sampled A _ _).1, (unlock_holds_sampled A _ _).2]
    rw [h1, h2]
    exact domain_agree hE hO _ x hx
  have ha : anchor sp (unlock sp B Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t =
      anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t :=
    anchor_of_mem (live_mem_congr hUmem hdU hzU)
  have hsc : splitCount sp B Φ (sp.slot t) false = splitCount sp A Φ (sp.slot t) false := by
    funext C; unfold splitCount fullBound uniqueProposal; rw [hptc, hrc]
  have hS : {C ∈ Φ.tree | B.targetStamp ⟨C.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ D ∈ Φ.tree, D.slot = sp.slot t ∧ Φ.Anc C D} =
      {C ∈ Φ.tree | A.targetStamp ⟨C.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ D ∈ Φ.tree, D.slot = sp.slot t ∧ Φ.Anc C D} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [targetStamp_agree hE hblk _ (by intro h; cases h)]
  unfold walk
  simp only [Bool.false_eq_true, ↓reduceIte, false_or]
  rw [hV, ha, hsc, hS]
  refine headWalk_congr (Xr := Xr) ?_ ?_ hX _ _ _ ?_
  · intro x hx
    have he : (⟨x.root, .empty⟩ : Node) ≠ ⟨Xr, .full⟩ := by simp
    simp only [domain_agree hE hO _ x hx, domain_agree hE hO _ _ he,
      targetStamp_agree hE hblk x hx, freshFullReady_agree hE hO hblk hrc _ x hx]
  · intro C hC
    unfold FullHeld
    refine exists_congr fun P => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(holds_agree hE P (h2.2.2.1 ▸ hC)).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(holds_agree hE P (h2.2.2.1 ▸ hC)).mpr h1, h2⟩
  · intro hr
    exact hX _ (beacon_mem_of_F hF _) hr

/-- Readiness of a walk head for an early HEAD: every FULL ancestor sampled before the deadline. -/
def HeadReady (A : State sp.n) (Φ : Frame sp.n) (t : Time) (H : Node) : Prop :=
  ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ H → ReadyPayload C A.holds
    (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ, (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id

/-- **When a HEAD attempt emits.** It emits nothing exactly when it is not joined, already voted,
past the deadline, early without a ready current-slot head, or not seated. -/
theorem tryHead_nil_iff (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    (tryHead sp A Φ t self).2 = [] ↔
      (¬ joined sp A t ∨ A.voted = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t) ∨
      (t < sp.ts (sp.slot t) + sp.Δ ∧ (sp.slot t = 0 ∨
        (walk sp A Φ t false).2.2.head.slot ≠ sp.slot t ∨
        ¬ HeadReady A Φ t (walk sp A Φ t false).2.1)) ∨ ¬ A.mayHead (sp.slot t) = true := by
  classical
  unfold tryHead HeadReady
  dsimp only
  generalize walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  by_cases h1 : ¬ joined sp A t ∨ A.voted = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : t < sp.ts (sp.slot t) + sp.Δ ∧ (sp.slot t = 0 ∨ d.head.slot ≠ sp.slot t ∨
      ¬ ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ H → ReadyPayload C A.holds
        (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ, (⟨p.slot, p.root, p.payload⟩, u) ∈
          A.observations) id)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact ⟨fun _ => Or.inr (Or.inl h2), fun _ => rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
  by_cases h3 : A.mayHead (sp.slot t) = true
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr h3))]
    simp only [List.cons_ne_nil, false_iff]
    rintro (h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h h3
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
    exact ⟨fun _ => Or.inr (Or.inr h3), fun _ => rfl⟩

/-- An optimistic step changes only tallies, locks and the record. -/
theorem optimistic_fields (A : State sp.n) :
    let O := optimistic sp A Φ t
    O.heads = A.heads ∧ O.declarations = A.declarations ∧ O.blocks = A.blocks ∧
      O.proposalReceipts = A.proposalReceipts ∧ O.ptc = A.ptc ∧ O.envelopes = A.envelopes ∧
      O.observations = A.observations ∧ O.restartTime = A.restartTime ∧ O.voted = A.voted ∧
      O.mayHead = A.mayHead := by
  classical
  unfold optimistic record
  dsimp only
  split_ifs <;> split <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The walk's duty head is the beacon of its walk head. -/
theorem walk_head_beacon (A : State sp.n) (Φ : Frame sp.n) (t : Time) (p : Bool) :
    (walk sp A Φ t p).2.2.head = beacon sp Φ (walk sp A Φ t p).2.1 := by
  unfold walk; rfl

/-- Receiving an envelope adds at most that envelope and its payload stamp, receiving a sample
nothing, and neither changes anything else. -/
theorem receive_payload (A : State sp.n) (t : Time) (m : Message sp.n)
    (hm : (∃ E, m = .envelope E) ∨ ∃ o, m = .observation o) :
    let R := receive sp A t m
    R.heads = A.heads ∧ R.declarations = A.declarations ∧ R.blocks = A.blocks ∧
      R.proposalReceipts = A.proposalReceipts ∧ R.ptc = A.ptc ∧ R.locks = A.locks ∧
      R.restartTime = A.restartTime ∧ R.voted = A.voted ∧ R.mayHead = A.mayHead ∧
      (∃ es, R.envelopes = es ++ A.envelopes ∧ ∀ e ∈ es, ∃ E, m = .envelope E ∧ e.1 = E) ∧
      (∃ os, R.observations = os ++ A.observations ∧
        ∀ o ∈ os, ∃ E, m = .envelope E ∧ o.1 = ⟨E.slot, E.root, E.payload⟩) := by
  classical
  rcases hm with ⟨E, rfl⟩ | ⟨o, rfl⟩
  · dsimp only [receive]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl, fun _ h => by cases h⟩,
        ⟨[], rfl, fun _ h => by cases h⟩⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨[(E, t)], rfl, fun e h => ⟨E, rfl, by rw [List.mem_singleton.mp h]⟩⟩, ?_⟩
      split
      · exact ⟨[], rfl, fun _ h => by cases h⟩
      · exact ⟨[(⟨E.slot, E.root, E.payload⟩, t)], rfl,
          fun x h => ⟨E, rfl, by rw [List.mem_singleton.mp h]⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨[], rfl, fun _ h => by cases h⟩,
      ⟨[], rfl, fun _ h => by cases h⟩⟩

/-- **A payload message for a current-slot beacon on a settled state casts no HEAD.** Let the
previous AC call have left `A₀ = optimistic R` with a HEAD attempt that emitted nothing. Receiving
an envelope or sample of root `Xr` (every frame block of that root at least the slot), when no
written or unlocked target and no walk head reaches `⟨Xr, FULL⟩`, gives a HEAD attempt that again
emits nothing. -/
theorem payload_message_quiet (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hF : Φ.F ∈ Φ.tree) {R : State sp.n} (hR : LockChain Φ R) (self : Fin sp.n) {Xr : Nat}
    (m : Message sp.n)
    (hm : (∃ E : Envelope sp.n, m = .envelope E ∧ E.root = Xr) ∨
      ∃ o : SampleObs, m = .observation o ∧ o.root = Xr)
    (hX : ∀ C ∈ Φ.tree, C.root = Xr → sp.slot t ≤ C.slot)
    (hz : ∀ l ∈ (optimistic sp R Φ t).locks, ¬ Extends Φ ⟨Xr, .full⟩ l.target)
    (hzU : ∀ l ∈ (unlock sp (optimistic sp R Φ t) Φ t (views sp (optimistic sp R Φ t) Φ t false)
      (sp.slot t - 1)).locks, ¬ Extends Φ ⟨Xr, .full⟩ l.target)
    (hH : ∀ C ∈ Φ.tree, C.root = Xr →
      ¬ Extends Φ ⟨C.root, .full⟩ (walk sp (optimistic sp R Φ t) Φ t false).2.1)
    (hset : (tryHead sp (optimistic sp R Φ t) Φ t self).2 = []) :
    (tryHead sp (optimistic sp (receive sp (optimistic sp R Φ t) t m) Φ t) Φ t self).2 = [] := by
  classical
  set A₀ := optimistic sp R Φ t with hA₀
  set B₁ := receive sp A₀ t m with hB₁
  set A₂ := optimistic sp B₁ Φ t with hA₂
  obtain ⟨f0h, f0d, f0b, f0r, f0p, f0e, f0o, f0rt, f0v, f0m⟩ :=
    optimistic_fields (Φ := Φ) (t := t) R
  obtain ⟨f2h, f2d, f2b, f2r, f2p, f2e, f2o, f2rt, f2v, f2m⟩ :=
    optimistic_fields (Φ := Φ) (t := t) B₁
  have hm' : (∃ E, m = .envelope E) ∨ ∃ o, m = .observation o := by
    rcases hm with ⟨E, h, -⟩ | ⟨o, h, -⟩
    · exact Or.inl ⟨E, h⟩
    · exact Or.inr ⟨o, h⟩
  obtain ⟨rh, rd, rb, rr, rp, rl, rrt, rv, rm, ⟨es, hes, hesm⟩, ⟨os, hos, hosm⟩⟩ :=
    receive_payload A₀ t m hm'
  have hesX : ∀ e ∈ es, e.1.root = Xr := by
    intro e he
    obtain ⟨E, hmE, heE⟩ := hesm e he
    rcases hm with ⟨E', h, hr⟩ | ⟨o, h, -⟩
    · rw [hmE] at h; cases h; rw [heE]; exact hr
    · rw [hmE] at h; cases h
  have hosX : ∀ o ∈ os, o.1.root = Xr := by
    intro o ho
    obtain ⟨E, hmE, hoE⟩ := hosm o ho
    rcases hm with ⟨E', h, hr⟩ | ⟨o', h, -⟩
    · rw [hmE] at h; cases h; rw [hoE]; exact hr
    · rw [hmE] at h; cases h
  -- B₁ against R, for the optimistic re-run.
  have hER : ∃ es, B₁.envelopes = es ++ R.envelopes ∧ ∀ e ∈ es, e.1.root = Xr :=
    ⟨es, by rw [hes, f0e], hesX⟩
  have hOR : ∃ os, B₁.observations = os ++ R.observations ∧ ∀ o ∈ os, o.1.root = Xr :=
    ⟨os, by rw [hos, f0o], hosX⟩
  have hdR : ∀ x, x ≠ ⟨Xr, .full⟩ →
      (domain sp B₁ Φ Φ.tree x ↔ domain sp R Φ Φ.tree x) :=
    fun x hx => domain_agree hER hOR _ x hx
  have hVR : B₁.headView Φ (sp.slot t) ⊤ = R.headView Φ (sp.slot t) ⊤ :=
    State.headView_congr (by rw [rh, f0h]) fun e _ hs =>
      headStamp_agree hER (by rw [rb, f0b]) hX _ hs.le
  have hlive : ∀ l, l ∈ live sp A₂ Φ t ↔ l ∈ live sp A₀ Φ t :=
    optimistic_rerun hTree hRoot hAnch hR rl hdR hz (by rw [rrt, f0rt]) hVR
  -- A₂ against A₀, for the walk.
  have hE2 : ∃ es, A₂.envelopes = es ++ A₀.envelopes ∧ ∀ e ∈ es, e.1.root = Xr :=
    ⟨es, by rw [f2e, hes], hesX⟩
  have hO2 : ∃ os, A₂.observations = os ++ A₀.observations ∧ ∀ o ∈ os, o.1.root = Xr :=
    ⟨os, by rw [f2o, hos], hosX⟩
  have hwalk : (walk sp A₂ Φ t false).2.1 = (walk sp A₀ Φ t false).2.1 :=
    walk_head_agree hE2 hO2 (by rw [f2b, rb]) (by rw [f2h, rh]) (by rw [f2d, rd])
      (by rw [f2r, rr]) (by rw [f2p, rp]) hX hF hlive hzU
  have hhead : (walk sp A₂ Φ t false).2.2.head = (walk sp A₀ Φ t false).2.2.head := by
    rw [walk_head_beacon, walk_head_beacon, hwalk]
  have hready : HeadReady A₂ Φ t (walk sp A₂ Φ t false).2.1 ↔
      HeadReady A₀ Φ t (walk sp A₀ Φ t false).2.1 := by
    rw [hwalk]
    unfold HeadReady
    refine forall_congr' fun C => forall_congr' fun hC => forall_congr' fun hext => ?_
    have hCr : C.root ≠ Xr := fun h => hH C hC h hext
    unfold ReadyPayload
    refine exists_congr fun P => ?_
    have obs : ∀ P : Envelope sp.n, P.root ≠ Xr →
        ((∃ u < sp.ts (sp.slot t) + sp.Δ, (⟨P.slot, P.root, P.payload⟩, u) ∈ A₂.observations) ↔
          ∃ u < sp.ts (sp.slot t) + sp.Δ, (⟨P.slot, P.root, P.payload⟩, u) ∈ A₀.observations) := by
      intro P hP
      obtain ⟨os', ho', hos'⟩ := hO2
      rw [ho']
      simp only [List.mem_append]
      constructor
      · rintro ⟨u, hu, h | h⟩
        · exact (hP (hos' _ h)).elim
        · exact ⟨u, hu, h⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨u, hu, Or.inr h⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hP : P.root ≠ Xr := h2.2.2.1 ▸ hCr
      exact ⟨(holds_agree hE2 P hP).mp h1, h2, (obs P hP).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      have hP : P.root ≠ Xr := h2.2.2.1 ▸ hCr
      exact ⟨(holds_agree hE2 P hP).mpr h1, h2, (obs P hP).mpr h3⟩
  have hj : joined sp A₂ t ↔ joined sp A₀ t := by
    unfold joined; rw [f2rt, rrt]
  rw [tryHead_nil_iff] at hset ⊢
  rw [hhead, f2v, rv, f2m, rm, hj]
  rw [← hready] at hset
  exact hset

end Consensus.EpbsGoldilocks.AC

end

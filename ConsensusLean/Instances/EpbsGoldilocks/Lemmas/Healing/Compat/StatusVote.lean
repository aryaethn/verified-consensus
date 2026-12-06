module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint

/-! # A HEAD vote above a carried split takes the carried status

The frame-level step of the status carry (`StatusCarryStep`, StatusCarry.lean), the refined
analogue of `tryHead_target_extends` (NextComparable.lean) and of stock
Goldilocks/Lemmas/Growing/Healing/Clean/FastVotes.lean:136-138. A voter of a slot at least two
after `B` whose HEAD names a node above `⟨B, PENDING⟩` names a node above `⟨B, st⟩` when:

* the walk's anchor is not above `⟨B, PENDING⟩`, is `⟨B, PENDING⟩`, or is already above `⟨B, st⟩`,
  and `⟨B, st⟩` is in the walk domain (the walk records both in its tally);
* the walk's beacon votes carry a cover for `st` (`chooseStatus_of_carried_cover`);
* every FULL edge at or below `⟨B, st⟩` was sampled before the HEAD deadline, so the readiness
  retreat of `AC.tryHead` (Spec/AC.lean:289-295) stops at or above `⟨B, st⟩`.

The walk passes `B` undecided (`headWalk_through`) and the cover elects `st` there. Stock has no
statuses: there the beacon carry alone gives the vote. -/

public section

namespace Consensus.EpbsGoldilocks

open AC

variable {n : Nat} {Φ : Frame n}

/-- **The siblings `⟨B, FULL⟩` and `⟨B, EMPTY⟩` have no common refined descendant.** -/
theorem extends_full_not_empty (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {B : Beacon n} (hB : B ∈ Φ.tree) :
    ∀ x, Extends Φ ⟨B.root, .full⟩ x → ¬ Extends Φ ⟨B.root, .empty⟩ x := by
  have up : ∀ {i j : Status}, i ≠ .pending → i ≠ j → ¬ Extends Φ ⟨B.root, i⟩ ⟨B.root, j⟩ := by
    intro i j hi hij h
    rcases root_or_slot_lt hRoot h hB rfl with ⟨-, hp | he⟩ | ⟨C, hC, hCr, hlt⟩
    · exact hi hp
    · exact hij (congrArg Node.status he)
    · obtain rfl := hRoot hC hB hCr
      exact lt_irrefl _ hlt
  intro x hf he
  rcases extends_total hRoot hf he with h | h
  · exact up (by simp) (by simp) h
  · exact up (by simp) (by simp) h

/-- Presenting a node only renames a PENDING node to its EMPTY child, so a PENDING ancestor of
the presented node is an ancestor of the node. -/
theorem extends_of_present {x y : Node} (hy : y.status = .pending) {keep : Bool}
    (h : Extends Φ y (present x keep)) : Extends Φ y x := by
  unfold present at h
  by_cases hc : x.status = .pending ∧ !keep
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    rcases h.cases_tail with he | ⟨c, hc', he⟩
    · rw [← he] at hy; cases hy
    · obtain ⟨C, -, hCr, he | he⟩ := he
      · have h1 : c.root = x.root := hCr.symm.trans he.2.1.symm
        have h2 : c.status = x.status := he.1.trans hc.1.symm
        have : c = x := by
          obtain ⟨cr, cs⟩ := c; obtain ⟨xr, xs⟩ := x
          dsimp only at h1 h2; subst h1; subst h2; rfl
        exact this ▸ hc'
      · cases he.1
  · rwa [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h

/-- `headWalk_through` with the elected status named. -/
theorem headWalk_through_eq (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a : Node}
    {s : Nat} {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {B : Beacon n} (hB : B ∈ Φ.tree) (fuel : Nat) (X : Beacon n)
    (i : Status) (hX : X ∈ Φ.tree) (hbelow : ¬ Extends Φ ⟨B.root, .pending⟩ ⟨X.root, i⟩)
    (hpass : Extends Φ ⟨B.root, .pending⟩ (headWalk Φ a s H P V dom held id fuel X i)) {st : Status}
    (hst : chooseStatus Φ a s B H (P B) dom held id V = st) :
    Extends Φ ⟨B.root, st⟩ (headWalk Φ a s H P V dom held id fuel X i) :=
  hst ▸ headWalk_through hRoot hB fuel X i hX hbelow hpass

variable {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The voter's walk head above `⟨B, PENDING⟩` is above `⟨B, st⟩`.** -/
theorem walk_status_extends (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hs : B.slot + 2 ≤ sp.slot t)
    (full : Bool)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (¬ Extends Φ ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
        Extends Φ ⟨B.root, if full then .full else .empty⟩ a) ∧
      d ⟨B.root, if full then .full else .empty⟩)
    (S K : Finset (Fin sp.n)) (hSK : S ⊆ K)
    (hVK : (views sp A Φ t false).participants ⊆ K)
    (hCarry : ∀ i ∈ S, 1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
      ∃ v ∈ (views sp A Φ t false).held, v.signer = i ∧
        v ∈ (views sp A Φ t false).support ∧
        Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hMargin : K.card + (S.filter fun i =>
        1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card).card < 2 * S.card)
    (hpass : Extends Φ ⟨B.root, .pending⟩ (walk sp A Φ t false).2.1) :
    Extends Φ ⟨B.root, if full then .full else .empty⟩ (walk sp A Φ t false).2.1 := by
  classical
  unfold walk at hWalk hpass ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hWalk hpass ⊢
  obtain ⟨hAnc, hDom⟩ := hWalk _ _ rfl
  generalize unlock sp A Φ t _ _ = U at hAnc hDom hpass ⊢
  obtain ⟨hX, hXr⟩ := AC.beacon_spec sp Φ (anchor_root (A := U) (t := t) hF)
  have ha : (⟨(beacon sp Φ (anchor sp U Φ t)).root, (anchor sp U Φ t).status⟩ : Node) =
      anchor sp U Φ t := by rw [hXr]
  have key : ∀ dom : Node → Prop, dom ⟨B.root, if full then .full else .empty⟩ →
      chooseStatus Φ (anchor sp U Φ t) (sp.slot t) B (views sp A Φ t false)
        (splitCount sp A Φ (sp.slot t) false B) dom A.holds id (views sp A Φ t false) =
        if full then .full else .empty := fun dom hd =>
    chooseStatus_of_carried_cover hs full S K hSK hVK hCarry (extends_full_not_empty hRoot hB)
      hd hMargin
  rcases hAnc with hbelow | hat | habove
  · rw [← ha] at hbelow
    exact headWalk_through_eq hRoot hB _ _ _ hX hbelow hpass (key _ hDom)
  · have hb : beacon sp Φ (anchor sp U Φ t) = B := hRoot hX hB (hXr.trans (congrArg Node.root hat))
    have hst : (anchor sp U Φ t).status = .pending := congrArg Node.status hat
    rw [hb, hst]
    exact headWalk_status_at hB (key _ hDom) _
  · refine habove.trans ((congrArg (fun y => Extends Φ y _) ha).mp ?_)
    exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hX

/-- **A HEAD vote above `⟨B, PENDING⟩` is above `⟨B, st⟩`** (the refined step of the status
carry; see the module docstring). -/
theorem tryHead_target_status (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hs : B.slot + 2 ≤ sp.slot t) (full : Bool)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      (¬ Extends Φ ⟨B.root, .pending⟩ a ∨ a = ⟨B.root, .pending⟩ ∨
        Extends Φ ⟨B.root, if full then .full else .empty⟩ a) ∧
      d ⟨B.root, if full then .full else .empty⟩)
    (S K : Finset (Fin sp.n)) (hSK : S ⊆ K)
    (hVK : (views sp A Φ t false).participants ⊆ K)
    (hCarry : ∀ i ∈ S, 1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card ∨
      ∃ v ∈ (views sp A Φ t false).held, v.signer = i ∧
        v ∈ (views sp A Φ t false).support ∧
        Extends Φ ⟨B.root, if full then .full else .empty⟩ v.target)
    (hMargin : K.card + (S.filter fun i =>
        1 < ((views sp A Φ t false).held.filter fun v => v.signer = i).card).card < 2 * S.card)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨B.root, if full then .full else .empty⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨B.root, .pending⟩ a.target →
      Extends Φ ⟨B.root, if full then .full else .empty⟩ a.target := by
  classical
  have hstep := walk_status_extends hRoot hF hB hs full hWalk S K hSK hVK hCarry hMargin
  have hHr := walk_root_mem A Φ t hF false
  have hBst : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨B.root, if full then .full else .empty⟩ :=
    hAnch _ ⟨B, hB, rfl⟩
  have hdom : ∃ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) ∧
      d ⟨B.root, if full then .full else .empty⟩ := ⟨_, _, rfl, (hWalk _ _ rfl).2⟩
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hstep hHr hdom ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hstep hHr hdom ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha hab
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only at hab ⊢
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds
    (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ, (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id
  let x := if ready H then H else (Confirmation.deepest Φ fun x =>
    Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root, .pending⟩
  -- the retreat is at or below the head
  have hxH : Extends Φ x H := by
    change Extends Φ (if ready H then H else _) H
    split
    · exact .refl
    · rcases hm : Confirmation.deepest Φ (fun x =>
          Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x H ∧ ready x) with _ | m
      · exact hAnch H hHr
      · exact (Confirmation.deepest_spec hm).1.2.1
  have hyroot : ∃ C ∈ Φ.tree,
      C.root = (present x ((beacon sp Φ x).slot == sp.slot t)).root := by
    obtain ⟨C, hC, hCr⟩ := root_of_extends ⟨B, hB, rfl⟩ hab
    exact ⟨C, hC, hCr.trans relabel_root⟩
  have hab' := extends_of_relabel hyroot (fun h => h.1) hab
  have hH := hstep ((extends_of_present (x := x) rfl hab').trans hxH)
  have hx := retreat_extends hTree hRoot hF (ready := ready) hBst hH hReady
  refine extends_relabel hRoot ⟨B, hB, rfl⟩ ?_
    (hx.trans (extends_present (root_of_extends ⟨B, hB, rfl⟩ hx) _)) fun h => h.1
  intro hp hr
  cases full
  · obtain ⟨a', d', hq, hd⟩ := hdom
    exact (hp.2 ⟨a', d', hq, Or.inl (hr ▸ hd)⟩).elim
  · simp

end Consensus.EpbsGoldilocks

end

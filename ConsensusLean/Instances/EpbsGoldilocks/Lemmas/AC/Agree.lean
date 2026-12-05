module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Model.SysLog

/-! # Agreement at a HEAD cast -/

set_option linter.style.longFile 1900

public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

private theorem present_pending {x : Node} {k : Bool} (h : (AC.present x k).status = .pending) :
    x.status = .pending ∧ k = true := by
  unfold AC.present at h
  dsimp only at h
  by_cases hx : x.status = .pending
  · refine ⟨hx, ?_⟩
    cases k
    · simp [hx] at h
    · rfl
  · rw [ite_eq_right (fun hc => hx hc.1)] at h
    exact absurd h hx

/-- Every HEAD emitted by `tryHead` names a non-PENDING status unless its target beacon
is of the vote's own slot. -/
theorem tryHead_status (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ v, e.msg = .head v →
      (AC.beacon sp Φ v.target).slot ≠ v.slot → v.target.status ≠ .pending := by
  classical
  intro e he v hv hs hp
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize AC.walk sp A Φ t false = w at he
  obtain ⟨U, H, d⟩ := w
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  simp only [Message.head.injEq] at hv
  subst hv
  obtain ⟨-, hk⟩ := present_pending hp
  exact hs (beq_iff_eq.1 hk)

theorem beacon_of_root {Φ : Frame sp.n} {B : Beacon sp.n} {x : Node}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hB : B ∈ Φ.tree) (hx : B.root = x.root) :
    AC.beacon sp Φ x = B := by
  classical
  unfold AC.beacon
  split
  · rename_i h
    exact hroot h.choose_spec.1 hB (h.choose_spec.2.trans hx.symm)
  · rename_i h
    exact (h ⟨B,hB,hx⟩).elim

private theorem headWalk_tip (Φ : Frame sp.n) (a : Node) (s : Nat)
    (heads votes : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop)
    (signed : Envelope sp.n → Prop) (fuel : Nat) (B : Beacon sp.n) (initial : Status)
    (hB : B ∈ Φ.tree) (hInitial : B.slot = s → initial = .pending) :
    let H := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    ∃ C ∈ Φ.tree, C.root = H.root ∧ (C.slot = s → H.status = .pending) := by
  classical
  induction fuel generalizing B initial with
  | zero =>
      rw [headWalk]
      exact ⟨B,hB,rfl,fun hs => by simp [hInitial hs, chooseStatus, hs]⟩
  | succ k ih =>
      let status := if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes
        else initial
      have hStatus : B.slot = s → status = .pending := by
        intro hs
        simp [status, hInitial hs, chooseStatus, hs]
      rw [headWalk]
      dsimp only
      generalize hstatus : (if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = status' at *
      split
      · rename_i h
        exact ih h.choose .pending h.choose_spec.1.1 (fun _ => rfl)
      · exact ⟨B,hB,rfl,fun hs => hstatus.symm.trans (hStatus hs)⟩

/-- A walk tip either keeps a refined starting status or names the status chosen at its
own beacon. -/
private theorem headWalk_tip_status (Φ : Frame sp.n) (a : Node) (s : Nat)
    (heads votes : Declaration sp.n Node) (ptc : Beacon sp.n → PtcCount sp.n) (dom : Node → Prop)
    (signed : Envelope sp.n → Prop) (fuel : Nat) (B : Beacon sp.n) (initial : Status)
    (hB : B ∈ Φ.tree) :
    let H := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    ∃ C ∈ Φ.tree, C.root = H.root ∧ ((C = B ∧ initial ≠ .pending ∧ H.status = initial) ∨
      H.status = chooseStatus Φ a s C heads (ptc C) dom signed id votes) := by
  classical
  induction fuel generalizing B initial with
  | zero =>
      rw [headWalk]
      by_cases hi : initial = .pending
      · exact ⟨B,hB,rfl,Or.inr (by simp [hi])⟩
      · exact ⟨B,hB,rfl,Or.inl ⟨rfl,hi,by simp [hi]⟩⟩
  | succ k ih =>
      rw [headWalk]
      dsimp only
      generalize hst : (if initial = .pending then
        chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = st
      split
      · rename_i h
        obtain ⟨C,hC,hr,hs⟩ := ih h.choose .pending h.choose_spec.1.1
        refine ⟨C,hC,hr,Or.inr ?_⟩
        rcases hs with ⟨_,hn,_⟩ | hs
        · exact (hn rfl).elim
        · exact hs
      · refine ⟨B,hB,rfl,?_⟩
        by_cases hi : initial = .pending
        · simp only [hi, ite_true] at hst
          exact Or.inr hst.symm
        · simp only [hi, ite_false] at hst
          exact Or.inl ⟨rfl,hi,hst.symm⟩

/-- The proposer's walk tip, read through its recorded tally: the tip beacon is the
header's parent, and its status is a refined anchor's status or the status chosen there. -/
theorem proposer_walk_tip_status (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree) {q : Tally sp.n}
    (hq : (AC.walk sp A Φ t true).1.tallies = q :: A.tallies) {a : Node} {dom : Node → Prop}
    (hd : q.walkDomain = some (a, dom)) :
    let w := AC.walk sp A Φ t true
    ∃ B ∈ Φ.tree, w.2.2.head = B ∧ w.2.1.root = B.root ∧
      ((B = AC.beacon sp Φ a ∧ a.status ≠ .pending ∧ w.2.1.status = a.status) ∨
        w.2.1.status = chooseStatus Φ a (sp.slot t) B q.heads
          (AC.splitCount sp A Φ (sp.slot t) true B) dom A.holds id) := by
  classical
  have key : ∃ a' dom', q.walkDomain = some (a', dom') ∧ q.heads = AC.views sp A Φ t true ∧
      (AC.walk sp A Φ t true).2.1 = headWalk Φ a' (sp.slot t) (AC.views sp A Φ t true)
        (AC.splitCount sp A Φ (sp.slot t) true) (AC.views sp A Φ t true) dom' A.holds id
        Φ.tree.ncard (AC.beacon sp Φ a') a'.status ∧
      (AC.walk sp A Φ t true).2.2.head = AC.beacon sp Φ (AC.walk sp A Φ t true).2.1 := by
    have he := (List.cons.inj hq).1
    subst he
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨a', dom', hd', hV, hw, hh⟩ := key
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
  dsimp only
  have hStart : AC.beacon sp Φ a' ∈ Φ.tree := by
    unfold AC.beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  obtain ⟨B,hB,hr,hs⟩ := headWalk_tip_status sp Φ a' (sp.slot t) _ _ _ _ _ _ _ _ hStart
  rw [← hw] at hr hs
  rw [hV]
  exact ⟨B,hB,hh.trans (beacon_of_root sp hroot hB hr),hr.symm,hs⟩

/-- The early gate admits only a current-slot walk tip, and never retreats it. If the
anchor is already at the current slot, it must itself still be PENDING. -/
theorem tryHead_early_target (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hEarly : t < sp.ts (sp.slot t) + sp.Δ)
    (hAnchor : let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
      (AC.beacon sp Φ a).slot = sp.slot t → a.status = .pending)
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2) {v : HeadVote sp.n}
    (hv : e.msg = .head v) :
    ∃ B ∈ Φ.tree, B.slot = v.slot ∧ v.target = ⟨B.root,.pending⟩ := by
  classical
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
  have hStart : AC.beacon sp Φ a ∈ Φ.tree := by
    unfold AC.beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  have hWalk : let w := AC.walk sp A Φ t false
      ∃ B ∈ Φ.tree, B.root = w.2.1.root ∧ (B.slot = sp.slot t → w.2.1.status = .pending) := by
    unfold AC.walk
    dsimp only [Bool.false_eq_true, ite_false]
    exact headWalk_tip sp Φ a _ _ _ _ _ _ _ _ _ hStart hAnchor
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  rcases hw : AC.walk sp A Φ t false with ⟨U, H, d⟩
  rw [hw] at hWalk he
  dsimp only at hWalk he
  obtain ⟨B, hB, hBr, hBs⟩ := hWalk
  have hd : d.head = AC.beacon sp Φ H := by
    exact (congrArg (fun w : State sp.n × Node × _ => w.2.2.head) hw).symm.trans
      (congrArg (AC.beacon sp Φ) (congrArg (fun w => w.2.1) hw))
  have hdb := hd.trans (beacon_of_root sp hroot hB hBr)
  split at he
  · cases he
  rename_i hgate
  have hwins := not_or.mp (not_or.mp (not_and.mp hgate hEarly)).2
  have hs : B.slot = sp.slot t := hdb ▸ Classical.not_not.mp hwins.1
  rw [ite_eq_left (Classical.not_not.mp hwins.2)] at he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hv
  exact ⟨B,hB,hs,by cases H; simp_all [AC.present]⟩

private theorem deepest_mem {Φ : Frame sp.n} {p : Node → Prop} {x : Node}
    (hx : Confirmation.deepest Φ p = some x) : p x := by
  unfold Confirmation.deepest at hx
  split at hx
  · rename_i h
    exact (Option.some.inj hx) ▸ h.choose_spec.1
  · cases hx

private theorem beacon_congr_root {Φ : Frame sp.n} {x y : Node} (h : x.root = y.root) :
    AC.beacon sp Φ x = AC.beacon sp Φ y := by
  obtain ⟨xr, xs⟩ := x
  obtain ⟨yr, ys⟩ := y
  dsimp only at h
  subst h
  rfl

/-- **A HEAD whose target beacon is of its slot names a PENDING target**, when the walk's anchor
is PENDING if of the current slot (as in `tryHead_early_target`; `anchor_pending_at_origin`
gives it from the locks) and every frame block is of the current slot or earlier. The target is
the walk tip, a ready refined ancestor of it, or the root's PENDING node, kept as is when its
beacon is of the slot (`present`); a non-PENDING node of the current slot has no child in the
frame, so it is not a strict ancestor of the tip. -/
theorem tryHead_target_pending (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hAnchor : let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
      (AC.beacon sp Φ a).slot = sp.slot t → a.status = .pending)
    (hslots : ∀ C ∈ Φ.tree, C.slot ≤ sp.slot t) :
    ∀ e ∈ (AC.tryHead sp A Φ t self).2, ∀ v, e.msg = .head v →
      (AC.beacon sp Φ v.target).slot = v.slot → v.target.status = .pending := by
  classical
  intro e he v hv hs
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
  have hStart : AC.beacon sp Φ a ∈ Φ.tree := by
    unfold AC.beacon
    split
    · rename_i h
      exact h.choose_spec.1
    · exact hF
  have hWalk : let w := AC.walk sp A Φ t false
      ∃ B ∈ Φ.tree, B.root = w.2.1.root ∧ (B.slot = sp.slot t → w.2.1.status = .pending) := by
    unfold AC.walk
    dsimp only [Bool.false_eq_true, ite_false]
    exact headWalk_tip sp Φ a _ _ _ _ _ _ _ _ _ hStart hAnchor
  -- a current-slot node with a pending status, or of an earlier slot, before the tip
  have key : ∀ y, Extends Φ y (AC.walk sp A Φ t false).2.1 →
      (AC.beacon sp Φ y).slot = sp.slot t → y.status = .pending := by
    intro y hy hys
    obtain ⟨B, hB, hBr, hBs⟩ := hWalk
    rcases hy.cases_head with h | ⟨z, hyz, -⟩
    · rw [h]
      exact hBs (by rw [← beacon_of_root sp hroot hB hBr, ← h]; exact hys)
    · by_contra hp
      obtain ⟨C, hC, hCy, hE | ⟨-, D, hD, -, hChild⟩⟩ := hyz
      · exact hp hE.1
      · have hCb : AC.beacon sp Φ y = C := beacon_of_root sp hroot hC hCy
        have := hChild.2.1
        have := hslots D hD
        rw [hCb] at hys
        omega
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  generalize hw : AC.walk sp A Φ t false = w at he key
  obtain ⟨U, H, d⟩ := w
  dsimp only at he key
  split at he
  · cases he
  split at he
  · cases he
  rw [List.mem_singleton] at he
  subst he
  cases hv
  dsimp only at hs ⊢
  have fin : ∀ x : Node, (AC.beacon sp Φ x).slot = sp.slot t → x.status = .pending →
      (AC.present x ((AC.beacon sp Φ x).slot == sp.slot t)).status = .pending := by
    intro x hxs hxp
    unfold AC.present
    simp [hxp, hxs]
  have hbx : ∀ x : Node, AC.beacon sp Φ (AC.present x ((AC.beacon sp Φ x).slot == sp.slot t)) =
      AC.beacon sp Φ x := fun x => beacon_congr_root sp rfl
  rw [hbx] at hs
  refine fin _ hs ?_
  split
  · rename_i hr
    rw [ite_eq_left hr] at hs
    exact key H .refl hs
  · rename_i hr
    rw [ite_eq_right hr] at hs
    revert hs
    cases hd : Confirmation.deepest Φ _ with
    | none => intro _; rfl
    | some y =>
      intro hs
      obtain ⟨-, hyH, -⟩ := deepest_mem sp hd
      exact key y hyH hs

/-- Moving to a refined ancestor cannot turn an old lock (or a current PENDING
lock) into a current-slot status child. -/
private theorem ancestor_before_status {Φ : Frame sp.n} {a b : Node} {s : Nat}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hab : Extends Φ a b)
    {B : Beacon sp.n} (hB : B ∈ Φ.tree) (hbr : B.root = b.root)
    (hbs : B.slot < s ∨ B.slot = s ∧ b.status = .pending) :
    ∃ C ∈ Φ.tree, C.root = a.root ∧ (C.slot < s ∨ C.slot = s ∧ a.status = .pending) := by
  revert B
  induction hab with
  | refl => exact fun {B} hB hbr hbs => ⟨B,hB,hbr,hbs⟩
  | @tail x y _ he ih =>
      intro B hB hbr hbs
      obtain ⟨C,hC,hCx,hE | hE⟩ := he
      · have hCB := hroot hC hB (hE.2.1.symm.trans hbr.symm)
        subst C
        exact ih hB hCx (hbs.imp id fun h => ⟨h.1,hE.1⟩)
      · obtain ⟨_,D,hD,hDy,hChild⟩ := hE
        have hDB := hroot hD hB (hDy.trans hbr.symm)
        subst D
        exact ih hC hCx (Or.inl (hChild.2.1.trans_le (hbs.elim LT.lt.le fun h => h.1.le)))

theorem anchor_pending_at_origin (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hFslot : Φ.F.slot ≤ sp.slot t)
    (hLocks : ∀ l ∈ A.locks, ∀ B ∈ Φ.tree, B.root = l.target.root →
      B.slot < sp.slot t ∨ B.slot = sp.slot t ∧ l.target.status = .pending) :
    let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false)) Φ t
    (AC.beacon sp Φ a).slot = sp.slot t → a.status = .pending := by
  classical
  let ok (x : Node) := ∃ B ∈ Φ.tree, B.root = x.root ∧
    (B.slot < sp.slot t ∨ B.slot = sp.slot t ∧ x.status = .pending)
  have mono {a b : Node} (h : Extends Φ a b) (hb : ok b) : ok a := by
    obtain ⟨B,hB,hr,hs⟩ := hb
    exact ancestor_before_status sp hroot h hB hr hs
  have live_ok (U : State sp.n)
      (h : ∀ l ∈ U.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) → ok l.target) :
      ∀ l ∈ AC.live sp U Φ t, ok l.target := by
    intro l hl
    obtain ⟨k,hk,hkl⟩ := List.mem_filterMap.mp hl
    split at hkl
    · rename_i hcond
      obtain ⟨x,hx,hxl⟩ := Option.map_eq_some_iff.mp hkl
      obtain rfl := hxl
      exact mono (deepest_mem sp hx).2 (h k hk hcond.2)
    · cases hkl
  have orig : ∀ l ∈ AC.live sp A Φ t, ok l.target :=
    live_ok A fun l hl ⟨B,hB,hbr⟩ => ⟨B,hB,hbr,hLocks l hl B hB hbr⟩
  let U := AC.unlock sp A Φ t (AC.views sp A Φ t false)
  have unlocked : ∀ l ∈ U.locks, (∃ B ∈ Φ.tree, B.root = l.target.root) → ok l.target := by
    intro l hl _
    unfold U AC.unlock at hl
    obtain ⟨k,hk,hl⟩ := List.mem_map.mp hl
    split at hl
    · obtain rfl := hl
      dsimp only [Lock.target]
      unfold Option.getD
      split
      · rename_i x hx
        exact mono (deepest_mem sp hx).2.1 (orig k hk)
      · exact ⟨Φ.F,hF,rfl,hFslot.lt_or_eq.imp_right fun h => ⟨h,rfl⟩⟩
    · obtain rfl := hl
      exact orig k hk
  change (AC.beacon sp Φ (AC.anchor sp U Φ t)).slot = sp.slot t → _
  unfold AC.anchor
  intro hs
  generalize hx : (Confirmation.deepest Φ fun x => ∃ l ∈ AC.live sp U Φ t,
    l.target = x) = selected at hs ⊢
  cases selected with
  | none => rfl
  | some x =>
    change (AC.beacon sp Φ x).slot = sp.slot t at hs
    obtain ⟨l,hl,rfl⟩ := deepest_mem sp hx
    obtain ⟨B,hB,hBr,hBs⟩ := live_ok U unlocked l hl
    rw [beacon_of_root sp hroot hB hBr] at hs
    exact hBs.elim (fun h => False.elim (h.ne hs)) And.right

variable {n : Nat}

/-- Restriction to one screened proposal preserves exactly the frozen entries and
the backed proposal entries. A carried ballot can count as support only if resolved. -/
theorem views_merge_declared {α : Type} (base declared : Declaration n α) (s : Nat)
    (verified resolved : Ballot n α → Prop) :
    let merged := base.merge s [declared] verified resolved
    (∀ v, v ∈ merged.held ↔ v ∈ base.held ∨ v ∈ declared.held ∧ v.slot = s ∧ verified v) ∧
    (∀ v, v ∈ merged.support ↔ v ∈ base.support ∨
      (v ∈ declared.held ∧ v.slot = s ∧ verified v) ∧ v ∈ declared.support ∧ resolved v) := by
  classical
  constructor <;> intro v <;>
    simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, Finset.mem_union,
      Finset.mem_filter, Finset.mem_inter, and_assoc]

private def seatPair (pool : PtcPool n) (s : Nat) (k : Fin n) : Prop :=
  1 < ((pool.filter fun e => e.1.slot == s && e.1.signer == k).map Prod.fst).eraseDups.length

private theorem pair_in_seat {pool : PtcPool n} {s : Nat} {k : Fin n} {a b : PtcVote n}
    (ha : a ∈ pool.map Prod.fst) (hb : b ∈ pool.map Prod.fst) (hne : a ≠ b)
    (has : a.slot = s) (hbs : b.slot = s) (hak : a.signer = k) (hbk : b.signer = k) :
    seatPair pool s k := by
  let own := ((pool.filter fun e => e.1.slot == s && e.1.signer == k).map Prod.fst).eraseDups
  have seen (w : PtcVote n) (hw : w ∈ pool.map Prod.fst) (hs : w.slot = s) (hk : w.signer = k) :
      w ∈ own := by
    obtain ⟨⟨v,u⟩,hv,rfl⟩ := List.mem_map.mp hw
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(v,u),
      List.mem_filter.mpr ⟨hv,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hs,beq_iff_eq.mpr hk⟩⟩,
      rfl⟩)
  have ha' := seen a ha has hak
  have hb' := seen b hb hbs hbk
  change 1 < own.length
  cases he : own with
  | nil => cases he ▸ ha'
  | cons w ws =>
    cases ws with
    | nil => exact (hne ((List.mem_singleton.mp (he ▸ ha')).trans
        (List.mem_singleton.mp (he ▸ hb')).symm)).elim
    | cons => simp

private theorem ptcSeat_views (pool : PtcPool n) (s : Nat) (target : Sample) (k : Fin n)
    (cut : Time) :
    let yes := ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ w.target = target
    let no := ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ w.target ≠ target
    let frozen := ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ u < cut
    let pair := seatPair pool s k
    (ptcSeat pool s target k cut true false = some true ↔ yes ∧ ¬ no) ∧
    (ptcSeat pool s target k cut true false = some false ↔ no) ∧
    (ptcSeat pool s target k cut false true = some true ↔ yes ∨ pair) ∧
    (ptcSeat pool s target k cut false true = some false ↔ ¬ (yes ∨ pair) ∧ frozen) ∧
    (ptcSeat pool s target k cut false false = some true ↔ ¬ (no ∨ pair) ∧ frozen) ∧
    (ptcSeat pool s target k cut false false = some false ↔ no ∨ pair) := by
  let own := pool.filter fun e => e.1.slot == s && e.1.signer == k
  let liveYes := own.any fun e => e.1.target == target
  let liveNo := own.any fun e => e.1.target != target
  have both : own.isEmpty = false ↔ liveYes = true ∨ liveNo = true := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    simp only [liveYes,liveNo,List.any_eq_true]
    constructor
    · rintro ⟨e,he⟩
      cases ht : (e.1.target == target)
      · exact Or.inr ⟨e,he,by simp [bne,ht]⟩
      · exact Or.inl ⟨e,he,ht⟩
    · rintro (⟨e,he,_⟩ | ⟨e,he,_⟩) <;> exact ⟨e,he⟩
  have hy : liveYes = true ↔
      ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ w.target = target := by
    simp [liveYes,own,List.any_eq_true,Prod.exists,and_assoc]
  have hn : liveNo = true ↔
      ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ w.target ≠ target := by
    simp [liveNo,own,List.any_eq_true,Prod.exists,and_assoc]
  have hf : own.any (·.2 < cut) = true ↔
      ∃ w u, (w,u) ∈ pool ∧ w.slot = s ∧ w.signer = k ∧ u < cut := by
    simp [own,List.any_eq_true,Prod.exists,and_assoc]
  dsimp only
  rw [← hy,← hn,← hf]
  have hp (b : Bool) : ptcSeat pool s target k cut true b =
      (if own.isEmpty then none else some (liveYes && !liveNo)) := rfl
  let pair := 1 < (own.map Prod.fst).eraseDups.length
  have hF : ptcSeat pool s target k cut false true =
      (if liveYes ∨ pair then some true
        else if own.any (·.2 < cut) then some false else none) := rfl
  have hE : ptcSeat pool s target k cut false false =
      (if liveNo ∨ pair then some false
        else if own.any (·.2 < cut) then some true else none) := rfl
  change _ ∧ _ ∧ (_ ↔ liveYes = true ∨ pair) ∧ (_ ↔ ¬ (liveYes = true ∨ pair) ∧ _) ∧
    (_ ↔ ¬ (liveNo = true ∨ pair) ∧ _) ∧ (_ ↔ liveNo = true ∨ pair)
  rw [hp,hF,hE]
  have hpv : (if own.isEmpty then none else some (liveYes && !liveNo)) = some true ↔
      liveYes = true ∧ ¬ liveNo = true := by
    cases he : own.isEmpty <;> cases hj : liveYes <;> cases hk : liveNo <;>
      simp [he,hj,hk] at both ⊢
  have hpn : (if own.isEmpty then none else some (liveYes && !liveNo)) = some false ↔
      liveNo = true := by
    cases he : own.isEmpty <;> cases hj : liveYes <;> cases hk : liveNo <;>
      simp [he,hj,hk] at both ⊢
  refine ⟨hpv,hpn,?_⟩
  by_cases h : pair <;> cases liveYes <;> cases liveNo <;> cases own.any (·.2 < cut) <;> simp [h]

private theorem counts_seat {pool : PtcPool n} {w : PtcVote n} (hc : pool.counts w) :
    (∃ u, (w,u) ∈ pool) ∨ seatPair pool w.slot w.signer := by
  rcases hc with hw | ⟨a,ha,b,hb,hn,has,hbs,hak,hbk⟩
  · obtain ⟨⟨v,u⟩,hv,rfl⟩ := List.mem_map.mp hw
    exact Or.inl ⟨u,hv⟩
  · exact Or.inr (pair_in_seat ha hb hn has hbs hak hbk)

private theorem seat_majority (pool : PtcPool n) (B : Beacon n) (cut : Time) (p b : Bool) :
    let T : Sample := ⟨B.root,B.acPayload.bid.digest,true⟩
    let seat := fun k => ptcSeat pool B.slot T k cut p b
    directMajority B (ptcCount pool B.slot T cut p b) ↔
      (Finset.univ.filter fun k => seat k = some false).card <
        (Finset.univ.filter fun k => seat k = some true).card := by
  classical
  dsimp only
  set seat := fun k => ptcSeat pool B.slot ⟨B.root,B.acPayload.bid.digest,true⟩ k cut p b
  let yes := Finset.univ.filter fun k => seat k = some true
  let no := Finset.univ.filter fun k => seat k = some false
  have hd : Disjoint yes no := Finset.disjoint_left.mpr fun k hy hn => by
    have h := (Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hn).2
    cases h
  have hu : (Finset.univ.filter fun k => (seat k).isSome) = yes ∪ no := by
    ext k
    simp only [yes,no,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and]
    cases hs : seat k with
    | none => simp
    | some v => cases v <;> simp
  simp only [directMajority, ptcCount, PtcCount.score, ↓reduceIte]
  change (Finset.univ.filter fun k => (seat k).isSome).card < 2 * yes.card ↔
    no.card < yes.card
  rw [hu,Finset.card_union_of_disjoint hd]
  omega

/-- At the fresh split, live PTC counts transfer toward the binding. The opposite side
must be frozen and therefore has evidence in the proposer pool. -/
private theorem ptc_majority_toward_binding (P Y : PtcPool n) (B : Beacon n) (cut : Time)
    (hFrozen : ∀ w u, (w, u) ∈ Y → w.slot = B.slot → u < cut → P.counts w)
    (hLive : ∀ w u, (w, u) ∈ P → w.slot = B.slot → Y.counts w) :
    let T : Sample := ⟨B.root,B.acPayload.bid.digest,true⟩
    (directMajority B (ptcCount P B.slot T cut true false) →
      directMajority B (ptcCount Y B.slot T cut false true)) ∧
    (directMajority B (ptcCount Y B.slot T cut false false) →
      directMajority B (ptcCount P B.slot T cut true false)) := by
  dsimp only
  simp only [seat_majority]
  let T : Sample := ⟨B.root,B.acPayload.bid.digest,true⟩
  have pYes (k) (h : ptcSeat P B.slot T k cut true false = some true) :
      ptcSeat Y B.slot T k cut false true = some true := by
    obtain ⟨⟨w,u,hw,hs,hk,ht⟩,_⟩ := (ptcSeat_views P B.slot T k cut).1.mp h
    apply (ptcSeat_views Y B.slot T k cut).2.2.1.mpr
    rcases counts_seat (hLive w u hw hs) with ⟨v,hv⟩ | hp
    · exact Or.inl ⟨w,v,hv,hs,hk,ht⟩
    · exact Or.inr (hs ▸ hk ▸ hp)
  have pNo (k) (h : ptcSeat P B.slot T k cut true false = some false) :
      ptcSeat Y B.slot T k cut false false = some false := by
    obtain ⟨w,u,hw,hs,hk,ht⟩ := (ptcSeat_views P B.slot T k cut).2.1.mp h
    apply (ptcSeat_views Y B.slot T k cut).2.2.2.2.2.mpr
    rcases counts_seat (hLive w u hw hs) with ⟨v,hv⟩ | hp
    · exact Or.inl ⟨w,v,hv,hs,hk,ht⟩
    · exact Or.inr (hs ▸ hk ▸ hp)
  have yNo (k) (h : ptcSeat Y B.slot T k cut false true = some false) :
      ptcSeat P B.slot T k cut true false = some false := by
    obtain ⟨hn,w,u,hw,hs,hk,hu⟩ := (ptcSeat_views Y B.slot T k cut).2.2.2.1.mp h
    have ht : w.target ≠ T := fun ht => hn (Or.inl ⟨w,u,hw,hs,hk,ht⟩)
    apply (ptcSeat_views P B.slot T k cut).2.1.mpr
    rcases hFrozen w u hw hs hu with hw' | ⟨a,ha,b,hb,hne,has,hbs,hak,hbk⟩
    · obtain ⟨⟨v,t⟩,hv,rfl⟩ := List.mem_map.mp hw'
      exact ⟨v,t,hv,hs,hk,ht⟩
    · obtain ⟨⟨a,ta⟩,ha',rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨b,tb⟩,hb',rfl⟩ := List.mem_map.mp hb
      by_cases hat : a.target = T
      · refine ⟨b,tb,hb',hbs.trans hs,hbk.trans hk,fun hbt => hne ?_⟩
        cases a; cases b
        simp only [Ballot.mk.injEq]
        exact ⟨hak.trans hbk.symm,has.trans hbs.symm,hat.trans hbt.symm⟩
      · exact ⟨a,ta,ha',has.trans hs,hak.trans hk,hat⟩
  have yYes (k) (h : ptcSeat Y B.slot T k cut false false = some true) :
      ptcSeat P B.slot T k cut true false = some true := by
    obtain ⟨hn,w,u,hw,hs,hk,hu⟩ := (ptcSeat_views Y B.slot T k cut).2.2.2.2.1.mp h
    have hnp : ¬ ∃ v t, (v,t) ∈ P ∧ v.slot = B.slot ∧ v.signer = k ∧ v.target ≠ T := by
      intro he
      have he := pNo k ((ptcSeat_views P B.slot T k cut).2.1.mpr he)
      rw [h] at he
      cases he
    apply (ptcSeat_views P B.slot T k cut).1.mpr
    refine ⟨?_,hnp⟩
    have ht : w.target = T := not_not.mp fun ht => hn (Or.inl ⟨w,u,hw,hs,hk,ht⟩)
    rcases counts_seat (hFrozen w u hw hs hu) with ⟨v,hv⟩ | hp
    · exact ⟨w,v,hv,hs,hk,ht⟩
    · have hNonempty : ∃ v t, (v,t) ∈ P ∧ v.slot = B.slot ∧ v.signer = k := by
        rcases hFrozen w u hw hs hu with hm | ⟨a,ha,_,_,_,has,_,hak,_⟩
        · obtain ⟨⟨v,t⟩,hv,rfl⟩ := List.mem_map.mp hm
          exact ⟨v,t,hv,hs,hk⟩
        · obtain ⟨⟨v,t⟩,hv,rfl⟩ := List.mem_map.mp ha
          exact ⟨v,t,hv,has.trans hs,hak.trans hk⟩
      obtain ⟨v,t,hv,hvs,hvk⟩ := hNonempty
      exact ⟨v,t,hv,hvs,hvk,not_not.mp fun ht => hnp ⟨v,t,hv,hvs,hvk,ht⟩⟩
  have leCard {f g : Fin n → Option Bool} {b : Bool}
      (h : ∀ k, f k = some b → g k = some b) :
      (Finset.univ.filter fun k => f k = some b).card ≤
        (Finset.univ.filter fun k => g k = some b).card :=
    Finset.card_le_card fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h k (Finset.mem_filter.mp hk).2⟩
  exact ⟨fun h => (leCard yNo).trans_lt (h.trans_le (leCard pYes)),
    fun h => (leCard pNo).trans_lt (h.trans_le (leCard yYes))⟩

private theorem mem_participants_of_held {α : Type} {d : Declaration n α} {v : Ballot n α}
    (h : v ∈ d.held) : v.signer ∈ d.participants := by
  classical
  exact Finset.mem_image_of_mem Ballot.signer h

private theorem equivocation_cards {α : Type} {d : Declaration n α}
    {k : Fin n} {u v : Ballot n α} (hu : u ∈ d.held) (hv : v ∈ d.held)
    (huk : u.signer = k) (hvk : v.signer = k) (hne : u ≠ v) :
    1 < (d.held.filter fun b => b.signer = k).card := by
  classical
  by_contra! h
  exact hne (Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ⟨hu,huk⟩)
    _ (Finset.mem_filter.mpr ⟨hv,hvk⟩))

/-- Transport a merge's opponents without requiring the same signatures for a capped
equivocator. Only a non-equivocating destination signer needs the exact held ballot and
its support on an incomparable branch. -/
theorem opponents_mono_merge {Φ Ψ : Frame n} {a : Node} {e d : Declaration n Node}
    (hSupport : e.support ⊆ e.held)
    (hHeld : ∀ v ∈ e.held, v ∈ d.held ∨ 1 < (d.held.filter fun w => w.signer = v.signer).card)
    (hOpp : ∀ v ∈ e.support, ¬ Extends Ψ a v.target → ¬ Extends Ψ v.target a →
      v ∈ d.support ∧ ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a ∨
        1 < (d.held.filter fun w => w.signer = v.signer).card) :
    opponents Ψ e a ⊆ opponents Φ d a := by
  classical
  intro k hk
  simp only [opponents, Finset.mem_filter] at hk ⊢
  have eqv (heq : 1 < (d.held.filter fun w => w.signer = k).card) :
      k ∈ d.participants ∧ (1 < (d.held.filter fun w => w.signer = k).card ∨
        ∃ v ∈ d.support, v.signer = k ∧ ¬ Extends Φ a v.target ∧ ¬ Extends Φ v.target a) := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans heq)
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hw
    exact ⟨mem_participants_of_held hm, Or.inl heq⟩
  rcases hk.2 with he | ⟨v,hv,hk',hvp,hpv⟩
  · have hnot : ¬ (e.held.filter fun w => w.signer = k).card ≤ 1 := Nat.not_le.mpr he
    rw [Finset.card_le_one] at hnot
    push Not at hnot
    obtain ⟨u, hu, v, hv, hne⟩ := hnot
    obtain ⟨hu,huk⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,hvk⟩ := Finset.mem_filter.mp hv
    rcases hHeld u hu with hdu | heq
    · rcases hHeld v hv with hdv | heq
      · exact eqv (equivocation_cards hdu hdv huk hvk hne)
      · exact eqv (hvk ▸ heq)
    · exact eqv (huk ▸ heq)
  · rcases hHeld v (hSupport hv) with hdv | heq
    · rcases hOpp v hv hvp hpv with ⟨hds, h1, h2⟩ | heq
      · exact ⟨hk' ▸ mem_participants_of_held hdv, Or.inr ⟨v,hds,hk',h1,h2⟩⟩
      · exact eqv (hk' ▸ heq)
    · exact eqv (hk' ▸ heq)

/-- A path ending at an earlier beacon never leaves the earlier part of its frame. -/
private theorem extends_of_earlier {Φ Ψ : Frame n} {a b : Node} {s : Nat}
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hTree : ∀ B ∈ Φ.tree, B.slot ≤ s → B ∈ Ψ.tree)
    (h : Extends Φ a b) {B : Beacon n} (hB : B ∈ Φ.tree) (hbr : B.root = b.root)
    (hbs : B.slot ≤ s) : Extends Ψ a b := by
  revert B
  induction h with
  | refl => exact fun _ _ _ => .refl
  | @tail x y _ he ih =>
      intro B hB hbr hbs
      obtain ⟨C,hC,hCx,hE | hE⟩ := he
      · obtain rfl := hroot hC hB (hE.2.1.symm.trans hbr.symm)
        exact (ih hC hCx hbs).tail ⟨C,hTree C hC hbs,hCx,Or.inl hE⟩
      · obtain ⟨hy,D,hD,hDy,hChild⟩ := hE
        obtain rfl := hroot hD hB (hDy.trans hbr.symm)
        have hCs := hChild.2.1.le.trans hbs
        exact (ih hC hCx hCs).tail
          ⟨C,hTree C hC hCs,hCx,Or.inr ⟨hy,D,hTree D hD hbs,hDy,hChild⟩⟩

/-- Status scoring may change the predicate along with the declaration. Match it only
on supported ballots of single-signature participants; equivocation uses a constant. -/
private theorem score_eq_of_view {α : Type} {d e : Declaration n α} (h : ScoreViewAgree d e)
    {p q : α → Prop} (hp : ∀ b ∈ d.held, b ∈ d.support → (p b.target ↔ q b.target))
    (wildcard : Bool) : d.score p wildcard = e.score q wildcard := by
  classical
  unfold Declaration.score
  congr 1
  ext k
  simp only [Finset.mem_filter]
  by_cases hk : k ∈ d.participants
  · have hk' : k ∈ e.participants := h.1 ▸ hk
    obtain ⟨heq,hvote⟩ := h.2 k hk
    by_cases hw : 1 < (d.held.filter fun b => b.signer = k).card
    · simp [hk,hk',hw,heq.mp hw]
    · simp only [hk, hk', true_and, ite_eq_right hw, ite_eq_right (not_congr heq |>.mp hw)]
      have hballot := hvote (Nat.le_of_not_gt hw)
      let D := (d.held.filter fun b => b.signer = k) ∩ d.support
      let E := (e.held.filter fun b => b.signer = k) ∩ e.support
      change D = E at hballot
      have hscore : (∃ b, b ∈ D ∧ p b.target) ↔ (∃ b, b ∈ E ∧ q b.target) := by
        rw [← hballot]
        exact exists_congr fun b => and_congr_right (fun hb => by
          obtain ⟨hm,hs⟩ := Finset.mem_inter.mp hb
          exact hp b (Finset.mem_filter.mp hm).1 hs)
      simpa only [D, E, Finset.mem_inter, Finset.mem_filter, and_assoc] using hscore
  · simp [hk, ← h.1]

/-- Compare one recorded split. Anchors are irrelevant to `chooseStatus`; the status
domains, the signed binding (when FULL is eligible), and the previous batch's scores
are the only remaining inputs. -/
theorem chooseStatus_eq_of_views_and_domain {Φ Ψ : Frame n} {a b : Node} {s : Nat} {B : Beacon n}
    {d e : Declaration n Node} {p q : PtcCount n} {dp dy : Node → Prop}
    {P Y : State n} (hs : B.slot ≤ s) (hhead : ScoreViewAgree d e)
    (hgeom : ∀ v ∈ d.held, v ∈ d.support → ∀ st : Status,
      Extends Φ ⟨B.root,st⟩ v.target ↔ Extends Ψ ⟨B.root,st⟩ v.target)
    (hptc : B.slot = s → (directMajority B p ↔ directMajority B q))
    (hFull : dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩)
    (hEmpty : dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩)
    (hHeld : dp ⟨B.root,.full⟩ → (FullHeld P.holds id B ↔ FullHeld Y.holds id B))
    (hparent : B.slot < s → (ForkChoice.parentViable Φ B ↔ ForkChoice.parentViable Ψ B)) :
    chooseStatus Φ a (s+1) B d p dp P.holds id = chooseStatus Ψ b (s+1) B e q dy Y.holds id := by
  classical
  have hScore (st : Status) : d.score (Extends Φ ⟨B.root,st⟩) true =
      e.score (Extends Ψ ⟨B.root,st⟩) true :=
    score_eq_of_view hhead (fun v hv hh => hgeom v hv hh st) true
  have hnext : ¬ s + 1 ≤ B.slot := by omega
  by_cases heq : B.slot = s
  · have hMaj := hptc heq
    have hReady : (dp ⟨B.root,.full⟩ ∧ FullHeld P.holds id B) ↔
        (dy ⟨B.root,.full⟩ ∧ FullHeld Y.holds id B) :=
      ⟨fun h => ⟨hFull.mp h.1,(hHeld h.1).mp h.2⟩,
        fun h => ⟨hFull.mpr h.1,(hHeld (hFull.mpr h.1)).mpr h.2⟩⟩
    simp only [chooseStatus, heq, Nat.not_succ_le_self, ite_false, ite_true,
      hReady, hEmpty, hScore, hMaj]
  · have hnot : s + 1 ≠ B.slot + 1 := by omega
    have hlt : B.slot < s := lt_of_le_of_ne hs heq
    simp only [chooseStatus, hnext, hnot, ite_false, ForkChoice.olderStatus, hFull, hEmpty,
      hparent hlt, hhead.1, hScore]

/-- At the immediate parent split the PTC counts need only move toward the side chosen by
the first reader: FULL survives a FULL-preserving count and EMPTY an EMPTY-preserving one. -/
theorem chooseStatus_toward_binding {Φ Ψ : Frame n} {a b : Node} {s : Nat} {B : Beacon n}
    {d e : Declaration n Node} {p q : PtcCount n} {dp dy : Node → Prop}
    {P Y : State n} (hs : B.slot = s) (hhead : ScoreViewAgree d e)
    (hgeom : ∀ v ∈ d.held, v ∈ d.support → ∀ st : Status,
      Extends Φ ⟨B.root,st⟩ v.target ↔ Extends Ψ ⟨B.root,st⟩ v.target)
    (hFull : dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩)
    (hEmpty : dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩)
    (hHeld : dp ⟨B.root,.full⟩ → (FullHeld P.holds id B ↔ FullHeld Y.holds id B)) :
    (chooseStatus Φ a (s+1) B d p dp P.holds id = .full →
      (directMajority B p → directMajority B q) →
      chooseStatus Ψ b (s+1) B e q dy Y.holds id = .full) ∧
    (chooseStatus Φ a (s+1) B d p dp P.holds id = .empty →
      (directMajority B q → directMajority B p) →
      chooseStatus Ψ b (s+1) B e q dy Y.holds id = .empty) := by
  classical
  have hScore (st : Status) : d.score (Extends Φ ⟨B.root,st⟩) true =
      e.score (Extends Ψ ⟨B.root,st⟩) true :=
    score_eq_of_view hhead (fun v hv hh => hgeom v hv hh st) true
  have hReady : (dp ⟨B.root,.full⟩ ∧ FullHeld P.holds id B) ↔
      (dy ⟨B.root,.full⟩ ∧ FullHeld Y.holds id B) :=
    ⟨fun h => ⟨hFull.mp h.1,(hHeld h.1).mp h.2⟩,
      fun h => ⟨hFull.mpr h.1,(hHeld (hFull.mpr h.1)).mpr h.2⟩⟩
  simp only [chooseStatus, hs, Nat.not_succ_le_self, ite_false, ite_true,
    hReady, hEmpty, hScore]
  generalize d.score _ true = fp at *
  generalize e.score _ true = fy at *
  generalize d.score _ true = ep at *
  generalize e.score _ true = ey at *
  refine ⟨fun h hm => ?_, fun h hm => ?_⟩ <;> split_ifs at h ⊢ <;> grind

/-- A walk domain cannot manufacture FULL eligibility without a local matching envelope.
This applies to both duty roles, including the voter's narrower frozen domain. -/
private theorem domain_of_walkInput (A : State sp.n) {q : Tally sp.n} {prop : Bool}
    (h : WalkInput sp q prop A) {a : Node} {dom : Node → Prop}
    (hd : q.walkDomain = some (a, dom)) {x : Node} (hx : dom x) :
    AC.domain sp A q.frame q.frame.tree x := by
  classical
  have he := (List.cons.inj h).1
  have hd' := congrArg Tally.walkDomain he
  rw [show ({ q with emittedHead := none } : Tally sp.n).walkDomain = q.walkDomain from rfl, hd]
    at hd'
  have hd' := congrArg Prod.snd (Option.some.inj hd')
  let early := {B ∈ q.frame.tree |
    A.targetStamp ⟨B.root,.pending⟩ <
      Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∨
      ∃ C ∈ q.frame.tree, C.slot = sp.slot q.time ∧ q.frame.Anc B C}
  let unrestricted := prop = true ∨ false = true ∨ q.frame.viableTree early = ∅
  change (fun u => AC.domain sp A q.frame (if unrestricted then q.frame.tree else early) u ∧ _) =
    dom at hd'
  have hh : AC.domain sp A q.frame (if unrestricted then q.frame.tree else early) x := by
    rw [← hd'] at hx
    exact hx.1
  obtain ⟨B,⟨hB,hFB,W,hW,hWv,hBW⟩,hr,hst⟩ := hh
  have incl : (if unrestricted then q.frame.tree else early) ⊆ q.frame.tree := by
    split
    · exact Set.Subset.rfl
    · exact fun _ hb => hb.1
  refine ⟨B,⟨incl hB,hFB,W,incl hW,hWv,hBW⟩,hr,hst.imp id ?_⟩
  rintro ⟨hrdy,hviable | ⟨C,⟨hC,hFC,D,hD,hDv,hCD⟩,hBC⟩⟩
  · exact ⟨hrdy, Or.inl hviable⟩
  · exact ⟨hrdy, Or.inr ⟨C,⟨incl hC,hFC,D,incl hD,hDv,hCD⟩,hBC⟩⟩

private theorem ready_of_walkInput (A : State sp.n) {q : Tally sp.n} {prop : Bool}
    (h : WalkInput sp q prop A) {a : Node} {dom : Node → Prop}
    (hd : q.walkDomain = some (a, dom)) (hroot : Set.InjOn Goldilocks.Block.root q.frame.tree)
    {B : Beacon sp.n} (hB : B ∈ q.frame.tree) (hFull : dom ⟨B.root, .full⟩) :
    ReadyPayload B A.holds A.sampled id := by
  obtain ⟨C,hC,hr,hp⟩ := domain_of_walkInput sp A h hd hFull
  have hCB := hroot hC.1 hB hr
  subst C
  exact hp.elim (fun h => Status.noConfusion h) (fun h => h.1 rfl)

/-- Compare the selected status at a split, not the entire walk (whose anchors and
current-slot branches need not coincide). Resolved support from the older tree determines
the same refined comparisons in both frames. A FULL domain entry implies a signed binding. -/
theorem walk_eq_of_views_and_domain {qp qy : Tally sp.n} {P Y : State sp.n} {a b : Node}
    {dp dy : Node → Prop} {s : Nat} {B : Beacon sp.n} {pc yc : PtcCount sp.n}
    (hP : WalkInput sp qp true P) (hY : WalkInput sp qy false Y)
    (hp : qp.walkDomain = some (a, dp)) (hy : qy.walkDomain = some (b, dy))
    (hpr : Set.InjOn Goldilocks.Block.root qp.frame.tree)
    (hyr : Set.InjOn Goldilocks.Block.root qy.frame.tree)
    (htree : {C ∈ qp.frame.tree | C.slot ≤ s} = {C ∈ qy.frame.tree | C.slot ≤ s})
    (hB : B ∈ qp.frame.tree) (hs : B.slot ≤ s) (hhead : ScoreViewAgree qp.heads qy.heads)
    (hres : ∀ v ∈ qp.heads.support, ∃ C ∈ qp.frame.tree, C.root = v.target.root ∧ C.slot ≤ s)
    (hptc : B.slot = s → (directMajority B pc ↔ directMajority B yc))
    (hFull : dp ⟨B.root, .full⟩ ↔ dy ⟨B.root, .full⟩)
    (hEmpty : dp ⟨B.root, .empty⟩ ↔ dy ⟨B.root, .empty⟩)
    (hparent : B.slot < s →
      (ForkChoice.parentViable qp.frame B ↔ ForkChoice.parentViable qy.frame B)) :
    chooseStatus qp.frame a (s+1) B qp.heads pc dp P.holds id =
    chooseStatus qy.frame b (s+1) B qy.heads yc dy Y.holds id := by
  have incl (C : Beacon sp.n) (hC : C ∈ qp.frame.tree) (hc : C.slot ≤ s) :
      C ∈ qy.frame.tree := by
    have h : C ∈ {C ∈ qp.frame.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [htree] at h
    exact h.1
  have back (C : Beacon sp.n) (hC : C ∈ qy.frame.tree) (hc : C.slot ≤ s) :
      C ∈ qp.frame.tree := by
    have h : C ∈ {C ∈ qy.frame.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [← htree] at h
    exact h.1
  refine chooseStatus_eq_of_views_and_domain hs hhead ?_ hptc hFull hEmpty ?_ hparent
  · intro v _ hv st
    obtain ⟨C,hC,hr,hc⟩ := hres v hv
    exact ⟨fun h => extends_of_earlier hpr incl h hC hr hc,
      fun h => extends_of_earlier hyr back h (incl C hC hc) hr hc⟩
  · intro hd
    obtain ⟨E,hE,hEB,_⟩ := ready_of_walkInput sp P hP hp hpr hB hd
    obtain ⟨F,hF,hFB,_⟩ := ready_of_walkInput sp Y hY hy hyr (incl B hB hs) (hFull.mp hd)
    exact iff_of_true ⟨E,hE,hEB⟩ ⟨F,hF,hFB⟩

/-- The recorded PTC counts at the immediate parent move toward the voter's binding:
a FULL-bound voter keeps a proposer majority, and an EMPTY-bound voter's majority was
already the proposer's. Each side needs one direction of PTC pool synchrony. -/
theorem splitCount_toward_binding (P Y : State sp.n) (Φ Ψ : Frame sp.n) (s : Nat)
    (B : Beacon sp.n)
    (hFrozen : ∀ w u, (w, u) ∈ Y.ptc → w.slot = B.slot → u < Goldilocks.AC.freeze sp s →
      P.ptc.counts w)
    (hLive : ∀ w u, (w, u) ∈ P.ptc → w.slot = B.slot → Y.ptc.counts w) :
    (AC.fullBound sp Y Ψ s B → directMajority B (AC.splitCount sp P Φ s true B) →
      directMajority B (AC.splitCount sp Y Ψ s false B)) ∧
    (¬ AC.fullBound sp Y Ψ s B → directMajority B (AC.splitCount sp Y Ψ s false B) →
      directMajority B (AC.splitCount sp P Φ s true B)) := by
  have h := ptc_majority_toward_binding P.ptc Y.ptc B _ hFrozen hLive
  have hp (b : Bool) : ptcCount P.ptc B.slot ⟨B.root,B.acPayload.bid.digest,true⟩
      (Goldilocks.AC.freeze sp s) true b = ptcCount P.ptc B.slot
        ⟨B.root,B.acPayload.bid.digest,true⟩ (Goldilocks.AC.freeze sp s) true false := rfl
  unfold AC.splitCount
  rw [hp]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · simpa only [hb, decide_true] using h.1
  · simpa only [hb, decide_false] using h.2

/-- With a receipt for the unique proposal, the voter is FULL-bound at B exactly when that
proposal binds FULL, and then that is the only status the proposal binds. -/
theorem fullBound_iff_of_receipt {Y : State sp.n} {Ψ : Frame sp.n} {s : Nat} {B C : Beacon sp.n}
    (hroot : Set.InjOn Goldilocks.Block.root Ψ.tree) (hC : AC.uniqueProposal sp Y Ψ s C)
    (hrec : (s, C.root) ∈ Y.proposalReceipts) {st : Status} (hb : ChildBinds B C st) :
    AC.fullBound sp Y Ψ s B ↔ st = .full := by
  constructor
  · rintro ⟨D,⟨hD,hDs,hDr⟩,hDb⟩
    have hDC : D = C := hroot hD hC.1 (hDr _ hrec).symm
    subst hDC
    cases st with
    | pending => exact hb.2.2.elim
    | full => rfl
    | empty => exact absurd (hb.2.2.symm.trans hDb.2.2) (by simp)
  · rintro rfl
    exact ⟨C,hC,hb⟩

/-- The immediate-parent clause from the proposer's status choice: when the proposer's split
at B is FULL or EMPTY and the voter's binding is exactly FULL for FULL, the voter's split at B
is the same, given the two directions of PTC pool synchrony at B's slot. -/
theorem walk_parent_split_eq {qp qy : Tally sp.n} {P Y : State sp.n} {a b : Node}
    {dp dy : Node → Prop} {s : Nat} {B : Beacon sp.n} {st : Status}
    (hP : WalkInput sp qp true P) (hY : WalkInput sp qy false Y)
    (hp : qp.walkDomain = some (a, dp)) (hy : qy.walkDomain = some (b, dy))
    (hpr : Set.InjOn Goldilocks.Block.root qp.frame.tree)
    (hyr : Set.InjOn Goldilocks.Block.root qy.frame.tree)
    (htree : {C ∈ qp.frame.tree | C.slot ≤ s} = {C ∈ qy.frame.tree | C.slot ≤ s})
    (hB : B ∈ qp.frame.tree) (hs : B.slot = s) (hhead : ScoreViewAgree qp.heads qy.heads)
    (hres : ∀ v ∈ qp.heads.support, ∃ C ∈ qp.frame.tree, C.root = v.target.root ∧ C.slot ≤ s)
    (hFull : dp ⟨B.root, .full⟩ ↔ dy ⟨B.root, .full⟩)
    (hEmpty : dp ⟨B.root, .empty⟩ ↔ dy ⟨B.root, .empty⟩)
    (hFrozen : ∀ w u, (w, u) ∈ Y.ptc → w.slot = B.slot →
      u < Goldilocks.AC.freeze sp (s + 1) → P.ptc.counts w)
    (hLive : ∀ w u, (w, u) ∈ P.ptc → w.slot = B.slot → Y.ptc.counts w)
    (hst : chooseStatus qp.frame a (s + 1) B qp.heads
      (AC.splitCount sp P qp.frame (s + 1) true B) dp P.holds id = st)
    (hbound : AC.fullBound sp Y qy.frame (s + 1) B ↔ st = .full) (hne : st ≠ .pending) :
    chooseStatus qy.frame b (s + 1) B qy.heads
      (AC.splitCount sp Y qy.frame (s + 1) false B) dy Y.holds id = st := by
  have incl (C : Beacon sp.n) (hC : C ∈ qp.frame.tree) (hc : C.slot ≤ s) :
      C ∈ qy.frame.tree := by
    have h : C ∈ {C ∈ qp.frame.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [htree] at h
    exact h.1
  have back (C : Beacon sp.n) (hC : C ∈ qy.frame.tree) (hc : C.slot ≤ s) :
      C ∈ qp.frame.tree := by
    have h : C ∈ {C ∈ qy.frame.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [← htree] at h
    exact h.1
  have T := chooseStatus_toward_binding (a := a) (b := b)
    (p := AC.splitCount sp P qp.frame (s+1) true B)
    (q := AC.splitCount sp Y qy.frame (s+1) false B) hs hhead
    (fun v _ hv st => by
      obtain ⟨C,hC,hr,hc⟩ := hres v hv
      exact ⟨fun h => extends_of_earlier hpr incl h hC hr hc,
        fun h => extends_of_earlier hyr back h (incl C hC hc) hr hc⟩)
    hFull hEmpty
    (fun hd => by
      obtain ⟨E,hE,hEB,_⟩ := ready_of_walkInput sp P hP hp hpr hB hd
      obtain ⟨F,hF,hFB,_⟩ := ready_of_walkInput sp Y hY hy hyr (incl B hB hs.le) (hFull.mp hd)
      exact iff_of_true ⟨E,hE,hEB⟩ ⟨F,hF,hFB⟩)
  have M := splitCount_toward_binding sp P Y qp.frame qy.frame (s+1) B hFrozen hLive
  cases st with
  | pending => exact (hne rfl).elim
  | full => exact T.1 hst (M.1 (hbound.mpr rfl))
  | empty => exact T.2 hst (M.2 fun h => by cases hbound.mp h)

private theorem mem_read_held {α : Type} {pool : Pool n α} {s : Nat}
    {cut : Goldilocks.AC.ETime} {stamp : Ballot n α → Goldilocks.AC.ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).held ↔ ∃ u, (v,u) ∈ pool ∧ v.slot = s ∧
      Goldilocks.AC.ETime.of u < cut := by
  classical
  unfold Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b,u⟩,⟨hm,hs,hu⟩,rfl⟩
    exact ⟨u,hm,hs,hu⟩
  · rintro ⟨u,hm,hs,hu⟩
    exact ⟨(v,u),⟨hm,hs,hu⟩,rfl⟩

private theorem mem_read_support {α : Type} {pool : Pool n α} {s : Nat}
    {cut : Goldilocks.AC.ETime} {stamp : Ballot n α → Goldilocks.AC.ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).support ↔ v ∈ (pool.read s cut stamp).held ∧ stamp v < cut := by
  classical
  exact Finset.mem_filter

private theorem stamp_lt_iff {α : Type} {entries : List (α × Time)} {ok : α → Prop}
    {cut : Goldilocks.AC.ETime} :
    State.stamp entries ok < cut ↔ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
  classical
  have fold (u : Goldilocks.AC.ETime) :
      entries.foldl (fun u e => if ok e.1 then min u (Goldilocks.AC.ETime.of e.2) else u) u < cut ↔
        u < cut ∨ ∃ e ∈ entries, ok e.1 ∧ Goldilocks.AC.ETime.of e.2 < cut := by
    induction entries generalizing u with
    | nil => simp
    | cons e es ih =>
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      by_cases h : ok e.1
      · simp [h, min_lt_iff, or_assoc]
      · simp [h]
  simpa only [State.stamp, not_top_lt, false_or] using fold ⊤

private theorem headStamp_lt_iff {A : State n} {Φ : Frame n} {v : HeadVote n}
    {cut : Goldilocks.AC.ETime} : A.headStamp Φ v < cut ↔
    (∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
      (B.slot = v.slot → v.target.status = .pending)) ∧
    (∃ B u, (B,u) ∈ A.blocks ∧ B.root = v.target.root ∧ Goldilocks.AC.ETime.of u < cut) ∧
    (v.target.status = .full → ∃ E u, (E,u) ∈ A.envelopes ∧ Goldilocks.AC.ETime.of u < cut ∧
      ∃ B w, (B,w) ∈ A.blocks ∧ B.root = v.target.root ∧ E.Binds B id) := by
  classical
  unfold State.headStamp State.targetStamp
  split
  · rename_i h
    rw [and_iff_right h]
    split_ifs with hs
    · simp only [hs, max_lt_iff, stamp_lt_iff, true_implies, Prod.exists]
      constructor
      · rintro ⟨hb,E,u,he,hBind,hcut⟩
        exact ⟨hb,E,u,he,hcut,hBind⟩
      · rintro ⟨hb,E,u,he,hcut,hBind⟩
        exact ⟨hb,E,u,he,hBind,hcut⟩
    · simp only [hs, stamp_lt_iff, false_implies, and_true, Prod.exists]
  · rename_i h
    simp only [not_top_lt, h, false_and]

/-- The common earlier tree transports the shape of a resolved HEAD. Only a FULL
target needs additional traffic: the exact binding envelope, not its sample. -/
private theorem headStamp_of_transport {A U : State n} {Φ Ψ : Frame n} {v : HeadVote n}
    {cut : Goldilocks.AC.ETime} (h : A.headStamp Φ v < cut)
    (hroot : ∀ B u, (B, u) ∈ A.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hTree : ∀ B ∈ Φ.tree, B.slot ≤ v.slot → B ∈ Ψ.tree)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : v.target.status = .full → ∀ E u, (E, u) ∈ A.envelopes →
      Goldilocks.AC.ETime.of u < cut → U.holds E) : U.headStamp Ψ v < ⊤ := by
  obtain ⟨⟨B,hB,hr,hs,hShape⟩,_,hFull⟩ := headStamp_lt_iff.mp h
  obtain ⟨t,ht⟩ := hBlocks B (hTree B hB hs)
  have finite (u : Time) : Goldilocks.AC.ETime.of u < ⊤ :=
    WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)
  refine headStamp_lt_iff.mpr ⟨⟨B,hTree B hB hs,hr,hs,hShape⟩,⟨B,t,ht,hr,finite t⟩,?_⟩
  intro hf
  obtain ⟨E,u,he,hcut,C,w,hC,hCr,hBind⟩ := hFull hf
  obtain ⟨z,hz⟩ := hEnvelope hf E u he hcut
  have heq := hroot C w hC hCr B hB hr
  exact ⟨E,z,hz,finite z,B,t,ht,hr,heq.symm ▸ hBind⟩

/-- Earlier-tree equality transports a supported ballot in either direction once the
recipient has the relevant blocks and envelope. No sample or target timestamp is needed
at the recipient for the unbounded read. -/
private theorem headStamp_of_earlier_support {A U : State n} {Φ Ψ : Frame n} {s : Nat}
    {v : HeadVote n} {cut : Goldilocks.AC.ETime}
    (hv : v ∈ (A.headView Φ s cut).support)
    (hTree : {B ∈ Φ.tree | B.slot ≤ s} = {B ∈ Ψ.tree | B.slot ≤ s})
    (hroot : ∀ B u, (B, u) ∈ A.blocks → B.root = v.target.root →
      ∀ C ∈ Φ.tree, C.root = v.target.root → C = B)
    (hBlocks : ∀ B ∈ Ψ.tree, ∃ t, (B, t) ∈ U.blocks)
    (hEnvelope : v.target.status = .full → ∀ E u, (E, u) ∈ A.envelopes →
      Goldilocks.AC.ETime.of u < cut → U.holds E) : U.headStamp Ψ v < ⊤ := by
  have h := mem_read_support.mp hv
  obtain ⟨_,_,hs,_⟩ := mem_read_held.mp h.1
  refine headStamp_of_transport h.2 hroot ?_ hBlocks hEnvelope
  intro B hB hb
  have hm : B ∈ {B ∈ Φ.tree | B.slot ≤ s} := ⟨hB, hb.trans_eq hs⟩
  rw [hTree] at hm
  exact hm.1

/-- Admission synchrony supplies every frozen signer, and replaces a missing individual
ballot only when the proposer has evidence of equivocation. -/
theorem admissionSync_frozen {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {α : Type} {r : (epbsSystem ep V).Run} {s : Nat}
    {pool : State (Fintype.card V) → Pool (Fintype.card V) α} {d : Declaration (Fintype.card V) α}
    (hsync : AdmissionSync ep r s pool d) {w : V} {j : Nat} (hj : j ≤ r.2.events.length)
    {A : State (Fintype.card V)}
    (hpool : ∀ b u, (b, u) ∈ pool A → (b, u) ∈ pool (Reads.atCut r w j).node.ac)
    (hhonest : ∀ u, u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC → r.2.point.HonestAt w u)
    (stamp : Ballot (Fintype.card V) α → Goldilocks.AC.ETime) {v : Ballot (Fintype.card V) α}
    (hv : v ∈ ((pool A).read s (Goldilocks.AC.ETime.of (4 * r.1.ΔAC * s + 3 * r.1.ΔAC))
      stamp).held) : v ∈ d.held ∨ 1 < (d.held.filter fun b => b.signer = v.signer).card := by
  classical
  obtain ⟨u,hu,hs,hcut⟩ := mem_read_held.mp hv
  have hu' : u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.ETime.of at hcut
    exact WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hcut)
  rcases hsync w j hj v u (hpool v u hu) hs hu' (hhonest u hu') with
      hd | ⟨b,hb,c,hc,hne,_,_,hbs,hcs⟩
  · exact Or.inl hd
  · exact Or.inr (equivocation_cards hb hc hbs hcs hne)

/-- Admission and backing suffice in the forward direction. In particular the admission
alternative can settle a frozen ballot without any resolution requirement for that signer. -/
private theorem opponents_subset_of_merge {Φ Ψ : Frame n} {a : Node}
    {base declared : Declaration n Node} {s : Nat} {verified resolved : HeadVote n → Prop}
    (hbase : base.support ⊆ base.held)
    (hHeld : ∀ v ∈ base.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card)
    (hRes : ∀ v ∈ base.support, v ∈ declared.held → v ∈ declared.support)
    (hGeo : ∀ v ∈ (base.merge s [declared] verified resolved).support,
      (Extends Φ a v.target → Extends Ψ a v.target) ∧
      (Extends Φ v.target a → Extends Ψ v.target a)) :
    opponents Ψ (base.merge s [declared] verified resolved) a ⊆ opponents Φ declared a := by
  classical
  have h := views_merge_declared base declared s verified resolved
  refine opponents_mono_merge (fun v hv => ?_) (fun v hv => ?_) (fun v hv h1 h2 => ?_)
  · apply (h.1 v).mpr
    rcases (h.2 v).mp hv with hm | hm
    · exact Or.inl (hbase hm)
    · exact Or.inr hm.1
  · exact ((h.1 v).mp hv).elim (hHeld v) (fun hd => Or.inl hd.1)
  · have geo := hGeo v hv
    rcases (h.2 v).mp hv with hm | hm
    · exact (hHeld v (hbase hm)).elim
        (fun hd => Or.inl ⟨hRes v hm hd,h1 ∘ geo.1,h2 ∘ geo.2⟩) Or.inr
    · exact Or.inl ⟨hm.2.1,h1 ∘ geo.1,h2 ∘ geo.2⟩

/-- The reverse direction needs no admission synchrony. It is the transport of the
proposal's declarations and their resolution at the cast deadline. -/
private theorem opponents_superset_of_merge {Φ Ψ : Frame n} {a : Node}
    {base declared : Declaration n Node} {s : Nat} {verified resolved : HeadVote n → Prop}
    (hsub : declared.support ⊆ declared.held)
    (hback : ∀ v ∈ declared.held, v.slot = s ∧ verified v)
    (hresolve : ∀ v ∈ declared.support, resolved v)
    (hGeo : ∀ v ∈ declared.support, (Extends Ψ a v.target → Extends Φ a v.target) ∧
      (Extends Ψ v.target a → Extends Φ v.target a)) :
    opponents Φ declared a ⊆ opponents Ψ (base.merge s [declared] verified resolved) a := by
  classical
  have h := views_merge_declared base declared s verified resolved
  refine opponents_mono_merge hsub (fun v hv => Or.inl ((h.1 v).mpr ?_)) (fun v hv h1 h2 => ?_)
  · exact Or.inr ⟨hv,hback v hv⟩
  · have geo := hGeo v hv
    exact Or.inl ⟨(h.2 v).mpr (Or.inr ⟨⟨hsub hv,hback v (hsub hv)⟩,hv,hresolve v hv⟩),
      h1 ∘ geo.1,h2 ∘ geo.2⟩

private theorem walkInput_views (A : State sp.n) {q : Tally sp.n} {proposer : Bool}
    (h : WalkInput sp q proposer A) :
    q.heads = AC.views sp A q.frame q.time proposer := by
  have hq := (List.cons.inj h).1
  exact (congrArg Tally.heads hq).symm

theorem tally_proposer_support (A : State sp.n) {q : Tally sp.n}
    (h : WalkInput sp q true A) {s : Nat} (hs : sp.slot q.time = s + 1) :
    ∀ v ∈ q.heads.support, ∃ B ∈ q.frame.tree, B.root = v.target.root ∧ B.slot ≤ s := by
  intro v hv
  rw [walkInput_views sp A h] at hv
  have hv : v ∈ (A.headView q.frame s ⊤).support := by
    simpa [AC.views, hs] using hv
  obtain ⟨u,_,hslot,_⟩ := mem_read_held.mp (mem_read_support.mp hv).1
  obtain ⟨B,hB,hr,hBs,_⟩ := (headStamp_lt_iff.mp (mem_read_support.mp hv).2).1
  exact ⟨B,hB,hr,hBs.trans hslot.le⟩

private theorem views_of_unique_block (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    {s : Nat} {C : Beacon sp.n} (hs : sp.slot t = s + 1)
    (hC : AC.uniqueProposal sp A Φ (s + 1) C) (hCA : C ∈ A.blocks.map Prod.fst)
    (hUnique : ∀ B, AC.uniqueProposal sp A Φ (s + 1) B → B = C) :
    let cut := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1))
    AC.views sp A Φ t false = (A.headView Φ s cut).merge s [A.declarations C.root]
      A.heads.counts (fun v => A.headStamp Φ v < ⊤) := by
  classical
  let filter := fun B : Beacon sp.n => decide (AC.uniqueProposal sp A Φ (s + 1) B)
  let xs := (A.blocks.map Prod.fst).filter filter
  have hall : ∀ B ∈ xs, B = C := by
    intro B hB
    exact hUnique B (of_decide_eq_true (List.mem_filter.mp hB).2)
  have hnonempty : C ∈ xs := List.mem_filter.mpr ⟨hCA, decide_eq_true hC⟩
  let get := fun B : Beacon sp.n => A.declarations B.root
  let resolved := fun v => A.headStamp Φ v < ⊤
  have merge_same (base : Declaration sp.n Node) :
      ∀ ys : List (Beacon sp.n), (∀ B ∈ ys, B = C) → C ∈ ys →
        base.merge s (ys.map get) A.heads.counts resolved =
          base.merge s [get C] A.heads.counts resolved := by
    intro ys
    induction ys generalizing base with
    | nil => simp
    | cons B ys ih =>
      intro hys _
      have hBC : B = C := hys B List.mem_cons_self
      subst B
      rw [List.map_cons]
      cases ys with
      | nil => rfl
      | cons D ys =>
        change (base.merge s [get C] A.heads.counts resolved).merge s
          ((D :: ys).map get) A.heads.counts resolved = _
        rw [ih _ (fun b hb => hys b (List.mem_cons_of_mem _ hb))
          (hys D (by simp) ▸ List.mem_cons_self)]
        simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, Finset.union_assoc,
          Finset.union_idempotent]
  simpa only [AC.views, hs, Nat.succ_ne_zero, ite_false, dite_false, Bool.false_eq_true,
    Nat.add_sub_cancel] using merge_same (A.headView Φ s _) xs hall hnonempty

private theorem opponents_of_earlier_views {Φ Ψ : Frame n} {base declared : Declaration n Node}
    {s : Nat} {verified resolved : HeadVote n → Prop}
    (hpr : Set.InjOn Goldilocks.Block.root Φ.tree) (hyr : Set.InjOn Goldilocks.Block.root Ψ.tree)
    (htree : {C ∈ Φ.tree | C.slot ≤ s} = {C ∈ Ψ.tree | C.slot ≤ s})
    (hbase : base.support ⊆ base.held) (hdecl : declared.support ⊆ declared.held)
    (hHeld : ∀ v ∈ base.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card)
    (hRes : ∀ v ∈ base.support, v ∈ declared.held → v ∈ declared.support)
    (hback : ∀ v ∈ declared.held, v.slot = s)
    (hp : ∀ v ∈ declared.support, ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ s)
    (hy : ∀ v ∈ base.support, ∃ C ∈ Ψ.tree, C.root = v.target.root ∧ C.slot ≤ s)
    {B : Beacon n} (hB : B ∈ Φ.tree) (hs : B.slot ≤ s) :
    let M := base.merge s [declared] verified resolved
    opponents Ψ M ⟨B.root,.pending⟩ ⊆ opponents Φ declared ⟨B.root,.pending⟩ ∧
    ((∀ v ∈ declared.held, verified v) → (∀ v ∈ declared.support, resolved v) →
      opponents Ψ M ⟨B.root,.pending⟩ = opponents Φ declared ⟨B.root,.pending⟩) := by
  have incl (C : Beacon n) (hC : C ∈ Φ.tree) (hc : C.slot ≤ s) : C ∈ Ψ.tree := by
    have h : C ∈ {C ∈ Φ.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [htree] at h
    exact h.1
  have back (C : Beacon n) (hC : C ∈ Ψ.tree) (hc : C.slot ≤ s) : C ∈ Φ.tree := by
    have h : C ∈ {C ∈ Ψ.tree | C.slot ≤ s} := ⟨hC,hc⟩
    rw [← htree] at h
    exact h.1
  let a : Node := ⟨B.root,.pending⟩
  have geo (v : HeadVote n) (htarget : ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ s) :
      (Extends Φ a v.target ↔ Extends Ψ a v.target) ∧
      (Extends Φ v.target a ↔ Extends Ψ v.target a) := by
    obtain ⟨C,hC,hr,hc⟩ := htarget
    exact ⟨⟨fun h => extends_of_earlier hpr incl h hC hr hc,
        fun h => extends_of_earlier hyr back h (incl C hC hc) hr hc⟩,
      ⟨fun h => extends_of_earlier hpr incl h hB rfl hs,
        fun h => extends_of_earlier hyr back h (incl B hB hs) rfl hs⟩⟩
  have hf : opponents Ψ (base.merge s [declared] verified resolved) a ⊆
      opponents Φ declared a := by
    refine opponents_subset_of_merge hbase hHeld hRes fun v hv => ?_
    have ht : ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ s := by
      rcases ((views_merge_declared base declared s verified resolved).2 v).mp hv with h | h
      · obtain ⟨C,hC,hr,hc⟩ := hy v h
        exact ⟨C,back C hC hc,hr,hc⟩
      · exact hp v h.2.1
    exact ⟨(geo v ht).1.mp,(geo v ht).2.mp⟩
  refine ⟨hf,fun hverified hresolved => Finset.Subset.antisymm hf ?_⟩
  exact opponents_superset_of_merge hdecl (fun v hv => ⟨hback v hv,hverified v hv⟩) hresolved
    fun v hv => ⟨(geo v (hp v hv)).1.mpr,(geo v (hp v hv)).2.mpr⟩

private theorem headView_support_target (A : State n) (Φ : Frame n) (s : Nat)
    (cut : Goldilocks.AC.ETime) {v : HeadVote n} (hv : v ∈ (A.headView Φ s cut).support) :
    ∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ s := by
  obtain ⟨u,_,hslot,_⟩ := mem_read_held.mp (mem_read_support.mp hv).1
  obtain ⟨B,hB,hr,hBs,_⟩ := (headStamp_lt_iff.mp (mem_read_support.mp hv).2).1
  exact ⟨B,hB,hr,hBs.trans hslot.le⟩

private theorem opponents_of_walkInputs {qp qy : Tally sp.n} {P Y : State sp.n} {s : Nat}
    {C : Beacon sp.n} (hP : WalkInput sp qp true P) (hY : WalkInput sp qy false Y)
    (hps : sp.slot qp.time = s + 1) (hys : sp.slot qy.time = s + 1)
    (hpr : Set.InjOn Goldilocks.Block.root qp.frame.tree)
    (hyr : Set.InjOn Goldilocks.Block.root qy.frame.tree)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    (hC : AC.uniqueProposal sp Y qy.frame (s + 1) C) (hCA : C ∈ Y.blocks.map Prod.fst)
    (hUnique : ∀ B, AC.uniqueProposal sp Y qy.frame (s + 1) B → B = C)
    (hd : Y.declarations C.root = qp.heads)
    (hHeld : ∀ v ∈ (Y.headView qy.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).held,
      v ∈ qp.heads.held ∨ 1 < (qp.heads.held.filter fun w => w.signer = v.signer).card)
    (hRes : ∀ v ∈ (Y.headView qy.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).support,
      v ∈ qp.heads.held → P.headStamp qp.frame v < ⊤)
    {B : Beacon sp.n} (hB : B ∈ qp.frame.tree) (hs : B.slot ≤ s) :
    opponents qy.frame qy.heads ⟨B.root,.pending⟩ ⊆ opponents qp.frame qp.heads ⟨B.root,.pending⟩ ∧
      ((∀ v ∈ qp.heads.held, Y.heads.counts v) →
        (∀ v ∈ qp.heads.support, Y.headStamp qy.frame v < ⊤) →
        opponents qy.frame qy.heads ⟨B.root,.pending⟩ =
          opponents qp.frame qp.heads ⟨B.root,.pending⟩) := by
  have hv := views_of_unique_block sp Y qy.frame qy.time hys hC hCA hUnique
  have hp : qp.heads = P.headView qp.frame s ⊤ := by
    rw [walkInput_views sp P hP]
    simp [AC.views, hps]
  rw [walkInput_views sp Y hY, hv, hd]
  refine opponents_of_earlier_views hpr hyr htree (fun _ hm => (mem_read_support.mp hm).1) ?_
    hHeld ?_ ?_ (tally_proposer_support sp P hP hps) ?_ hB hs
  · rw [hp]
    exact fun _ hm => (mem_read_support.mp hm).1
  · intro v hv hd
    rw [hp] at hd ⊢
    exact mem_read_support.mpr ⟨hd,hRes v hv (hp.symm ▸ hd)⟩
  · intro v hv
    rw [hp] at hv
    exact (mem_read_held.mp hv).choose_spec.2.1
  · exact fun v hv => headView_support_target Y qy.frame s _ hv

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

private theorem frozen_envelope_at_proposal_cut (hv : (epbsSystem ep V).Valid r)
    {s i : Nat} {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1)
    (hC : Proposed ep r i C)
    (hnet : r.2.log.Delivers r.2.point (fun u => max u (4 * r.1.ΔAC * s) + r.1.ΔAC - 1)
      (fun u => max u (4 * r.1.ΔAC * s) + r.1.ΔFG - 1)
      (4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC - 1))
    (ha : r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * s)
      (4 * r.1.ΔAC * (s + 1 : Nat)))
    {v : V} {u : Time} {o : Wire.Object (Fintype.card V)}
    (hu : u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC)
    (hs : r.2.releases v o u) (hn : ¬ (RunProto r).isFGAtt o)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E))
    (hOwn : ∀ w < 4 * r.1.ΔAC * (s + 1 : Nat), r.2.releases (r.2.key C.proposer) o w →
      (Reads.atCut r (r.2.key C.proposer) i).node.ac.holds E) :
    (Reads.atCut r (r.2.key C.proposer) i).node.ac.holds E := by
  obtain ⟨hit,_,_,_⟩ := hC
  rw [hCs] at hit
  let t : Time := 4 * r.1.ΔAC * (s + 1 : Nat)
  let a : Time := max u (4 * r.1.ΔAC * s)
  have ht : t = 4 * r.1.ΔAC * s + 4 * r.1.ΔAC := by
    simp [t, Nat.cast_add, mul_add]
  have hΔ : (0 : Int) < r.1.ΔAC := r.1.ΔAC_pos
  have has : 4 * r.1.ΔAC * s ≤ a := le_max_right ..
  let base : Int := 4 * r.1.ΔAC * s
  have hab : a < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC :=
    max_lt hu (show base < base + 3 * r.1.ΔAC by omega)
  have deadline (x b d : Int) (h : x < b + 3 * d) : x + d - 1 < b + 4 * d := by omega
  have hlt : max a (4 * r.1.ΔAC * s) + r.1.ΔAC - 1 < t := by
    rw [max_eq_left has, ht]
    exact deadline a base r.1.ΔAC hab
  obtain ⟨hi,hget⟩ := List.getElem?_eq_some_iff.mp hit
  have hmem := hget ▸ List.getElem_mem hi
  have margin (x d : Int) (h : 0 < d) : x ≤ x + d - 1 := by omega
  have hcut : max a (4 * r.1.ΔAC * s) + r.1.ΔAC - 1 ≤ t + r.1.ΔAC - 1 :=
    hlt.le.trans (margin t r.1.ΔAC hΔ)
  exact transported_envelope_at_cut r hv hnet hs hn (a := a) (le_max_left ..) hcut
    (hlt.le.trans (hv.in_horizon _ hmem).2)
    (fun hf => hv.honest_only _ hmem (r.2.point.faultyAt_mono hlt.le hf))
    (fun w hwa hwd => ha w (has.trans hwa) (hwd.trans hlt.le))
    hit hlt hE (fun w hw => hOwn w (hw.trans_lt hlt))

omit [Fintype V] [DecidableEq V] in
private theorem awakeOnClosed_of_no_wake {env : Env V} {w : V} {a b : Int}
    (hb : env.awake w b = true) (hn : ∀ u : Int, a < u → u ≤ b → ¬ Wakes env w u) :
    ∀ u : Int, a ≤ u → u ≤ b → env.awake w u = true := by
  intro u hau hub
  suffices h : ∀ k : Nat, a ≤ b - k → env.awake w (b - k) = true by
    have he : b - ((b - u).toNat : Int) = u := by omega
    exact he ▸ h (b - u).toNat (he.symm ▸ hau)
  intro k
  induction k with
  | zero => simpa using fun _ : a ≤ b => hb
  | succ k ih =>
    rw [Nat.cast_succ]
    intro hk
    have he : b - ((k : Int) + 1) = b - k - 1 := by omega
    have hp : a < b - k := by omega
    have hs : env.awake w (b - k) = true := ih hp.le
    rw [he]
    cases hprev : env.awake w (b - k - 1)
    · have hbk : b - (k : Int) ≤ b := by omega
      exact (hn (b - k) hp hbk ⟨hs, hprev⟩).elim
    · rfl

private theorem signed_same_slot_eq (hv : (epbsSystem ep V).Valid r)
    {i j : Nat} {C B : Beacon (Fintype.card V)} {c o : Wire.Object (Fintype.card V)} {y : V}
    (hit : r.2.events[i]? = some (.tick (r.2.key C.proposer) (4 * r.1.ΔAC * C.slot)))
    (hc : c ∈ r.2.releasesAt i) (hC : SignedProposal ep r c C)
    (hslot : B.slot = C.slot) (hB : SignedProposal ep r o B)
    (hObs : o ∈ r.2.Observed) (hView : o ∈ r.2.ViewIdx y j) (hj : j ≤ r.2.events.length)
    (hHonest : r.2.point.HonestAt (r.2.key C.proposer) (r.2.cutTime j)) : o = c ∧ B = C := by
  obtain ⟨itc,hmc,hac,hbc⟩ := hC
  obtain ⟨it,hm,ha,hb⟩ := hB
  have hcRel : r.2.releases (r.2.key C.proposer) c (4 * r.1.ΔAC * C.slot) :=
    ⟨i,Or.inl hit,hc⟩
  have hcSel : C.proposer ∈ r.2.sel (.proposer C.slot) := by
    rw [Run.releasesAt, hit] at hc
    exact r.2.tick_selected _ _ _ hc hac
  have hbSel : B.proposer ∈ r.2.sel (.proposer C.slot) := by
    rw [← hslot]
    apply r.2.selected_of_observed hv hObs (Obj.Contains.refl _) ha
    intro b he
    have hbad : (Model.Msg.item it : Model.Msg (Wire.Item (Fintype.card V))
        (Wire.Body (Fintype.card V))) = .data b := hm.symm.trans he
    contradiction
  have hcard : (r.2.sel (.proposer C.slot)).card ≤ 1 := by
    have hs := hv.selValid (.proposer C.slot)
    change (r.2.sel (.proposer C.slot)).card = min 1 (Fintype.card V) at hs
    omega
  have hk := Finset.card_le_one.mp hcard B.proposer hbSel C.proposer hcSel
  have hsigner : r.2.signerOf o = some (r.2.key C.proposer) := by
    cases o with
    | mk auth msg args =>
      change auth = .signed B.proposer (.proposer B.slot) at ha
      subst auth
      exact congrArg (fun k => some (r.2.key k)) hk
  obtain ⟨k,_,u,hs,hr⟩ := r.2.signed_seen_released hv hj hView hHonest hsigner
  have hoRel : r.2.releases (r.2.key C.proposer) o u := ⟨k,hs,hr⟩
  have eo := released_proposer_item_unique hv.nodup hoRel hcRel hm hmc (hslot ▸ ha) hac
  have ei := Model.Msg.item.inj (hm.symm.trans ((congrArg Model.Obj.msg eo).trans hmc))
  refine ⟨eo, ?_⟩
  rw [hb,hbc,hk,ei]

omit [DecidableEq V] in
private theorem propose_act_views {E : Env V} {T : Family.Local ep (pubOf E)} {s : Nat}
    {it : Wire.Item (Fintype.card V)} {args : List (Wire.Object (Fintype.card V))}
    (hm : (Model.Msg.item it, args) ∈ (Family.act T (.propose s)).2)
    {q : Tally (Fintype.card V)}
    (hq : (Family.act T (.propose s)).1.node.ac.tallies = q :: T.node.ac.tallies) :
    it.slot = s ∧ args = T.seen.filter (fun x => x.auth ≠ .none) ∧
      it.header.heads = q.heads ∧
      WalkInput (Family.params T) q true (eraseState T.node.ac) ∧
      q.frame = eraseFrame (Goldilocks.Node.frame T.node) ∧
      AC.joined (Family.params T) (eraseState T.node.ac) T.time := by
  classical
  let sp := Family.params T
  let A := eraseState T.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame T.node)
  have hr : (Goldilocks.Node.acProposal T.node T.time).2.2 = (AC.proposal sp A Φ T.time).2 := rfl
  have ha : (Goldilocks.Node.acProposal T.node T.time).1.ac = (AC.proposal sp A Φ T.time).1 := rfl
  have hact : (Family.act T (.propose s)).1.node.ac = (AC.proposal sp A Φ T.time).1 := by
    rw [← ha]
    simp only [Family.act]
    split <;> rfl
  simp only [Family.act, hr, AC.proposal] at hm
  rw [hact] at hq
  by_cases hj : AC.joined sp A T.time
  · simp only [hj, not_true_eq_false, ↓reduceIte, List.mem_singleton, Prod.mk.injEq,
      Model.Msg.item.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    simp only [AC.proposal, hj, not_true_eq_false, ↓reduceIte] at hq
    have hq' := (List.cons.inj hq).1
    subst q
    exact ⟨rfl,rfl,rfl,rfl,rfl,hj⟩
  · simp only [hj, not_false_eq_true, ↓reduceIte, List.not_mem_nil] at hm

theorem slot_at_start (L : Family.Local ep (pubOf r.1)) (s : Nat) :
    (Family.params L).slot (4 * r.1.ΔAC * s) = s := by
  let sp := Family.params L
  have hΔ : 1 ≤ (4 : Int) * r.1.ΔAC := by
    have h : (0 : Int) < (4 : Int) * r.1.ΔAC := Int.mul_pos (by decide) r.1.ΔAC_pos
    omega
  have hs : (s : Time) ≤ 4 * r.1.ΔAC * s := by
    calc
      (s : Time) = 1 * s := (one_mul _).symm
      _ ≤ 4 * r.1.ΔAC * s := mul_le_mul_of_nonneg_right hΔ (by positivity)
  change Nat.findGreatest (fun x => sp.toParams.slotTime x ≤ sp.toParams.slotTime s)
    (4 * r.1.ΔAC * s : Time).toNat = s
  rw [Nat.findGreatest_eq_iff]
  exact ⟨Int.toNat_le_toNat hs, fun _ => le_rfl, fun x hx _ =>
    not_le_of_gt (sp.toParams.slotTime_strictMono hx)⟩

private theorem proposal_awake (hv : (epbsSystem ep V).Valid r)
    {i s : Nat} {C : Beacon (Fintype.card V)} (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) :
    r.2.point.AwakeOnClosed (r.2.key C.proposer) (4 * r.1.ΔAC * s)
      (4 * r.1.ΔAC * (s + 1 : Nat)) := by
  let w := r.2.key C.proposer
  let t : Time := 4 * r.1.ΔAC * (s+1 : Nat)
  let a : Time := 4 * r.1.ΔAC * s
  have hpos : 0 < C.slot := by omega
  obtain ⟨hit,o,ho,it,hm,_,_⟩ := hC
  obtain ⟨L,hLt,⟨args,hact,_⟩,⟨q',_,htall,_,huniq⟩,_,hreach⟩ :=
    released_item_propose hpos hit ho hm
  obtain rfl := huniq q hq hk
  have hj := (propose_act_views hact htall).2.2.2.2.2
  rw [hCs] at hit hLt
  obtain ⟨hi,hget⟩ := List.getElem?_eq_some_iff.mp hit
  have hmem : Event.tick w t ∈ r.2.events := hget ▸ List.getElem_mem hi
  apply awakeOnClosed_of_no_wake (hv.tick_awake _ _ hmem)
  intro u hau hut hw
  have h0 : 0 ≤ a := by
    exact mul_nonneg (mul_nonneg (by decide) r.1.ΔAC_pos.le) (by positivity)
  have hr := hv.wake_restart w u (h0.trans_lt hau) (hut.trans (hv.in_horizon _ hmem).2)
    (fun hf => hv.honest_only _ hmem (r.2.point.faultyAt_mono hut hf)) hw
  obtain ⟨k,hk,hgetk⟩ := List.mem_iff_getElem.mp hr
  have hki : k < i := by
    by_contra hn
    rcases (Nat.le_of_not_gt hn).lt_or_eq with hh | rfl
    · have hsort := List.pairwise_iff_getElem.mp hv.sorted i k hi hk hh
      rw [hget,hgetk] at hsort
      rcases hsort with hs | ⟨_,hs⟩
      · exact hut.not_gt hs
      · change 1 ≤ 0 at hs
        omega
    · rw [hget] at hgetk
      cases hgetk
  have hcut := restart_le_atCut r hv w hki (List.getElem?_eq_some_iff.mpr ⟨hk,hgetk⟩)
  let Q := fun U : Family.Local ep (pubOf r.1) => (u : WithBot Time) ≤ U.node.ac.restartTime
  have hL : Q L := hreach Q
    (fun U d h => by unfold Q at *; rwa [act_restartTime])
    (fun U x ds h => by unfold Q at *; rwa [recordOwn_restartTime]) (fun _ _ _ h => h) hcut
  have hslot : (Family.params L).slot L.time = s+1 := hLt.symm ▸ slot_at_start r L (s+1)
  have hcast : ((s+1 : Nat) : Int) - 1 = s := by omega
  unfold AC.joined at hj
  rw [hslot,hcast] at hj
  exact hau.not_ge (WithBot.coe_le_coe.mp (hL.trans hj))

theorem proposed_carrier_views {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) :
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o C ∧
      C.acPayload.heads = q.heads := by
  obtain ⟨htick,o,ho,it,hm,ha,hC⟩ := hC
  obtain ⟨T,_,⟨args,hact,_⟩,⟨q',_,htall,_,huniq⟩,_,_⟩ :=
    released_item_propose hpos htick ho hm
  obtain rfl := huniq q hq hk
  obtain ⟨_,_,hh,_⟩ := propose_act_views hact htall
  refine ⟨o,ho,⟨it,hm,ha,hC⟩,?_⟩
  have eh : C.acPayload.heads = it.header.heads :=
    congrArg (fun B => B.acPayload.heads) hC
  exact eh.trans hh

private theorem proposed_envelope_input {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) :
    ∃ (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)),
      o ∈ r.2.releasesAt i ∧ SignedProposal ep r o C ∧
      WalkInput (Family.params L) q true (eraseState L.node.ac) ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ (eraseState L.node.ac).blocks) ∧
      (∀ B t, (B,t) ∈ (eraseState L.node.ac).blocks →
        ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      (∀ E, (Reads.atCut r (r.2.key C.proposer) i).node.ac.holds E → L.node.ac.holds E) ∧
      (∀ E, Wire.backed L.seen (.envelope E) → Wire.backed o.parts (.envelope E)) := by
  classical
  obtain ⟨htick,o,ho,it,hm,ha,hB⟩ := hC
  obtain ⟨L,_,⟨args,hact,hoeq⟩,⟨q',_,htall,_,huniq⟩,_,hreach⟩ :=
    released_item_propose hpos htick ho hm
  obtain rfl := huniq q hq hk
  obtain ⟨_,hargs,_,hw,hf,_⟩ := propose_act_views hact htall
  have hb : BlockCorrespondence L := hreach BlockCorrespondence (fun _ d h => h.act d)
    (fun _ x ds h => h.recordOwn x ds) (fun _ t tx h => BlockCorrespondence.clock r h t tx)
    (blockCorrespondence_atCut r _ i)
  refine ⟨L,o,ho,⟨it,hm,ha,hB⟩,hw,?_,?_,?_,?_⟩
  · rw [hf,hb.erase]
    exact fun _ h => hb.frame h
  · rw [hf,hb.erase]
    exact fun _ _ h _ hd hr => hb.frame_eq h hd hr
  · intro E he
    exact hreach (fun U => U.node.ac.holds E)
      (fun U d ⟨t,ht⟩ => ⟨t,act_envelopes_subset U d ht⟩)
      (fun U x ds ⟨t,ht⟩ => ⟨t,recordOwn_envelopes_subset U x ds ht⟩)
      (fun _ _ _ h => h) he
  · rintro E ⟨x,hx,hxm,hxa⟩
    have hcarried : x ∈ o.carried := by
      rw [hoeq]
      change x ∈ args
      rw [hargs]
      have hn : x.auth ≠ .none := by
        rw [show x.auth = .signed E.signer .builder from hxa]
        intro he
        cases he
      exact List.mem_filter.mpr ⟨hx,decide_eq_true hn⟩
    exact ⟨x,Obj.Contains.step hcarried (Obj.Contains.refl x),hxm,hxa⟩

open Classical in
private theorem proposed_slot_filtered_heads {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hs : (Family.params (Reads.atCut r (r.2.key C.proposer) i)).slot
      q.time = s + 1) :
    let held := C.acPayload.heads.held.filter fun b => b.slot + 1 = C.slot
    (⟨held,C.acPayload.heads.support ∩ held⟩ : Declaration (Fintype.card V) Node) = q.heads := by
  classical
  have hpos : 0 < C.slot := by omega
  obtain ⟨_,_,_,hc⟩ := proposed_carrier_views r hC hpos hq hk
  obtain ⟨htick,o,ho,it,hm,_,_⟩ := hC
  obtain ⟨L,_,⟨args,hact,_⟩,⟨q',_,htall,_,huniq⟩,_,_⟩ :=
    released_item_propose hpos htick ho hm
  obtain rfl := huniq q hq hk
  obtain ⟨_,_,_,hw,_,_⟩ := propose_act_views hact htall
  have hp : q.heads = (eraseState L.node.ac).headView q.frame s ⊤ := by
    rw [walkInput_views _ _ hw]
    simp [AC.views, show (Family.params L).slot q.time = s + 1 from hs]
    rfl
  have hSupport : q.heads.support ⊆ q.heads.held := by
    rw [hp]
    exact fun _ hb => (mem_read_support.mp hb).1
  have hHeld : ∀ b ∈ q.heads.held, b.slot + 1 = C.slot := by
    intro b hb
    rw [hp] at hb
    obtain ⟨_,_,hbs,_⟩ := mem_read_held.mp hb
    rw [hbs,hCs]
  dsimp only
  rw [hc]
  rw [Finset.filter_true_of_mem hHeld, Finset.inter_eq_left.mpr hSupport]

private theorem proposed_walkInput {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) :
    let sp := Family.params (Reads.atCut r (r.2.key C.proposer) i)
    ∃ P, WalkInput sp q true P ∧ Set.InjOn Goldilocks.Block.root q.frame.tree := by
  obtain ⟨L,_,q',_,hw,_,huniq,_,_,_,_⟩ := proposed_walk hC hpos
  obtain rfl := huniq q hq hk
  have hno : q.emittedHead = none := (congrArg Tally.emittedHead (List.cons.inj hw).1).symm
  have hq' : {q with emittedHead := none} = q := by cases q; simp_all
  have hFrame := (proposer_tally_domain (Family.params L) _ _ _ hw).1
  change ∃ P, WalkInput (Family.params L) q true P ∧ _
  refine ⟨eraseState L.node.ac, ?_, ?_⟩
  · unfold WalkInput
    refine Eq.trans ?_ (congrArg (fun x : Tally (Fintype.card V) =>
      x :: (eraseState L.node.ac).tallies) hq'.symm)
    have ht : q.time = 4 * r.1.ΔAC * C.slot := (congrArg Tally.time (List.cons.inj hw).1).symm
    rw [hFrame, ht]
    exact hw
  · rw [hFrame]
    exact fun _ hB _ hD hr => erased_frame_root_unique L _ hB _ hD hr

/-- The status bound by a proposal at its parent: the proposer's walk tip keeps a refined
anchor's status or takes the status chosen at the parent from the proposer's own state. -/
theorem proposed_parent_status {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot) :
    ∃ L : Family.Local ep (pubOf r.1), L.time = 4 * r.1.ΔAC * C.slot ∧
      let sp := Family.params L
      let A := eraseState L.node.ac
      let Φ := eraseFrame (Goldilocks.Node.frame L.node)
      let t : Time := 4 * r.1.ΔAC * C.slot
      ∃ q ∈ Reads.talliesAt r (r.2.key C.proposer) i, q.kind = .proposer ∧
        WalkInput sp q true A ∧ q.frame = Φ ∧
        (Φ.F ∈ Φ.tree → ∀ a dom, q.walkDomain = some (a, dom) →
          ∃ B ∈ Φ.tree, C.parent = some B.root ∧ ∃ st : Status,
            C.acPayload.parentPayload =
              (if st = .full then some B.acPayload.bid.digest else none) ∧
            ((B = AC.beacon sp Φ a ∧ a.status ≠ .pending ∧ st = a.status) ∨
              st = chooseStatus Φ a (sp.slot t) B q.heads
                (AC.splitCount sp A Φ (sp.slot t) true B) dom A.holds id)) := by
  obtain ⟨L,htime,q,hq,hw,hk,_,hpar,hpay,_,_⟩ := proposed_walk hC hpos
  have hno : q.emittedHead = none := (congrArg Tally.emittedHead (List.cons.inj hw).1).symm
  have hq' : {q with emittedHead := none} = q := by cases q; simp_all
  have hFrame := (proposer_tally_domain (Family.params L) _ _ _ hw).1
  have ht : q.time = 4 * r.1.ΔAC * C.slot := (congrArg Tally.time (List.cons.inj hw).1).symm
  refine ⟨L,htime,q,hq,hk,?_,hFrame,?_⟩
  · unfold WalkInput
    refine Eq.trans ?_ (congrArg (fun x : Tally (Fintype.card V) =>
      x :: (eraseState L.node.ac).tallies) hq'.symm)
    rw [hFrame, ht]
    exact hw
  · intro hF a dom hd
    obtain ⟨B,hB,hh,_,hs⟩ := proposer_walk_tip_status (Family.params L) _ _ _
      (fun _ hB _ hD hr => erased_frame_root_unique L _ hB _ hD hr) hF hw hd
    refine ⟨B,hB,hh ▸ hpar,_,hh ▸ hpay,?_⟩
    exact hs

private theorem slot_start_le_cast (L : Family.Local ep (pubOf r.1)) (s : Nat) {t : Time}
    (hs : (Family.params L).slot t = s + 1) : 4 * r.1.ΔAC * (s + 1 : Nat) ≤ t := by
  let sp := Family.params L
  change Nat.findGreatest (fun x => sp.toParams.slotTime x ≤ t) t.toNat = s + 1 at hs
  exact (Nat.findGreatest_eq_iff.mp hs).2.1 (by omega)

private theorem proposed_cast_early (hv : (epbsSystem ep V).Valid r)
    {s j : Nat} {C : Beacon (Fintype.card V)} {y : V} {qy : Tally (Fintype.card V)}
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h) (hs : h.slot = s + 1)
    (hUnique : ∀ B ∈ qy.frame.tree, B.slot = s + 1 → B = C)
    (hF : qy.frame.F ∈ qy.frame.tree) (hFs : qy.frame.F.slot ≤ s + 1)
    (hLocks : let sp := Family.params (Reads.atCut r y j)
      ∀ A, WalkInput sp qy false A → ∀ l ∈ A.locks, ∀ B ∈ qy.frame.tree,
        B.root = l.target.root → B.slot < s + 1 ∨ B.slot = s + 1 ∧ l.target.status = .pending)
    (ht : qy.time < 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC) :
    h.target = ⟨C.root,.pending⟩ := by
  let sp := Family.params (Reads.atCut r y j)
  obtain ⟨A,_,hys,_,_,hr,hw,_,_,_,_,⟨self,e,he,hm⟩,_⟩ := walkInput_of_head_cast r hv hyq hh
  have hslot : sp.slot qy.time = s+1 := hys.symm.trans hs
  have hEarly : qy.time < sp.ts (sp.slot qy.time) + sp.Δ := by
    rw [hslot]
    exact ht
  have hLock : ∀ l ∈ A.locks, ∀ B ∈ qy.frame.tree, B.root = l.target.root →
      B.slot < sp.slot qy.time ∨ B.slot = sp.slot qy.time ∧ l.target.status = .pending := by
    rw [hslot]
    exact hLocks A hw
  have hAnchor := anchor_pending_at_origin sp A qy.frame qy.time hr hF
    (hslot.symm ▸ hFs) hLock
  obtain ⟨B,hB,hBs,hb⟩ := tryHead_early_target sp A qy.frame qy.time self hr hF hEarly hAnchor he hm
  rw [hUnique B hB (hBs.trans hs)] at hb
  exact hb

/-- The status comparison in A1.1 uses only the score views and split premises.
The FULL domain and matching walk replays already imply a binding on both sides. -/
theorem proposed_cast_status_eq (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {C : Beacon (Fintype.card V)} {y : V}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp qy : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer)
    (hpt : qp.time = 4 * r.1.ΔAC * (s + 1 : Nat))
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    {ap ay : Node} {dp dy : Node → Prop}
    (hpd : qp.walkDomain = some (ap, dp)) (hyd : qy.walkDomain = some (ay, dy))
    {P Y : State (Fintype.card V)}
    (hP : WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qp true P)
    (hY : WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qy false Y) :
    let sp := Family.params (Reads.atCut r (r.2.key C.proposer) i)
    ScoreViewAgree C.acPayload.heads qy.heads →
      ∀ B ∈ qp.frame.tree, B.slot < s →
      (dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩) → (dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩) →
      (ForkChoice.parentViable qp.frame B ↔ ForkChoice.parentViable qy.frame B) →
      chooseStatus qp.frame ap (s+1) B C.acPayload.heads
        (AC.splitCount sp P qp.frame (s+1) true B) dp P.holds id =
      chooseStatus qy.frame ay (s+1) B qy.heads
        (AC.splitCount sp Y qy.frame (s+1) false B) dy Y.holds id := by
  let L := Reads.atCut r (r.2.key C.proposer) i
  let sp := Family.params L
  have hpos : 0 < C.slot := by omega
  obtain ⟨_,_,_,hc⟩ := proposed_carrier_views r hC hpos hpq hpk
  obtain ⟨_,_,hpr⟩ := proposed_walkInput r hC hpos hpq hpk
  obtain ⟨_,_,_,_,_,hyr,_⟩ := walkInput_of_head_cast r hv hyq hh
  have hps : sp.slot qp.time = s+1 := hpt ▸ slot_at_start r L (s+1)
  dsimp only
  rw [hc]
  intro hhead B hB hs hfull hempty hparent
  exact walk_eq_of_views_and_domain sp hP hY hpd hyd hpr hyr htree hB hs.le hhead
    (tally_proposer_support sp P hP hps) (fun h => (hs.ne h).elim) hfull hempty (fun _ => hparent)

private theorem proposed_cast_opponents (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {C : Beacon (Fintype.card V)} {y : V}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp qy : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer)
    (hpt : qp.time = 4 * r.1.ΔAC * (s + 1 : Nat))
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h) (hs : h.slot = s + 1)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    (hSync : AdmissionSync ep r s State.heads qp.heads)
    (hj : j + 1 ≤ r.2.events.length)
    (hHonest : r.2.point.HonestAt y qy.time)
    {P Y : State (Fintype.card V)}
    (hP : WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qp true P)
    (hY : WalkInput (Family.params (Reads.atCut r y j)) qy false Y)
    (hyPool : Y.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads)
    (hCA : C ∈ Y.blocks.map Prod.fst)
    (hUnique : ∀ B ∈ qy.frame.tree, B.slot = s + 1 → B = C)
    (hProposal : AC.uniqueProposal (Family.params (Reads.atCut r y j)) Y qy.frame (s + 1) C)
    (hd : Y.declarations C.root = qp.heads)
    (hRes : ∀ v ∈ (Y.headView qy.frame s (Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (s + 1)))).support,
        v ∈ qp.heads.held → P.headStamp qp.frame v < ⊤)
    (hBack : qy.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC →
        (∀ v ∈ qp.heads.held, Y.heads.counts v) ∧
        (∀ v ∈ qp.heads.support, Y.headStamp qy.frame v < ⊤)) :
    ∀ B ∈ qp.frame.tree, B.slot ≤ s →
      let a : Node := ⟨B.root,.pending⟩
      opponents qy.frame qy.heads a ⊆ opponents qp.frame C.acPayload.heads a ∧
      (qy.time = 4 * r.1.ΔAC * (s+1 : Nat) + r.1.ΔAC →
        opponents qy.frame qy.heads a = opponents qp.frame C.acPayload.heads a) := by
  let L := Reads.atCut r (r.2.key C.proposer) i
  let sp := Family.params L
  have hpos : 0 < C.slot := by omega
  obtain ⟨_,_,_,hc⟩ := proposed_carrier_views r hC hpos hpq hpk
  obtain ⟨_,_,hpr⟩ := proposed_walkInput r hC hpos hpq hpk
  obtain ⟨_,_,hys,_,_,hyr,_,_,_,_⟩ := walkInput_of_head_cast r hv hyq hh
  have hps : sp.slot qp.time = s+1 := hpt ▸ slot_at_start r L (s+1)
  have hySlot : sp.slot qy.time = s+1 := hys.symm.trans hs
  have hFreeze : Goldilocks.AC.freeze sp (s+1) = 4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
    unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
    have h : ((s+1 : Nat) : Int) - 1 = s := by omega
    rw [h]
    rfl
  have hHeld v (hv : v ∈ (Y.headView qy.frame s
      (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s+1)))).held) := by
    rw [hFreeze] at hv
    refine admissionSync_frozen hSync hj (fun _ _ h => hyPool h) ?_ _ hv
    intro u hu hFault
    have ht := slot_start_le_cast r L s hySlot
    have hΔ := r.1.ΔAC_pos
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at ht
    have hle : u ≤ qy.time := hu.le.trans (le_trans
      (Int.add_le_add_left (show 3 * r.1.ΔAC ≤ 4 * r.1.ΔAC from by
        exact Int.mul_le_mul_of_nonneg_right (by decide) hΔ.le) _) ht)
    exact hHonest (r.2.point.faultyAt_mono hle hFault)
  intro B hB hsB
  rw [hc]
  obtain ⟨hf,hr⟩ := opponents_of_walkInputs sp hP hY hps hySlot hpr hyr htree hProposal hCA
    (fun b hb => hUnique b hb.1 hb.2.1) hd hHeld hRes hB hsB
  exact ⟨hf,fun ht => hr (hBack ht).1 (hBack ht).2⟩

/-- At an actual cast, agreement on the earlier tree reduces cross-reader HEAD
resolution to transport of envelope receipts. The cast's post-event pools are used
only for admission, never to resolve a target in the pre-cast walk. -/
private theorem proposed_cast_opponents_of_envelopes (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {C : Beacon (Fintype.card V)} {y : V}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp qy : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer)
    (hpt : qp.time = 4 * r.1.ΔAC * (s + 1 : Nat))
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h) (hs : h.slot = s + 1)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    (hCy : C ∈ qy.frame.tree) (hSync : AdmissionSync ep r s State.heads qp.heads)
    (hHonest : r.2.point.HonestAt y qy.time)
    (hUnique : ∀ B ∈ qy.frame.tree, B.slot = s + 1 → B = C)
    (hDecl : ∀ Y, WalkInput (Family.params (Reads.atCut r y j)) qy false Y →
      AC.uniqueProposal (Family.params (Reads.atCut r y j)) Y qy.frame (s + 1) C ∧
        Y.declarations C.root = qp.heads)
    (hCounts : qy.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC →
      ∀ Y, WalkInput (Family.params (Reads.atCut r y j)) qy false Y →
        ∀ v ∈ qp.heads.held, Y.heads.counts v)
    (hForward : ∀ Y, WalkInput (Family.params (Reads.atCut r y j)) qy false Y →
      ∀ E u, (E, u) ∈ Y.envelopes → u < 4 * r.1.ΔAC * s + 3 * r.1.ΔAC →
        (Reads.atCut r (r.2.key C.proposer) i).node.ac.holds E)
    (hReverse : qy.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC →
      ∀ (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)),
        WalkInput (Family.params L) qp true (eraseState L.node.ac) →
        o ∈ r.2.releasesAt i → SignedProposal ep r o C →
      ∀ Y, WalkInput (Family.params (Reads.atCut r y j)) qy false Y →
        ∀ E, L.node.ac.holds E → Y.holds E) :
    ∀ B ∈ qp.frame.tree, B.slot ≤ s →
      let a : Node := ⟨B.root,.pending⟩
      opponents qy.frame qy.heads a ⊆ opponents qp.frame C.acPayload.heads a ∧
      (qy.time = 4 * r.1.ΔAC * (s+1 : Nat) + r.1.ΔAC →
        opponents qy.frame qy.heads a = opponents qp.frame C.acPayload.heads a) := by
  have hpos : 0 < C.slot := by omega
  obtain ⟨L,o,ho,hSigned,hP,hPB,hPR,hPersist,_⟩ := proposed_envelope_input r hC hpos hpq hpk
  obtain ⟨Y,_,_,_,_,_,hY,hpool,_,hYB,hYR,_⟩ := walkInput_of_head_cast r hv hyq hh
  obtain ⟨e,he,_⟩ := cast_event r hv hyq hh
  have hj : j + 1 ≤ r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨u,hu⟩ := hYB C hCy
  refine proposed_cast_opponents r hv hCs hC hpq hpk hpt hyq hh hs htree hSync hj hHonest
    hP hY hpool (List.mem_map.mpr ⟨(C,u),hu,rfl⟩) hUnique (hDecl Y hY).1 (hDecl Y hY).2 ?_ ?_
  · intro v hv _
    refine headStamp_of_earlier_support hv htree.symm
      (fun B u hb hroot D hD hDroot => hYR B u hb D hD (hDroot.trans hroot.symm)) hPB ?_
    intro _ E u hE hcut
    have hFreeze : Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (s+1) =
        4 * r.1.ΔAC * s + 3 * r.1.ΔAC := by
      unfold Goldilocks.AC.freeze Goldilocks.AC.ACParams.ts
      rw [show ((s+1 : Nat) : Int) - 1 = s by omega]
      rfl
    rw [hFreeze] at hcut
    exact hPersist E (hForward Y hY E u hE
      (WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp hcut)))
  · intro ht
    refine ⟨hCounts ht Y hY, ?_⟩
    intro v hv
    have hps : (Family.params L).slot qp.time = s+1 := hpt ▸ slot_at_start r L (s+1)
    have hheads : qp.heads = (eraseState L.node.ac).headView qp.frame s ⊤ := by
      rw [walkInput_views _ _ hP]
      simp [AC.views, hps]
      rfl
    rw [hheads] at hv
    exact headStamp_of_earlier_support hv htree
      (fun B u hb hroot D hD hDroot => hPR B u hb D hD (hDroot.trans hroot.symm)) hYB
      (fun _ E u hE _ => hReverse ht L o hP ho hSigned Y hY E ⟨u,hE⟩)

end Run

end Consensus.EpbsGoldilocks

end

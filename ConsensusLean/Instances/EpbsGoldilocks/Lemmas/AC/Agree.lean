module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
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

-- The cast extraction, transport invariants, and agreement use the same local witnesses.
set_option linter.style.longFile 4600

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

private theorem beacon_of_root {Φ : Frame sp.n} {B : Beacon sp.n} {x : Node}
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
    (heads votes : Declaration sp.n Node) (ptc : PtcDeclaration sp.n) (dom : Node → Prop)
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
      let status := if initial = .pending then chooseStatus Φ a s B heads ptc dom signed id votes
        else initial
      have hStatus : B.slot = s → status = .pending := by
        intro hs
        simp [status, hInitial hs, chooseStatus, hs]
      rw [headWalk]
      dsimp only
      generalize hstatus : (if initial = .pending then
        chooseStatus Φ a s B heads ptc dom signed id votes else initial) = status' at *
      split
      · rename_i h
        exact ih h.choose .pending h.choose_spec.1.1 (fun _ => rfl)
      · exact ⟨B,hB,rfl,fun hs => hstatus.symm.trans (hStatus hs)⟩

/-- The early gate admits only a current-slot walk tip, and never retreats it. If the
anchor is already at the current slot, it must itself still be PENDING. -/
theorem tryHead_early_target (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hEarly : t < sp.ts (sp.slot t) + sp.Δ)
    (hAnchor : let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false).1) Φ t
      (AC.beacon sp Φ a).slot = sp.slot t → a.status = .pending)
    {e : AC.Em sp} (he : e ∈ (AC.tryHead sp A Φ t self).2) {v : HeadVote sp.n}
    (hv : e.msg = .head v) :
    ∃ B ∈ Φ.tree, B.slot = v.slot ∧ v.target = ⟨B.root,.pending⟩ := by
  classical
  let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false).1) Φ t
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

private theorem optimistic_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ qs, (AC.optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  classical
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record
    split <;> rfl
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact ⟨[], rfl, by simp⟩
    | exact ⟨[_], rfl, by simp⟩
    | (simp only [record]; first | exact ⟨[], rfl, by simp⟩ | exact ⟨[_], rfl, by simp⟩)

/-- Recover the exact pre-cast input from the new voter tally. The optimistic tally
that `tryHead` can append after the cast carries no emitted ballot. -/
theorem tryHead_cast (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, ∀ h, q.emittedHead = some h → q.kind = .voter ∧ q.frame = Φ ∧ q.time = t ∧
        h.slot = sp.slot t ∧ t ≤ sp.ts (sp.slot t) + sp.Δ ∧ AC.joined sp A t ∧
        WalkInput sp q false A ∧ ∃ e ∈ (AC.tryHead sp A Φ t self).2, e.msg = .head h := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨[],rfl,by simp⟩
  rename_i hgate
  have hjoined : AC.joined sp A t := Classical.not_not.mp (not_or.mp hgate).1
  have htime := le_of_not_gt (not_or.mp (not_or.mp hgate).2).2
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  dsimp only
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  split
  · exact ⟨[],rfl,by simp⟩
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.kind = .voter ∧ q.frame = Φ ∧
      q.time = t ∧ q.emittedHead = none := by
    rw [← hT]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨q₀,hU,hkind,hframe,ht,hno⟩ := hshape
  split
  · refine ⟨[q₀], hU, ?_⟩
    intro q hq h hh
    obtain rfl := List.mem_singleton.mp hq
    rw [hno] at hh
    cases hh
  let ready := fun x => ∀ C ∈ Φ.tree, Extends Φ ⟨C.root,.full⟩ x →
    ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot,p.root,p.payload⟩,u) ∈ A.observations) id
  let x := if ready H then H else (Confirmation.deepest Φ fun x =>
    Extends Φ ⟨Φ.F.root,.pending⟩ x ∧ Extends Φ x H ∧ ready x).getD ⟨Φ.F.root,.pending⟩
  let b : HeadVote sp.n := ⟨self,sp.slot t,AC.present x ((AC.beacon sp Φ x).slot == sp.slot t)⟩
  let R := AC.receive sp {U with
    voted := sp.slot t
    tallies := U.tallies.modifyHead fun q => {q with emittedHead := some b}} t (.head b)
  obtain ⟨qs,hqs,hall⟩ := optimistic_tallies sp R Φ t
  refine ⟨qs ++ [{q₀ with emittedHead := some b}], ?_, ?_⟩
  · rw [hqs, List.append_assoc]
    change qs ++ List.modifyHead (fun q => {q with emittedHead := some b}) U.tallies = _
    rw [hU]
    rfl
  · intro q hq h hh
    rcases List.mem_append.mp hq with hq | hq
    · rw [hall _ hq] at hh
      cases hh
    · obtain rfl := List.mem_singleton.mp hq
      obtain rfl := Option.some.inj hh
      refine ⟨hkind,hframe,ht,rfl,htime,hjoined,?_,_,List.mem_singleton_self _,rfl⟩
      have hq₀ : {q₀ with emittedHead := none} = q₀ := by cases q₀; simp_all
      unfold WalkInput
      change (AC.walk sp A q₀.frame q₀.time false).1.tallies = {q₀ with emittedHead := none} :: _
      rw [hq₀, hframe, ht]
      exact hT.trans hU

private theorem deepest_mem {Φ : Frame sp.n} {p : Node → Prop} {x : Node}
    (hx : Confirmation.deepest Φ p = some x) : p x := by
  unfold Confirmation.deepest at hx
  split at hx
  · rename_i h
    exact (Option.some.inj hx) ▸ h.choose_spec.1
  · cases hx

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

private theorem anchor_pending_at_origin (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (hroot : Set.InjOn Goldilocks.Block.root Φ.tree) (hF : Φ.F ∈ Φ.tree)
    (hFslot : Φ.F.slot ≤ sp.slot t)
    (hLocks : ∀ l ∈ A.locks, ∀ B ∈ Φ.tree, B.root = l.target.root →
      B.slot < sp.slot t ∨ B.slot = sp.slot t ∧ l.target.status = .pending) :
    let a := AC.anchor sp (AC.unlock sp A Φ t (AC.views sp A Φ t false).1) Φ t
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
  let U := AC.unlock sp A Φ t (AC.views sp A Φ t false).1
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

open Classical in
private theorem screened_eq {α : Type} (decl : Declaration n α) (ok : Ballot n α → Prop)
    (hSupport : decl.support ⊆ decl.held) (hHeld : ∀ b ∈ decl.held, ok b) :
    let held := decl.held.filter ok
    (⟨held, decl.support ∩ held⟩ : Declaration n α) = decl := by
  classical
  have he : decl.held.filter ok = decl.held := by
    ext b
    exact Finset.mem_filter.trans ⟨And.left,fun h => ⟨h,hHeld b h⟩⟩
  dsimp only
  rw [he, Finset.inter_eq_left.mpr hSupport]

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
    {d e : Declaration n Node} {p q : PtcDeclaration n} {dp dy : Node → Prop}
    {P Y : State n} (hs : B.slot ≤ s) (hhead : ScoreViewAgree d e)
    (hgeom : ∀ v ∈ d.held, v ∈ d.support → ∀ st : Status,
      Extends Φ ⟨B.root,st⟩ v.target ↔ Extends Ψ ⟨B.root,st⟩ v.target)
    (hptc : B.slot = s → ScoreViewAgree p q)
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
  · have hpq := hptc heq
    have hMaj : directMajority B p ↔ directMajority B q := by
      unfold directMajority
      rw [hpq.1, score_eq_of_view hpq (fun _ _ _ => Iff.rfl) false]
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
    {dp dy : Node → Prop} {s : Nat} {B : Beacon sp.n} {pc yc : PtcDeclaration sp.n}
    (hP : WalkInput sp qp true P) (hY : WalkInput sp qy false Y)
    (hp : qp.walkDomain = some (a, dp)) (hy : qy.walkDomain = some (b, dy))
    (hpr : Set.InjOn Goldilocks.Block.root qp.frame.tree)
    (hyr : Set.InjOn Goldilocks.Block.root qy.frame.tree)
    (htree : {C ∈ qp.frame.tree | C.slot ≤ s} = {C ∈ qy.frame.tree | C.slot ≤ s})
    (hB : B ∈ qp.frame.tree) (hs : B.slot ≤ s) (hhead : ScoreViewAgree qp.heads qy.heads)
    (hres : ∀ v ∈ qp.heads.support, ∃ C ∈ qp.frame.tree, C.root = v.target.root ∧ C.slot ≤ s)
    (hptc : B.slot = s → ScoreViewAgree pc yc)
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
    q.heads = (AC.views sp A q.frame q.time proposer).1 ∧
    q.ptc = some (AC.views sp A q.frame q.time proposer).2 := by
  have hq := (List.cons.inj h).1
  exact ⟨(congrArg Tally.heads hq).symm, (congrArg Tally.ptc hq).symm⟩

private theorem tally_proposer_support (A : State sp.n) {q : Tally sp.n}
    (h : WalkInput sp q true A) {s : Nat} (hs : sp.slot q.time = s + 1) :
    ∀ v ∈ q.heads.support, ∃ B ∈ q.frame.tree, B.root = v.target.root ∧ B.slot ≤ s := by
  intro v hv
  rw [(walkInput_views sp A h).1] at hv
  have hv : v ∈ (A.headView q.frame s ⊤).support := by
    simpa [AC.views, hs] using hv
  obtain ⟨u,_,hslot,_⟩ := mem_read_held.mp (mem_read_support.mp hv).1
  obtain ⟨B,hB,hr,hBs,_⟩ := (headStamp_lt_iff.mp (mem_read_support.mp hv).2).1
  exact ⟨B,hB,hr,hBs.trans hslot.le⟩

private theorem views_of_unique_block (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    {s : Nat} {C : Beacon sp.n} (hs : sp.slot t = s + 1)
    (hC : C ∈ Φ.tree) (hCs : C.slot = s + 1) (hCA : C ∈ A.blocks.map Prod.fst)
    (hUnique : ∀ B ∈ Φ.tree, B.slot = s + 1 → B = C) :
    let cut := Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1))
    (AC.views sp A Φ t false).1 = (A.headView Φ s cut).merge s [(A.declarations C.root).1]
      (fun _ => True) (fun v => A.headStamp Φ v < ⊤) ∧
    (AC.views sp A Φ t false).2 = (A.ptcView Φ s cut).merge s [(A.declarations C.root).2]
      (fun _ => True) (fun v => A.ptcStamp Φ v < ⊤) := by
  classical
  let filter := fun B : Beacon sp.n => decide (B ∈ Φ.tree ∧ B.slot = s + 1)
  let xs := (A.blocks.map Prod.fst).filter filter
  have hall : ∀ B ∈ xs, B = C := by
    intro B hB
    obtain ⟨hB,hBs⟩ := of_decide_eq_true (List.mem_filter.mp hB).2
    exact hUnique B hB hBs
  have hnonempty : C ∈ xs := List.mem_filter.mpr ⟨hCA, decide_eq_true ⟨hC,hCs⟩⟩
  have merge_same {α : Type} (base decl : Declaration sp.n α)
      (get : Beacon sp.n → Declaration sp.n α)
      (hget : get C = decl) (resolved : Ballot sp.n α → Prop) :
      ∀ ys : List (Beacon sp.n), (∀ B ∈ ys, B = C) → C ∈ ys →
        base.merge s (ys.map get) (fun _ => True) resolved =
          base.merge s [decl] (fun _ => True) resolved := by
    intro ys
    induction ys generalizing base with
    | nil => simp
    | cons B ys ih =>
      intro hys _
      obtain rfl := hys B List.mem_cons_self
      rw [List.map_cons, hget]
      cases ys with
      | nil => rfl
      | cons D ys =>
        change (base.merge s [decl] (fun _ => True) resolved).merge s
          ((D :: ys).map get) (fun _ => True) resolved = _
        rw [ih _ (fun b hb => hys b (List.mem_cons_of_mem _ hb))
          (hys D (by simp) ▸ List.mem_cons_self)]
        simp only [Declaration.merge, List.foldl_cons, List.foldl_nil, Finset.union_assoc,
          Finset.union_idempotent]
  simpa only [AC.views, hs, Nat.succ_ne_zero, ite_false, dite_false, Bool.false_eq_true,
    Nat.add_sub_cancel] using And.intro
    (merge_same (A.headView Φ s _) _ (fun B => (A.declarations B.root).1) rfl
      (fun v => A.headStamp Φ v < ⊤) xs hall hnonempty)
    (merge_same (A.ptcView Φ s _) _ (fun B => (A.declarations B.root).2) rfl
      (fun v => A.ptcStamp Φ v < ⊤) xs hall hnonempty)

private theorem opponents_of_earlier_views {Φ Ψ : Frame n} {base declared : Declaration n Node}
    {s : Nat} {verified resolved : HeadVote n → Prop}
    (hpr : Set.InjOn Goldilocks.Block.root Φ.tree) (hyr : Set.InjOn Goldilocks.Block.root Ψ.tree)
    (htree : {C ∈ Φ.tree | C.slot ≤ s} = {C ∈ Ψ.tree | C.slot ≤ s})
    (hbase : base.support ⊆ base.held) (hdecl : declared.support ⊆ declared.held)
    (hHeld : ∀ v ∈ base.held, v ∈ declared.held ∨
      1 < (declared.held.filter fun w => w.signer = v.signer).card)
    (hRes : ∀ v ∈ base.support, v ∈ declared.held → v ∈ declared.support)
    (hback : ∀ v ∈ declared.held, v.slot = s ∧ verified v)
    (hp : ∀ v ∈ declared.support, ∃ C ∈ Φ.tree, C.root = v.target.root ∧ C.slot ≤ s)
    (hy : ∀ v ∈ base.support, ∃ C ∈ Ψ.tree, C.root = v.target.root ∧ C.slot ≤ s)
    {B : Beacon n} (hB : B ∈ Φ.tree) (hs : B.slot ≤ s) :
    let M := base.merge s [declared] verified resolved
    opponents Ψ M ⟨B.root,.pending⟩ ⊆ opponents Φ declared ⟨B.root,.pending⟩ ∧
    ((∀ v ∈ declared.support, resolved v) →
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
  refine ⟨hf,fun hresolved => Finset.Subset.antisymm hf ?_⟩
  exact opponents_superset_of_merge hdecl hback hresolved fun v hv =>
    ⟨(geo v (hp v hv)).1.mpr,(geo v (hp v hv)).2.mpr⟩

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
    (hC : C ∈ qy.frame.tree) (hCs : C.slot = s + 1) (hCA : C ∈ Y.blocks.map Prod.fst)
    (hUnique : ∀ B ∈ qy.frame.tree, B.slot = s + 1 → B = C)
    (hd : (Y.declarations C.root).1 = qp.heads)
    (hHeld : ∀ v ∈ (Y.headView qy.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).held,
      v ∈ qp.heads.held ∨ 1 < (qp.heads.held.filter fun w => w.signer = v.signer).card)
    (hRes : ∀ v ∈ (Y.headView qy.frame s
        (Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (s + 1)))).support,
      v ∈ qp.heads.held → P.headStamp qp.frame v < ⊤)
    {B : Beacon sp.n} (hB : B ∈ qp.frame.tree) (hs : B.slot ≤ s) :
    opponents qy.frame qy.heads ⟨B.root,.pending⟩ ⊆ opponents qp.frame qp.heads ⟨B.root,.pending⟩ ∧
      ((∀ v ∈ qp.heads.support, Y.headStamp qy.frame v < ⊤) →
        opponents qy.frame qy.heads ⟨B.root,.pending⟩ =
          opponents qp.frame qp.heads ⟨B.root,.pending⟩) := by
  have hv := (views_of_unique_block sp Y qy.frame qy.time hys hC hCs hCA hUnique).1
  have hp : qp.heads = P.headView qp.frame s ⊤ := by
    rw [(walkInput_views sp P hP).1]
    simp [AC.views, hps]
  rw [(walkInput_views sp Y hY).1, hv, hd]
  refine opponents_of_earlier_views hpr hyr htree (fun _ hm => (mem_read_support.mp hm).1) ?_
    hHeld ?_ ?_ (tally_proposer_support sp P hP hps) ?_ hB hs
  · rw [hp]
    exact fun _ hm => (mem_read_support.mp hm).1
  · intro v hv hd
    rw [hp] at hd ⊢
    exact mem_read_support.mpr ⟨hd,hRes v hv (hp.symm ▸ hd)⟩
  · intro v hv
    rw [hp] at hv
    exact ⟨(mem_read_held.mp hv).choose_spec.2.1, trivial⟩
  · exact fun v hv => headView_support_target Y qy.frame s _ hv

private theorem receive_tallies (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).tallies = A.tallies := by
  cases m <;> simp only [AC.receive] <;> try (split <;> rfl)

private theorem regular_tallies (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    ∃ qs, (AC.regular sp A Φ t s).tallies = qs ++ A.tallies ∧
      ∀ q ∈ qs, q.emittedHead = none := by
  unfold AC.regular
  dsimp only
  split
  · exact ⟨[_],rfl,by simp⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨[_],rfl,by simp⟩

private def CastInput (post : State sp.n) (q : Tally sp.n) : Prop :=
  ∀ h, q.emittedHead = some h → ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
    q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
    Set.InjOn Goldilocks.Block.root q.frame.tree ∧
    WalkInput sp q false A ∧ A.heads ⊆ post.heads ∧ A.ptc ⊆ post.ptc ∧
    (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
    (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
    ∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h

private theorem castInput_none {U : State sp.n} {q : Tally sp.n} (h : q.emittedHead = none) :
    CastInput sp U q := by
  intro b hb
  rw [h] at hb
  cases hb

private def CastAppend (pre post : State sp.n) (t : Time) : Prop :=
  pre.heads ⊆ post.heads ∧ pre.ptc ⊆ post.ptc ∧
    ∃ qs, post.tallies = qs ++ pre.tallies ∧
      ∀ q ∈ qs, CastInput sp post q ∧ (q.emittedHead ≠ none → q.time = t)

private theorem CastAppend.of_eq {A U : State sp.n} {t : Time} (h : U.tallies = A.tallies)
    (hh : U.heads = A.heads := by rfl) (hp : U.ptc = A.ptc := by rfl) :
    CastAppend sp A U t := ⟨hh ▸ List.Subset.refl _, hp ▸ List.Subset.refl _, [], h, by simp⟩

private theorem receive_pools (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.heads ⊆ (AC.receive sp A t m).heads ∧ A.ptc ⊆ (AC.receive sp A t m).ptc := by
  classical
  cases m <;> simp only [AC.receive]
  case head =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h,
      List.Subset.refl _⟩
  case ptc =>
    unfold Pool.receive
    dsimp only
    split <;> exact ⟨List.Subset.refl _,
      fun _ h => by first | exact h | exact List.mem_cons_of_mem _ h⟩
  all_goals split <;> exact ⟨List.Subset.refl _, List.Subset.refl _⟩

private theorem optimistic_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).heads = A.heads ∧ (AC.optimistic sp A Φ t).ptc = A.ptc := by
  classical
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first | exact ⟨rfl,rfl⟩ | (unfold AC.record; split <;> exact ⟨rfl,rfl⟩)

private theorem regular_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (s : Nat) :
    (AC.regular sp A Φ t s).heads = A.heads ∧ (AC.regular sp A Φ t s).ptc = A.ptc := by
  classical
  unfold AC.regular
  dsimp only
  split
  · exact ⟨rfl,rfl⟩
  · simp only [AC.record]
    split_ifs <;> exact ⟨rfl,rfl⟩

private def PoolBacked {n : Nat} (A : State n) (backed : Message n → Prop) : Prop :=
  (∀ a ∈ A.heads, backed (.head a.1)) ∧ (∀ a ∈ A.ptc, backed (.ptc a.1))

private theorem PoolBacked.receive {A : State sp.n} {t : Time} {m : Message sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q) (hm : Q m) :
    PoolBacked (AC.receive sp A t m) Q := by
  classical
  cases m with
  | head b =>
    refine ⟨fun a ha => ?_,h.2⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.1 _ ha
    · exact h.1 _ ha
  | ptc b =>
    refine ⟨h.1,fun a ha => ?_⟩
    simp only [AC.receive, Pool.receive] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hm
      · exact h.2 _ ha
    · exact h.2 _ ha
  | envelope _ | observation _ | bid _ =>
    simp only [AC.receive]
    split <;> exact h

private theorem PoolBacked.tryHead {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tryHead sp A Φ t k).2, Q e.msg) :
    PoolBacked (AC.tryHead sp A Φ t k).1 Q := by
  classical
  unfold AC.tryHead at he ⊢
  dsimp only at he ⊢
  split
  · exact h
  · rename_i hgate
    rw [ite_eq_right hgate] at he
    split
    · exact h
    · rename_i hearly
      rw [ite_eq_right hearly] at he
      split
      · exact h
      · rename_i hmay
        rw [ite_eq_right hmay] at he
        unfold PoolBacked
        rw [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
        exact PoolBacked.receive sp h (he _ List.mem_cons_self)

private theorem PoolBacked.tick {A : State sp.n} {Φ : Frame sp.n} {t : Time} {k : Fin sp.n}
    {Q : Message sp.n → Prop} (h : PoolBacked A Q)
    (he : ∀ e ∈ (AC.tick sp A Φ t k).2, Q e.msg) : PoolBacked (AC.tick sp A Φ t k).1 Q := by
  classical
  unfold AC.tick at he ⊢
  dsimp only at he ⊢
  split
  · exact h
  · rename_i hj
    rw [ite_eq_right hj] at he
    split
    · rename_i ht
      rw [ite_eq_left ht] at he
      exact PoolBacked.tryHead sp h he
    · rename_i ht
      rw [ite_eq_right ht] at he
      split
      · rename_i hreg
        rw [ite_eq_left hreg] at he
        set D := if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)
        generalize hU : D = U at he ⊢
        have hr : PoolBacked U Q := by
          rw [← hU]
          dsimp only [D]
          split
          · exact h
          · unfold PoolBacked
            rw [(regular_pools sp A Φ t _).1, (regular_pools sp A Φ t _).2]
            exact h
        split
        · rename_i hptc
          rw [ite_eq_left hptc] at he
          exact PoolBacked.receive sp hr (he _ List.mem_cons_self)
        · exact hr
      · exact h

private theorem tryHead_pools (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    A.heads ⊆ (AC.tryHead sp A Φ t k).1.heads ∧ A.ptc ⊆ (AC.tryHead sp A Φ t k).1.ptc := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · split
    · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    · split
      · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
      · simp only [(optimistic_pools sp _ Φ t).1, (optimistic_pools sp _ Φ t).2]
        refine ⟨?_, ?_⟩
        · have mono (v : HeadVote sp.n) : A.heads ⊆ A.heads.receive sp t (fun _ => True) v := by
            unfold Pool.receive
            dsimp only
            split
            · exact fun _ h => List.mem_cons_of_mem _ h
            · exact List.Subset.refl _
          exact mono _
        · exact List.Subset.refl _

private theorem CastAppend.trans {A U W : State sp.n} {t : Time}
    (h₁ : CastAppend sp A U t) (h₂ : CastAppend sp U W t) : CastAppend sp A W t := by
  obtain ⟨hAH,hAP,xs,hx,hxs⟩ := h₁
  obtain ⟨hUH,hUP,ys,hy,hys⟩ := h₂
  refine ⟨List.Subset.trans hAH hUH, List.Subset.trans hAP hUP,
    ys ++ xs, by rw [hy,hx,List.append_assoc], ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hys q hq
  · refine ⟨?_,(hxs q hq).2⟩
    intro h hh
    obtain ⟨S,hk,hs,ht,hj,hr,hw,hH,hP,hB,hT,he⟩ := (hxs q hq).1 h hh
    exact ⟨S,hk,hs,ht,hj,hr,hw,List.Subset.trans hH hUH,List.Subset.trans hP hUP,hB,hT,he⟩

private theorem CastAppend.tryHead (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B) :
    CastAppend sp A (AC.tryHead sp A Φ t k).1 t := by
  obtain ⟨qs, hqs, hcast⟩ := tryHead_cast sp A Φ t k
  obtain ⟨hH,hP⟩ := tryHead_pools sp A Φ t k
  refine ⟨hH,hP,qs,hqs,?_⟩
  intro q hq
  refine ⟨?_,?_⟩
  · intro h hh
    obtain ⟨hk,rfl,rfl,hs,ht,hj,hw,e,he,hm⟩ := hcast q hq h hh
    exact ⟨A,hk,hs,ht,hj,hr,hw,hH,hP,hB,hT,k,e,he,hm⟩
  · intro hem
    cases hh : q.emittedHead with
    | none => exact (hem hh).elim
    | some h => exact (hcast q hq h hh).2.2.1

private theorem CastAppend.optimistic (A : State sp.n) (Φ : Frame sp.n) (t u : Time) :
    CastAppend sp A (AC.optimistic sp A Φ t) u := by
  obtain ⟨qs,hqs,hnone⟩ := optimistic_tallies sp A Φ t
  obtain ⟨hh,hp⟩ := optimistic_pools sp A Φ t
  exact ⟨hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.regular (A : State sp.n) (Φ : Frame sp.n) (t u : Time) (s : Nat) :
    CastAppend sp A (AC.regular sp A Φ t s) u := by
  obtain ⟨qs,hqs,hnone⟩ := regular_tallies sp A Φ t s
  obtain ⟨hh,hp⟩ := regular_pools sp A Φ t s
  exact ⟨hh ▸ List.Subset.refl _,hp ▸ List.Subset.refl _,qs,hqs,
    fun q hq => ⟨castInput_none sp (hnone q hq), fun h => (h (hnone q hq)).elim⟩⟩

private theorem CastAppend.tick (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n)
    (hr : Set.InjOn Goldilocks.Block.root Φ.tree)
    (hB : ∀ B ∈ Φ.tree, ∃ u, (B, u) ∈ A.blocks)
    (hT : ∀ B u, (B, u) ∈ A.blocks → ∀ D ∈ Φ.tree, D.root = B.root → D = B) :
    CastAppend sp A (AC.tick sp A Φ t k).1 t := by
  classical
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq _ rfl
  split
  · exact .tryHead _ _ _ _ _ hr hB hT
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have h₀ : CastAppend sp A U t := by
      rw [← hU]
      split
      · exact .of_eq _ rfl
      · exact .regular _ _ _ _ _ _
    apply h₀.trans sp
    split
    · rw [show (AC.receive sp _ t (.ptc _)).tallies = _ from receive_tallies sp _ t _]
      have h := receive_pools sp U t (.ptc (payloadBallot k (sp.slot t)
        (AC.walk sp U Φ t false true).2.2.head U.holds U.sampled id))
      refine ⟨h.1,h.2,[_],rfl,?_⟩
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨castInput_none sp rfl, fun hn => (hn rfl).elim⟩
    · exact .of_eq _ rfl
  · exact .of_eq _ rfl

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public}

private theorem optimistic_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).blocks = A.blocks := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_blocks (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).blocks = A.blocks := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_blocks (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.blocks = A.blocks := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.blocks = A.blocks := by
    rw [← show (AC.walk sp A Φ t false).1.blocks = A.blocks from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_blocks, receive_blocks, hU]

/-- AC has the erased image of each FG entry, and the same root cannot be backed
by a different beacon. The converse rules out a shadow entry suppressing insertion
when FG first accepts a block. -/
private def BlockCorrespondence (L : Local ep p) : Prop :=
  (∀ B ∈ L.node.fg.tree, ∃ t, (eraseBlock B,t) ∈ L.node.ac.blocks) ∧
  ∀ B t, (B,t) ∈ L.node.ac.blocks → ∃ D ∈ L.node.fg.tree, eraseBlock D = B

private theorem BlockCorrespondence.erase {L : Local ep p} (h : BlockCorrespondence L) :
    (eraseState L.node.ac).blocks = L.node.ac.blocks := by
  change L.node.ac.blocks.map _ = L.node.ac.blocks
  conv_rhs => rw [← List.map_id L.node.ac.blocks]
  apply List.map_congr_left
  rintro ⟨B,t⟩ hB
  obtain ⟨D,_,rfl⟩ := h.2 B t hB
  rfl

private theorem BlockCorrespondence.frame {L : Local ep p} (h : BlockCorrespondence L)
    {B : Beacon p.n} (hB : B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) :
    ∃ t, (B,t) ∈ L.node.ac.blocks := by
  obtain ⟨D,hD,rfl⟩ := hB
  exact h.1 D hD.1

private theorem BlockCorrespondence.frame_eq {L : Local ep p} (h : BlockCorrespondence L)
    {B C : Beacon p.n} {u : Time} (hB : (B, u) ∈ L.node.ac.blocks)
    (hC : C ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) (hr : C.root = B.root) : C = B := by
  obtain ⟨D,hD,rfl⟩ := h.2 B u hB
  obtain ⟨E,hE,rfl⟩ := hC
  have his : L.node.fg.blocks E.root = some E := hE.1
  have hid : L.node.fg.blocks D.root = some D := hD
  change E.root = D.root at hr
  rw [hr,hid] at his
  rw [Option.some.inj his]

private theorem BlockCorrespondence.onBlock {L : Local ep p} (h : BlockCorrespondence L)
    (B : Beacon p.n) : BlockCorrespondence
    {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  rename_i fg hfg
  obtain ⟨hn, hu⟩ := store_onBlock_blocks hfg
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
  let C := eraseBlock B
  let A := eraseState L.node.ac
  have hnew : ¬ ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root := by
    rintro ⟨D,u,hd,hr⟩
    obtain ⟨K,hK,rfl⟩ := h.2 D u (h.erase ▸ hd)
    change K.root = B.root at hr
    change L.node.fg.blocks K.root = some K at hK
    rw [hr, hn] at hK
    cases hK
  let U := {A with blocks := (C,L.time) :: A.blocks}
  have he : (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.blocks =
      (C,L.time) :: L.node.ac.blocks := by
    change (AC.tryHead (params L) (AC.optimistic (params L)
      (if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else U) Φ L.time)
      Φ L.time L.key).1.blocks = _
    rw (config := {transparency := .default}) [tryHead_blocks, optimistic_blocks, ite_eq_right hnew]
    exact congrArg ((C,L.time) :: ·) h.erase
  have old {D : Beacon p.n} (hD : D ∈ L.node.fg.tree) : D ∈ fg.tree := by
    change L.node.fg.blocks D.root = some D at hD
    have hn' : D.root ≠ B.root := by intro e; rw [e,hn] at hD; cases hD
    change fg.blocks D.root = some D
    rwa [hu, Function.update_of_ne hn']
  constructor
  · intro D hD
    change fg.blocks D.root = some D at hD
    rw [he]
    by_cases hr : D.root = B.root
    · rw [hu, hr, Function.update_self] at hD
      obtain rfl := Option.some.inj hD
      exact ⟨L.time,List.mem_cons_self⟩
    · rw [hu, Function.update_of_ne hr] at hD
      obtain ⟨u,hu⟩ := h.1 D hD
      exact ⟨u,List.mem_cons_of_mem _ hu⟩
  · intro D u hD
    rw [he] at hD
    rcases List.mem_cons.mp hD with heq | hm
    · cases heq
      refine ⟨B, ?_, rfl⟩
      change fg.blocks B.root = some B
      rw [hu, Function.update_self]
      rfl
    · obtain ⟨K,hK,heq⟩ := h.2 D u hm
      exact ⟨K,old hK,heq⟩

private theorem BlockCorrespondence.keep {L U : Local ep p} (h : BlockCorrespondence L)
    (hf : U.node.fg.blocks = L.node.fg.blocks) (ha : U.node.ac.blocks = L.node.ac.blocks) :
    BlockCorrespondence U := by
  unfold BlockCorrespondence Goldilocks.Store.tree at h ⊢
  rwa [hf,ha]

private theorem BlockCorrespondence.onMessage {L : Local ep p} (h : BlockCorrespondence L)
    (m : Message p.n) : BlockCorrespondence
    (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  refine h.keep (U := Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) rfl ?_
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L)
    (AC.receive (params L) (eraseState L.node.ac) L.time m) Φ L.time) Φ L.time L.key).1.blocks = _
  rw (config := {transparency := .default})
    [tryHead_blocks, optimistic_blocks, receive_blocks, h.erase]

set_option backward.isDefEq.respectTransparency false in
private theorem BlockCorrespondence.ingest {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · exact h
  let S : Local ep p := {L with
    seen := o :: L.seen
    relay := if o.auth = .none then L.relay else o :: L.relay}
  split
  · rename_i m hm
    split
    · exact BlockCorrespondence.onMessage (L := S) h m
    · exact h
  · split
    · rename_i a ha _
      have hb : (L.node.fg.onAttestation a).blocks = L.node.fg.blocks := by
        unfold Goldilocks.Store.onAttestation
        split <;> rfl
      exact h.keep (U := Family.transition S (Goldilocks.Node.onAttestation S.node a)) hb rfl
    · exact h
  · exact h
  · rename_i i hi
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let screened {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = s ∧ Wire.backed o.parts (msg v)
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let decl := Function.update L.node.ac.declarations B.root
          (screened .head i.header.heads, screened .ptc i.header.payloads)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hw : BlockCorrespondence W := (show BlockCorrespondence U from h).onBlock B
        have go (b : Prop) (db : Decidable b) (certs : List (Nat × PaymentEvidence p.n))
            (rs : List (Bid p.n × Nat)) :
            BlockCorrespondence
              (@ite _ b db {W with certificates := certs, reservations := rs} W) := by
          split <;> exact hw
        exact go _ _ _ _
      · exact h
    · exact h

private theorem BlockCorrespondence.release {L : Local ep p} (h : BlockCorrespondence L) :
    BlockCorrespondence (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem BlockCorrespondence.retry {L : Local ep p} (h : BlockCorrespondence L) (k : Nat) :
    BlockCorrespondence (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e he
      have h' : BlockCorrespondence {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem BlockCorrespondence.process {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := BlockCorrespondence) _ _ h
    fun _ hu x _ => ((hu.ingest x ds).release).retry _

private theorem BlockCorrespondence.recordOwn {L : Local ep p} (h : BlockCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    BlockCorrespondence (Family.recordOwn L o ds) := by
  have hr := ((h.ingest o ds).release).retry (Family.release (Family.ingest L o ds)).pending.length
  simp only [Family.recordOwn]
  split
  · split
    · exact (hr.onMessage _).retry _
    · exact hr
  · exact hr

private theorem BlockCorrespondence.act {L : Local ep p} (h : BlockCorrespondence L)
    (d : Duty) : BlockCorrespondence (Family.act L d).1 := by
  classical
  cases d with
  | tick t =>
    refine h.keep (U := (Family.act L (.tick t)).1) rfl ?_
    let A := eraseState L.node.ac
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    change (AC.tick (params L) A Φ t L.key).1.blocks = _
    suffices he : (AC.tick (params L) A Φ t L.key).1.blocks = A.blocks from he.trans h.erase
    unfold AC.tick
    dsimp only
    split
    · rfl
    split
    · exact tryHead_blocks ..
    split
    · generalize hU : (if (params L).slot t = 0 then A else
        AC.regular (params L) A Φ t ((params L).slot t - 1)) = U
      have he : U.blocks = A.blocks := by
        rw [← hU]
        split
        · rfl
        · unfold AC.regular AC.record
          dsimp only
          split <;> (try split_ifs) <;> rfl
      split
      · exact (receive_blocks ..).trans he
      · exact he
    · rfl
  | receive t =>
    exact List.foldlRecOn (motive := BlockCorrespondence) L.inbox _
      (show BlockCorrespondence {L with time := t, inbox := []} from h)
      fun _ hu (o, ds) _ => hu.process o ds
  | release => exact h.release
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.blocks = L.node.ac.blocks := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.blocks = _
      unfold AC.proposal
      dsimp only
      split <;> exact h.erase
    simp only [Family.act]
    split <;>
      exact h.keep (U := {L with node := (Goldilocks.Node.acProposal L.node L.time).1}) rfl he
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    have he : (Goldilocks.Node.acToFG L.node L.time).1.ac.blocks = L.node.ac.blocks := h.erase
    simp only [Family.act]
    split
    · exact h
    · split
      · exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl he
      · split <;>
          exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl he

private theorem BlockCorrespondence.init (k : Fin p.n) (own : Role → Bool) :
    BlockCorrespondence (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  constructor
  · intro B hB
    change (if B.root = ep.genesisRoot then some G else none) = some B at hB
    split at hB
    · obtain rfl := Option.some.inj hB
      exact ⟨0,List.mem_singleton_self _⟩
    · cases hB
  · intro B t hB
    change (B,t) ∈ [(G,0)] at hB
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp hB)
    exact ⟨G, by change (if ep.genesisRoot = ep.genesisRoot then some G else none) = _; simp, rfl⟩

private theorem optimistic_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).restartTime = A.restartTime := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem receive_restartTime (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).restartTime = A.restartTime := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

private theorem tryHead_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time)
    (k : Fin sp.n) : (AC.tryHead sp A Φ t k).1.restartTime = A.restartTime := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hr : U.restartTime = A.restartTime := by
    rw [← show (AC.walk sp A Φ t false).1.restartTime = A.restartTime from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hr
  rw [optimistic_restartTime, receive_restartTime, hr]

private theorem tick_restartTime (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.restartTime = A.restartTime := by
  classical
  simp only [AC.tick]
  split
  · rfl
  split
  · exact tryHead_restartTime ..
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have he : U.restartTime = A.restartTime := by
      rw [← hU]
      simp only [AC.regular, AC.record]
      split <;> (try split) <;> (try split_ifs) <;> rfl
    split
    · exact (receive_restartTime ..).trans he
    · exact he
  · rfl

private theorem onMessage_restartTime (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.restartTime = L.node.ac.restartTime := by
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L)
    (AC.receive (params L) (eraseState L.node.ac) L.time m) Φ L.time)
    Φ L.time L.key).1.restartTime = _
  rw (config := {transparency := .default})
    [tryHead_restartTime, optimistic_restartTime, receive_restartTime]
  rfl

private theorem onBlock_restartTime (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.restartTime = L.node.ac.restartTime := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · rfl
  split
  · rfl
  rename_i fg _
  let A := eraseState L.node.ac
  let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg})
  let C := eraseBlock B
  let U := if ∃ D u, (D, u) ∈ A.blocks ∧ D.root = C.root then A else
    {A with blocks := (C, L.time) :: A.blocks}
  change (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time)
    Φ L.time L.key).1.restartTime = _
  rw (config := {transparency := .default}) [tryHead_restartTime, optimistic_restartTime]
  dsimp only [U]
  split <;> rfl

private def restartStamp (L : Local ep p) : WithBot Time := L.node.ac.restartTime

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : restartStamp (Family.ingest L o ds) = restartStamp L := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · split
    · exact onMessage_restartTime _ _
    · rfl
  · split <;> rfl
  · rfl
  · rename_i i _
    split
    · rename_i k s dg _ _
      split
      · let B := i.beacon ep.genesisRoot dg k
        let screened {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
          let held := d.held.filter fun v => v.slot + 1 = s ∧ Wire.backed o.parts (msg v)
          (⟨held, d.support ∩ held⟩ : Declaration p.n α)
        let decl := Function.update L.node.ac.declarations B.root
          (screened .head i.header.heads, screened .ptc i.header.payloads)
        let U : Local ep p := {L with
          seen := o :: L.seen
          relay := if o.auth = .none then L.relay else o :: L.relay
          node := {L.node with ac := {L.node.ac with declarations := decl}}}
        let W := Family.transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
        have hW : restartStamp W = restartStamp L := onBlock_restartTime U B
        have go (b : Prop) (db : Decidable b) certs rs :
            restartStamp (@ite _ b db {W with certificates := certs, reservations := rs} W) =
              restartStamp L := by
          split <;> exact hW
        exact go _ _ _ _
      · rfl
    · rfl

set_option backward.isDefEq.respectTransparency false in
private theorem release_restartTime (L : Local ep p) :
    restartStamp (Family.release L) = restartStamp L := by
  unfold Family.release
  dsimp only
  split <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem retry_restartTime (L : Local ep p) (k : Nat) :
    restartStamp (Family.retry k L) = restartStamp L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    unfold Family.retry
    split
    · rfl
    · rw [ih, release_restartTime, ingest_restartTime]
      rfl

set_option backward.isDefEq.respectTransparency false in
private theorem process_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : restartStamp (Family.process L o ds) = restartStamp L := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U => restartStamp U = restartStamp L) _ _ rfl
  intro U hu x _
  rwa [retry_restartTime, release_restartTime, ingest_restartTime]

set_option backward.isDefEq.respectTransparency false in
private theorem recordOwn_restartTime (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    restartStamp (Family.recordOwn L o ds) = restartStamp L := by
  let W := Family.release (Family.ingest L o ds)
  have hw : restartStamp (Family.retry W.pending.length W) = restartStamp L := by
    rw [retry_restartTime, show restartStamp W = _ from
      (release_restartTime _).trans (ingest_restartTime L o ds)]
  simp only [Family.recordOwn]
  split
  · split
    · rw [retry_restartTime]
      exact (onMessage_restartTime _ _).trans hw
    · exact hw
  · exact hw

set_option backward.isDefEq.respectTransparency false in
private theorem act_restartTime (L : Local ep p) (d : Duty) :
    restartStamp (Family.act L d).1 = restartStamp L := by
  cases d with
  | tick t => exact tick_restartTime ..
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p => restartStamp U = restartStamp L) L.inbox
      (fun U (o, ds) => Family.process U o ds) (Eq.refl (restartStamp L))
      (fun U h (o, ds) _ => (process_restartTime U o ds).trans h)
  | release => exact release_restartTime L
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.restartTime =
        L.node.ac.restartTime := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.restartTime = _
      unfold AC.proposal
      split <;> rfl
    simp only [Family.act]
    split <;> exact he
  | offer s => simp only [Family.act]; split <;> rfl
  | attest => simp only [Family.act]; split <;> (try split) <;> (try split) <;> rfl

private theorem tryHead_envelopes (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.envelopes = A.envelopes := by
  classical
  unfold AC.tryHead
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp only [AC.optimistic, AC.record]
  split <;> split_ifs <;> rfl

private theorem onMessage_envelopes (L : Local ep p) (m : Message p.n) :
    (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes =
      (AC.receive (params L) (eraseState L.node.ac) L.time m).envelopes := by
  classical
  let A := AC.receive (params L) (eraseState L.node.ac) L.time m
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  change (AC.tryHead (params L) (AC.optimistic (params L) A Φ L.time) Φ L.time
    L.key).1.envelopes = _
  rw (config := {transparency := .default}) [tryHead_envelopes]
  simp only [AC.optimistic, AC.record]
  split <;> split_ifs <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unlike proposals and ballots, an exact authenticated envelope is neither buffered nor
slot-filtered. A fresh copy enters AC immediately; existing copies need the seen/store invariant. -/
private theorem ingest_envelope_of_fresh (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {P : Envelope p.n}
    (hm : o.msg = .data (.ac (.envelope P))) (ha : Wire.authentic o (.envelope P))
    (hn : o ∉ L.seen) : (Family.ingest L o ds).node.ac.holds P := by
  classical
  have hf : ¬ Family.futureSlot L o := by simp [Family.futureSlot,hm]
  have hd : ¬ Family.missingDependency L o := by simp [Family.missingDependency,hm]
  have hr : ∃ t, (P,t) ∈ (AC.receive (params L) (eraseState L.node.ac) L.time
      (.envelope P)).envelopes := by
    simp only [AC.receive]
    split
    · rename_i h
      exact h
    · exact ⟨L.time,List.mem_cons_self⟩
  have hmsg : ∃ t, (P,t) ∈ (Goldilocks.Node.onMessage L.key L.node L.time
      (.envelope P)).1.ac.envelopes := (onMessage_envelopes L (.envelope P)).symm ▸ hr
  unfold Family.ingest
  dsimp only
  rw [ite_eq_right hn, ite_eq_right hf, ite_eq_right hd, hm]
  dsimp only
  rw [ite_eq_left ha]
  exact hmsg

private theorem onBlock_envelopes (L : Local ep p) (B : Beacon p.n) :
    (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac.envelopes = L.node.ac.envelopes := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · rfl
  split
  · rfl
  · rename_i fg hfg
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change (AC.tryHead (params L) (AC.optimistic (params L) U Φ L.time) Φ L.time
      L.key).1.envelopes = _
    refine (tryHead_envelopes ..).trans ?_
    simp only [AC.optimistic, AC.record]
    split <;> split_ifs <;> (dsimp only [U]; split <;> rfl)

private theorem receive_envelopes_subset (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.envelopes ⊆ (AC.receive sp A t m).envelopes := by
  classical
  cases m with
  | head _ | ptc _ => exact List.Subset.refl _
  | observation _ | bid _ =>
    simp only [AC.receive]
    split <;> exact List.Subset.refl _
  | envelope _ =>
    simp only [AC.receive]
    split
    · exact List.Subset.refl _
    · exact fun _ h => List.mem_cons_of_mem _ h

set_option backward.isDefEq.respectTransparency false in
private theorem ingest_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.ingest L o ds).node.ac.envelopes := by
  classical
  unfold Family.ingest
  dsimp only
  by_cases hSeen : o ∈ L.seen
  · rw [ite_eq_left hSeen]
  rw [ite_eq_right hSeen]
  by_cases hFuture : Family.futureSlot L o
  · rw [ite_eq_left hFuture]
  rw [ite_eq_right hFuture]
  by_cases hDep : Family.missingDependency L o
  · rw [ite_eq_left hDep]
  rw [ite_eq_right hDep]
  cases ho : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]
        exact (onMessage_envelopes L m).symm ▸
          receive_envelopes_subset (params L) (eraseState L.node.ac) L.time m
      · rw [ite_eq_right ha]
    | fg a =>
      dsimp only
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha]
        exact List.Subset.refl _
      · rw [ite_eq_right ha]
    | forwarded => exact List.Subset.refl _
  | item i =>
    dsimp only
    cases o.auth with
    | none => exact List.Subset.refl _
    | signed k role =>
      cases role <;> try exact List.Subset.refl _
      case proposer slot =>
        cases ds.lookup i with
        | none => exact List.Subset.refl _
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · rw [ite_eq_left h]
            have go (W : Local ep p) (hW : L.node.ac.envelopes ⊆ W.node.ac.envelopes)
                (b : Prop) (db : Decidable b) (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : L.node.ac.envelopes ⊆
                  (@ite _ b db {W with certificates := certs, reservations} W).node.ac.envelopes :=
                by
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact hW
              | isFalse hb => rw [ite_eq_right hb]; exact hW
            apply go
            let screen {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
              let held := d.held.filter fun v => v.slot + 1 = slot ∧ Wire.backed o.parts (msg v)
              (⟨held, d.support ∩ held⟩ : Declaration p.n α)
            let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
              declarations := Function.update L.node.ac.declarations B.root
                (screen .head i.header.heads, screen .ptc i.header.payloads)}}}
            exact (onBlock_envelopes U B).symm ▸ List.Subset.refl _
          · rw [ite_eq_right h]

set_option maxHeartbeats 600000 in
-- Dependent projection of the authenticated item branch includes the screening computation.
set_option backward.isDefEq.respectTransparency false in
private theorem ingest_envelope_source (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time}
    (he : (E,u) ∈ (Family.ingest L o ds).node.ac.envelopes)
    (hn : (E,u) ∉ L.node.ac.envelopes) :
    u = L.time ∧ o.msg = .data (.ac (.envelope E)) ∧
      Wire.authentic o (.envelope E) ∧ o ∉ L.seen := by
  classical
  unfold Family.ingest at he
  dsimp only at he
  by_cases hseen : o ∈ L.seen
  · rw [ite_eq_left hseen] at he
    exact (hn he).elim
  rw [ite_eq_right hseen] at he
  by_cases hfuture : Family.futureSlot L o
  · rw [ite_eq_left hfuture] at he
    exact (hn he).elim
  rw [ite_eq_right hfuture] at he
  by_cases hdep : Family.missingDependency L o
  · rw [ite_eq_left hdep] at he
    exact (hn he).elim
  rw [ite_eq_right hdep] at he
  cases hm : o.msg with
  | data b =>
    rw [hm] at he
    cases b with
    | forwarded => exact (hn he).elim
    | fg a =>
      dsimp only at he
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha] at he
        exact (hn he).elim
      · rw [ite_eq_right ha] at he
        exact (hn he).elim
    | ac m =>
      dsimp only at he
      by_cases ha : Wire.authentic o m
      swap
      · rw [ite_eq_right ha] at he
        exact (hn he).elim
      rw [ite_eq_left ha] at he
      have he' : (E,u) ∈ (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac.envelopes := he
      rw (config := {transparency := .default}) [onMessage_envelopes] at he'
      cases m with
      | envelope P =>
        simp only [AC.receive] at he'
        split at he'
        · exact (hn he').elim
        · rcases List.mem_cons.mp he' with h | h
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
            exact ⟨rfl,rfl,ha,hseen⟩
          · exact (hn h).elim
      | head _ | ptc _ => exact (hn he').elim
      | bid _ | observation _ =>
        simp only [AC.receive] at he'
        split at he' <;> exact (hn he').elim
  | item i =>
    rw [hm] at he
    dsimp only at he
    cases hAuth : o.auth with
    | none => rw [hAuth] at he; exact (hn he).elim
    | signed k role =>
      rw [hAuth] at he
      cases role <;> try exact (hn he).elim
      case proposer s =>
        cases hD : ds.lookup i with
        | none => rw [hD] at he; exact (hn he).elim
        | some dg =>
          rw [hD] at he
          dsimp only at he
          let B := i.beacon ep.genesisRoot dg k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = s ∧ i.header.bid.slot = s ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · rw [ite_eq_left h] at he
            let screen {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
              let held := d.held.filter fun v => v.slot + 1 = s ∧ Wire.backed o.parts (msg v)
              (⟨held, d.support ∩ held⟩ : Declaration p.n α)
            let decl := Function.update L.node.ac.declarations B.root
              (screen .head i.header.heads, screen .ptc i.header.payloads)
            let U : Local ep p := {L with
              seen := o :: L.seen
              relay := if (Model.Auth.signed k (.proposer s) : Model.Auth p.n Role) = .none
                then L.relay else o :: L.relay
              node := {L.node with ac := {L.node.ac with declarations := decl}}}
            let W := Family.transition U (Goldilocks.Node.onBlock U.key U.node U.time B)
            have hw : W.node.ac.envelopes = L.node.ac.envelopes := onBlock_envelopes U B
            have go (b : Prop) (db : Decidable b) (cs : List (Nat × PaymentEvidence p.n))
                (rs : List (Bid p.n × Nat)) :
                let T := @ite _ b db {W with certificates := cs, reservations := rs} W
                (E,u) ∈ T.node.ac.envelopes → (E,u) ∈ W.node.ac.envelopes := by
              dsimp only
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact id
              | isFalse hb => rw [ite_eq_right hb]; exact id
            have he := go _ _ _ _ he
            exact (hn (hw ▸ he)).elim
          · rw [ite_eq_right h] at he
            exact (hn he).elim

-- No ingress branch removes a relay entry. Admission of an authenticated envelope
-- adds the exact object, not a reconstruction that might have different carried parts.
set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem ingest_relay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    (Family.ingest L o ds).relay =
      if o ∈ L.seen ∨ Family.futureSlot L o ∨ Family.missingDependency L o ∨ o.auth = .none
      then L.relay else o :: L.relay := by
  classical
  unfold Family.ingest
  dsimp only
  split <;> rename_i hh
  · rw [ite_eq_left (Or.inl hh)]
  split <;> rename_i hfuture
  · rw [ite_eq_left (Or.inr (Or.inl hfuture))]
  split <;> rename_i hdep
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inl hdep)))]
  simp only [hh,hfuture,hdep,false_or]
  cases hm : o.msg with
  | data b =>
    cases b with
    | forwarded => rfl
    | fg a =>
      dsimp only
      split <;> rfl
    | ac m =>
      dsimp only
      split <;> rfl
  | item i =>
    dsimp only
    cases ha : o.auth with
    | none => rfl
    | signed k role =>
      cases role <;> try rfl
      cases hd : ds.lookup i with
      | none => rfl
      | some _ =>
        dsimp only
        split
        · have keep (T : Local ep p) (b : Prop) (db : Decidable b)
              (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)) :
              (@ite _ b db {T with certificates := cs, reservations := rs} T).relay = T.relay := by
            cases db with
            | isTrue hb => rw [ite_eq_left hb]
            | isFalse hb => rw [ite_eq_right hb]
          exact keep ..
        · rfl

private theorem release_envelopes (L : Local ep p) :
    (Family.release L).node.ac.envelopes = L.node.ac.envelopes := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem ingest_relay_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : L.relay ⊆ (Family.ingest L o ds).relay := by
  rw [ingest_relay]
  split
  · exact List.Subset.refl _
  · exact fun _ => List.mem_cons_of_mem _

private theorem ingest_relay_closed (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {S : Wire.Object p.n → Prop}
    (h : ∀ x ∈ L.relay, S x) (ho : S o) : ∀ x ∈ (Family.ingest L o ds).relay, S x := by
  rw [ingest_relay]
  split
  · exact h
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ho
    · exact h x hx

private theorem release_relay (L : Local ep p) : (Family.release L).relay = L.relay := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_relay_subset (L : Local ep p) (k : Nat) :
    L.relay ⊆ (Family.retry k L).relay := by
  classical
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e _
      refine List.Subset.trans ?_ (ih _)
      rw [release_relay]
      exact ingest_relay_subset {L with pending := L.pending.erase e} e.1 e.2

private theorem ingest_pending_closed (U : Local ep p) (x : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {S : Wire.Object p.n → Prop}
    (hU : ∀ e ∈ U.pending, S e.1) (hx : S x) :
    ∀ e ∈ (Family.ingest U x ds).pending, S e.1 := by
  classical
  unfold Family.ingest
  dsimp only
  split; · exact hU
  split; · exact hU
  split
  · intro e he
    split at he
    · exact hU e he
    · rcases List.mem_append.mp he with he | he
      · exact hU e he
      · obtain rfl := List.mem_singleton.mp he
        exact hx
  split
  · split <;> exact hU
  · split <;> exact hU
  · exact hU
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b)
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with certificates := cs, reservations := rs} T).pending = T.pending by
          rw [this]
          exact hU
        intro T b db cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact hU
    · exact hU

private theorem release_pending (L : Local ep p) : (Family.release L).pending = L.pending := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_relay_closed (L : Local ep p) (k : Nat) {S : Wire.Object p.n → Prop}
    (h : ∀ x ∈ L.relay, S x) (hp : ∀ x ∈ L.pending, S x.1) :
    (∀ x ∈ (Family.retry k L).relay, S x) ∧ (∀ x ∈ (Family.retry k L).pending, S x.1) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨h,hp⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨h,hp⟩
    · rename_i e he
      have hS := hp e (List.mem_of_find?_eq_some he)
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      apply ih
      · rw [release_relay]
        exact ingest_relay_closed U e.1 e.2 h hS
      · rw [release_pending]
        exact ingest_pending_closed U e.1 e.2 (fun x hx => hp x (List.mem_of_mem_erase hx)) hS

private theorem ingest_envelope_relay (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time}
    (he : (E,u) ∈ (Family.ingest L o ds).node.ac.envelopes)
    (hn : (E,u) ∉ L.node.ac.envelopes) : o ∈ (Family.ingest L o ds).relay := by
  obtain ⟨_,hm,ha,hs⟩ := ingest_envelope_source L o ds he hn
  have hf : ¬Family.futureSlot L o := by simp [Family.futureSlot,hm]
  have hd : ¬Family.missingDependency L o := by simp [Family.missingDependency,hm]
  have ht : o.auth ≠ .none := by
    rw [show o.auth = .signed E.signer .builder from ha]
    intro h
    cases h
  rw [ingest_relay,ite_eq_right (not_or.mpr ⟨hs, not_or.mpr ⟨hf,not_or.mpr ⟨hd,ht⟩⟩⟩)]
  exact List.mem_cons_self

private def PendingItems (L : Local ep p) : Prop :=
  ∀ x ∈ L.pending, ∃ i, x.1.msg = .item i

private theorem PendingItems.ingest {L : Local ep p} (h : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    PendingItems (Family.ingest L o ds) := by
  classical
  unfold Family.ingest
  dsimp only
  split
  · exact h
  split
  · exact h
  split
  · rename_i hd
    intro x hx
    split at hx
    · exact h x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · obtain rfl := List.mem_singleton.mp hx
        obtain ⟨i,hi,_⟩ := hd
        exact ⟨i,hi⟩
  split
  · split <;> exact h
  · split <;> exact h
  · exact h
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b)
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with certificates := cs, reservations := rs} T).pending = T.pending by
          unfold PendingItems
          rw [this]
          exact h
        intro T b db cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · exact h
    · exact h

private theorem retry_envelopes_no_new (L : Local ep p) (h : PendingItems L) (k : Nat) :
    (Family.retry k L).node.ac.envelopes ⊆ L.node.ac.envelopes ∧
      PendingItems (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact ⟨List.Subset.refl _,h⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨List.Subset.refl _,h⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      have hu : PendingItems U := fun x hx => h x (List.erase_subset hx)
      have hW : PendingItems (Family.release W) := by
        unfold Family.release
        dsimp only
        split <;> exact hu.ingest e.1 e.2
      have heq : (Family.release W).node.ac.envelopes ⊆ L.node.ac.envelopes := by
        rw [release_envelopes]
        intro x hx
        by_contra hn
        obtain ⟨_,hm,_,_⟩ := ingest_envelope_source U e.1 e.2 hx hn
        obtain ⟨i,hi⟩ := h e (List.mem_of_find?_eq_some he)
        rw [hi] at hm
        cases hm
      obtain ⟨hR,hp⟩ := ih (Family.release W) hW
      exact ⟨List.Subset.trans hR heq,hp⟩

private theorem retry_envelopes_subset (L : Local ep p) (k : Nat) :
    L.node.ac.envelopes ⊆ (Family.retry k L).node.ac.envelopes := by
  induction k generalizing L with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    classical
    simp only [Family.retry]
    split
    · exact List.Subset.refl _
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      exact List.Subset.trans (ingest_envelopes_subset U e.1 e.2)
        ((release_envelopes W) ▸ ih (Family.release W))

private theorem process_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.process L o ds).node.ac.envelopes := by
  unfold Family.process
  exact List.foldlRecOn (motive := fun U : Local ep p =>
    L.node.ac.envelopes ⊆ U.node.ac.envelopes)
    _ _ (List.Subset.refl _) fun U hu x _ => by
      let W := Family.ingest U x ds
      exact List.Subset.trans hu (List.Subset.trans (ingest_envelopes_subset U x ds)
        ((release_envelopes W) ▸ retry_envelopes_subset (Family.release W) _))

private theorem recordOwn_envelopes_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    L.node.ac.envelopes ⊆ (Family.recordOwn L o ds).node.ac.envelopes := by
  let W := Family.ingest L o ds
  let Z := Family.release W
  let U := Family.retry Z.pending.length Z
  have hU : L.node.ac.envelopes ⊆ U.node.ac.envelopes :=
    List.Subset.trans (ingest_envelopes_subset L o ds)
      ((release_envelopes W) ▸ retry_envelopes_subset Z _)
  have hobs (e : Envelope p.n) : L.node.ac.envelopes ⊆
      (let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node
        U.time (.observation ⟨e.slot,e.root,e.payload⟩))
       Family.retry T.pending.length T).node.ac.envelopes := by
    let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
    let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
    have hT : U.node.ac.envelopes ⊆ T.node.ac.envelopes :=
      (onMessage_envelopes U m).symm ▸
        receive_envelopes_subset (params U) (eraseState U.node.ac) U.time m
    exact List.Subset.trans hU (List.Subset.trans hT (retry_envelopes_subset T T.pending.length))
  classical
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hU
  | data b =>
    cases b with
    | ac m =>
      cases m <;> try exact hU
      case envelope e =>
        dsimp only
        by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
        · rw [ite_eq_left he]; exact hobs e
        · rw [ite_eq_right he]; exact hU
    | _ => exact hU

private theorem PendingItems.release {L : Local ep p} (h : PendingItems L) :
    PendingItems (Family.release L) := by
  classical
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem process_envelope_source {L : Local ep p} (hL : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time} :
    PendingItems (Family.process L o ds) ∧ (Family.process L o ds).time = L.time ∧
    L.relay ⊆ (Family.process L o ds).relay ∧
    ((E,u) ∈ (Family.process L o ds).node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
        Wire.backed (Family.process L o ds).relay (.envelope E)) := by
  let step := fun (U : Local ep p) x =>
    let W := Family.release (Family.ingest U x ds)
    Family.retry W.pending.length W
  change PendingItems (o.parts.reverse.foldl step L) ∧ _
  have h := List.foldlRecOn (motive := fun U =>
    PendingItems U ∧ U.time = L.time ∧ L.relay ⊆ U.relay ∧ ((E,u) ∈ U.node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧ Wire.backed U.relay (.envelope E)))
    o.parts.reverse step (b := L)
    (show PendingItems L ∧ L.time = L.time ∧ L.relay ⊆ L.relay ∧ _ from
      ⟨hL,rfl,List.Subset.refl _,Or.inl⟩)
    (fun U hU x _ => by
      let W := Family.release (Family.ingest U x ds)
      obtain ⟨hsub,hp⟩ := retry_envelopes_no_new W (hU.1.ingest x ds).release W.pending.length
      have hrelay : (Family.ingest U x ds).relay ⊆ (Family.retry W.pending.length W).relay := by
        rw [← release_relay (Family.ingest U x ds)]
        exact retry_relay_subset W W.pending.length
      have hs := List.Subset.trans (ingest_relay_subset U x ds) hrelay
      have htime := (congrArg Prod.snd (Family.ingest_key_time U x ds)).trans hU.2.1
      refine ⟨hp,?_,List.Subset.trans hU.2.2.1 hs,?_⟩
      · have htRelease (T : Local ep p) : (Family.release T).time = T.time := by
          classical
          unfold Family.release
          dsimp only
          split <;> rfl
        have htRetry (k : Nat) (T : Local ep p) : (Family.retry k T).time = T.time := by
          classical
          induction k generalizing T with
          | zero => rfl
          | succ k ih =>
            simp only [Family.retry]
            split
            · rfl
            · rw [ih,htRelease]
              exact congrArg Prod.snd (Family.ingest_key_time _ _ _)
        change (Family.retry W.pending.length W).time = L.time
        rw [htRetry, show W.time = _ from htRelease (Family.ingest U x ds)]
        exact htime
      · intro he
        have hxen : (E,u) ∈ (Family.ingest U x ds).node.ac.envelopes :=
          (release_envelopes _) ▸ hsub he
        by_cases h : (E,u) ∈ U.node.ac.envelopes
        · rcases hU.2.2.2 h with h | ⟨ht,y,hy,hm,ha⟩
          · exact Or.inl h
          · exact Or.inr ⟨ht,y,hs hy,hm,ha⟩
        · obtain ⟨ht,hm,ha,_⟩ := ingest_envelope_source U x ds hxen h
          exact Or.inr ⟨ht.trans hU.2.1,x,hrelay (ingest_envelope_relay U x ds hxen h),hm,ha⟩)
  exact h

set_option maxHeartbeats 600000 in
-- The two scratch states of recordOwn reduce through the dependent node adapter.
private theorem recordOwn_envelope_source {L : Local ep p} (hL : PendingItems L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n} {u : Time} :
    PendingItems (Family.recordOwn L o ds) ∧
    ((E,u) ∈ (Family.recordOwn L o ds).node.ac.envelopes →
      (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
        o.msg = .data (.ac (.envelope E)) ∧ Wire.authentic o (.envelope E)) := by
  let W := Family.ingest L o ds
  let Z := Family.release W
  let U := Family.retry Z.pending.length Z
  have hU := retry_envelopes_no_new Z (hL.ingest o ds).release Z.pending.length
  have source {T : Local ep p} (hT : PendingItems T)
      (hs : T.node.ac.envelopes ⊆ U.node.ac.envelopes) :
      PendingItems T ∧ ((E,u) ∈ T.node.ac.envelopes →
        (E,u) ∈ L.node.ac.envelopes ∨ u = L.time ∧
          o.msg = .data (.ac (.envelope E)) ∧ Wire.authentic o (.envelope E)) := by
    refine ⟨hT,fun he => ?_⟩
    by_cases h : (E,u) ∈ L.node.ac.envelopes
    · exact Or.inl h
    · have hW : (E,u) ∈ W.node.ac.envelopes := (release_envelopes W) ▸ hU.1 (hs he)
      obtain ⟨ht,hm,ha,_⟩ := ingest_envelope_source L o ds hW h
      exact Or.inr ⟨ht,hm,ha⟩
  apply source
  classical
  all_goals
    simp only [Family.recordOwn]
    cases hm : o.msg with
    | item _ => first | exact hU.2 | exact List.Subset.refl _
    | data b =>
      cases b with
      | ac m =>
        cases m <;> try first | exact hU.2 | exact List.Subset.refl _
        case envelope e =>
          dsimp only
          by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
              ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
          · rw [ite_eq_left he]
            let m : Message p.n := .observation ⟨e.slot,e.root,e.payload⟩
            let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
            have hT : PendingItems T := hU.2
            obtain ⟨hs,hp⟩ := retry_envelopes_no_new T hT T.pending.length
            first
            | exact hp
            | have heq : T.node.ac.envelopes = U.node.ac.envelopes := by
                calc
                  _ = (AC.receive (params U) (eraseState U.node.ac) U.time m).envelopes :=
                    onMessage_envelopes U m
                  _ = _ := by
                    simp only [m,AC.receive]
                    split <;> rfl
              exact List.Subset.trans hs (heq ▸ List.Subset.refl _)
          · rw [ite_eq_right he]
            all_goals first | exact hU.2 | exact List.Subset.refl _
      | fg _ => first | exact hU.2 | exact List.Subset.refl _
      | forwarded => first | exact hU.2 | exact List.Subset.refl _

private theorem tick_envelopes (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.envelopes = A.envelopes := by
  classical
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_envelopes sp A Φ t k
  split
  · generalize hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U
    have hU : U.envelopes = A.envelopes := by
      rw [← hU]
      simp only [AC.regular, AC.record]
      split <;> (try split) <;> (try split_ifs) <;> rfl
    split <;> exact hU
  · rfl

private theorem act_envelope_source {L : Local ep p} (h : PendingItems L) (d : Duty)
    {E : Envelope p.n} {u : Time} : PendingItems (Family.act L d).1 ∧
    ((E,u) ∈ (Family.act L d).1.node.ac.envelopes → (E,u) ∈ L.node.ac.envelopes ∨
      ∃ t, d = .receive t ∧ u = t ∧ Wire.backed (Family.act L d).1.relay (.envelope E)) := by
  classical
  cases d with
  | tick t =>
    refine ⟨h,fun he => Or.inl ?_⟩
    change (E,u) ∈ (AC.tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1.envelopes at he
    rw (config := {transparency := .default}) [tick_envelopes] at he
    exact he
  | receive t =>
    let M (U : Local ep p) := PendingItems U ∧ U.time = t ∧
      ((E,u) ∈ U.node.ac.envelopes → (E,u) ∈ L.node.ac.envelopes ∨
        u = t ∧ Wire.backed U.relay (.envelope E))
    have h₀ : M {L with time := t, inbox := []} := ⟨h,rfl,Or.inl⟩
    have hr := List.foldlRecOn (motive := M) L.inbox (fun U (o, ds) => Family.process U o ds)
      h₀ (fun U hU x _ => by
        obtain ⟨hp,hs,hsr,hh⟩ := process_envelope_source (E := E) (u := u) hU.1 x.1 x.2
        refine ⟨hp, hs.trans hU.2.1, fun he => ?_⟩
        rcases hh he with hold | ⟨ht,hb⟩
        · rcases hU.2.2 hold with old | ⟨ht,y,hy,hm,ha⟩
          · exact Or.inl old
          · exact Or.inr ⟨ht,y,hsr hy,hm,ha⟩
        · exact Or.inr ⟨ht.trans hU.2.1,hb⟩)
    refine ⟨hr.1,fun he => ?_⟩
    rcases hr.2.2 he with he | ⟨hu, hb⟩
    · exact Or.inl he
    · exact Or.inr ⟨t,rfl,hu,hb⟩
  | release => exact ⟨h.release,fun he => Or.inl ((release_envelopes L) ▸ he)⟩
  | propose s =>
    have he : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact ⟨h,fun h => Or.inl (he ▸ h)⟩
  | offer s =>
    simp only [Family.act]
    by_cases hc : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · rw [ite_eq_left hc]; exact ⟨h,Or.inl⟩
    · rw [ite_eq_right hc]; exact ⟨h,Or.inl⟩
  | attest =>
    simp only [Family.act]
    by_cases ht : (params L).toParams.IsPublic L.time
    · rw [ite_eq_right (not_not_intro ht)]
      cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact ⟨h,Or.inl⟩
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact ⟨h,Or.inl⟩
    · rw [ite_eq_left ht]; exact ⟨h,Or.inl⟩

private theorem act_envelopes_subset (L : Local ep p) (d : Duty) :
    L.node.ac.envelopes ⊆ (Family.act L d).1.node.ac.envelopes := by
  cases d with
  | tick t =>
    change L.node.ac.envelopes ⊆ (AC.tick (params L) (eraseState L.node.ac)
      (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1.envelopes
    exact (tick_envelopes ..).symm ▸ List.Subset.refl _
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p =>
      L.node.ac.envelopes ⊆ U.node.ac.envelopes) L.inbox
      (fun U (o, ds) => Family.process U o ds)
      (show L.node.ac.envelopes ⊆ ({L with inbox := [], time := t}).node.ac.envelopes from
        List.Subset.refl _) (fun U h (o, ds) _ =>
        List.Subset.trans h (process_envelopes_subset U o ds))
  | release => exact (release_envelopes L).symm ▸ List.Subset.refl _
  | propose s =>
    have h : (Goldilocks.Node.acProposal L.node L.time).1.ac.envelopes = L.node.ac.envelopes := by
      change (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1.envelopes = _
      simp only [AC.proposal]
      split <;> rfl
    simp only [Family.act]
    split <;> exact h.symm ▸ List.Subset.refl _
  | offer s =>
    simp only [Family.act]
    by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
  | attest =>
    simp only [Family.act]
    by_cases h : (params L).toParams.IsPublic L.time
    · rw [ite_eq_right (not_not_intro h)]
      cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
      | none => exact List.Subset.refl _
      | some B =>
        dsimp only
        cases (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B <;> exact List.Subset.refl _
    · rw [ite_eq_left h]

private theorem recordOwn_relay_subset (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : L.relay ⊆ (Family.recordOwn L o ds).relay := by
  classical
  let W := Family.release (Family.ingest L o ds)
  let U := Family.retry W.pending.length W
  have hWU : (Family.ingest L o ds).relay ⊆ U.relay := by
    rw [← release_relay (Family.ingest L o ds)]
    exact retry_relay_subset W W.pending.length
  have hs := List.Subset.trans (ingest_relay_subset L o ds) hWU
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hs
  | data b =>
    cases b with
    | fg _ | forwarded => exact hs
    | ac m =>
      cases m <;> try exact hs
      case envelope e =>
        dsimp only
        split
        · let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time
            (.observation ⟨e.slot,e.root,e.payload⟩))
          exact List.Subset.trans hs (retry_relay_subset T T.pending.length)
        · exact hs

private theorem act_relay_subset (L : Local ep p) (d : Duty) :
    L.relay ⊆ (Family.act L d).1.relay := by
  classical
  cases d with
  | tick _ => exact List.Subset.refl _
  | receive t =>
    exact List.foldlRecOn (motive := fun U : Local ep p => L.relay ⊆ U.relay) L.inbox
      (fun U (o, ds) => Family.process U o ds)
      (show L.relay ⊆ ({L with inbox := [], time := t}).relay from List.Subset.refl _)
      (fun U h (o, ds) _ => by
        apply List.foldlRecOn (motive := fun W : Local ep p => L.relay ⊆ W.relay) _ _ h
        intro W hW x _
        let Z := Family.release (Family.ingest W x ds)
        exact List.Subset.trans (List.Subset.trans hW (ingest_relay_subset W x ds))
          (show (Family.ingest W x ds).relay ⊆ (Family.retry Z.pending.length Z).relay by
            rw [← release_relay (Family.ingest W x ds)]
            exact retry_relay_subset Z Z.pending.length))
  | release => exact (release_relay L).symm ▸ List.Subset.refl _
  | propose _ | offer _ => simp only [Family.act]; split <;> exact List.Subset.refl _
  | attest => simp only [Family.act]; split; · exact List.Subset.refl _
              split; · exact List.Subset.refl _
              split <;> exact List.Subset.refl _

private def RelayFrom (S : Wire.Object p.n → Prop) (L : Local ep p) : Prop :=
  (∀ x ∈ L.relay, S x) ∧ (∀ x ∈ L.pending, S x.1)

private theorem RelayFrom.ingest {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (ho : S o) :
    RelayFrom S (Family.ingest L o ds) :=
  ⟨ingest_relay_closed L o ds h.1 ho,ingest_pending_closed L o ds h.2 ho⟩

private theorem RelayFrom.release {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) : RelayFrom S (Family.release L) := by
  unfold RelayFrom at *
  rwa [release_relay, release_pending]

private theorem RelayFrom.retry {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (k : Nat) : RelayFrom S (Family.retry k L) :=
  retry_relay_closed L k h.1 h.2

private theorem RelayFrom.process {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat))
    (ho : ∀ x ∈ o.parts, S x) : RelayFrom S (Family.process L o ds) :=
  List.foldlRecOn (motive := RelayFrom S) _ _ h fun _ hU x hx =>
    ((hU.ingest x ds (ho x (List.mem_reverse.mp hx))).release).retry _

private theorem RelayFrom.recordOwn {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (ho : S o) :
    RelayFrom S (Family.recordOwn L o ds) := by
  classical
  let W := Family.release (Family.ingest L o ds)
  let U := Family.retry W.pending.length W
  have hU : RelayFrom S U := (h.ingest o ds ho).release.retry _
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hU
  | data b =>
    cases b with
    | fg _ | forwarded => exact hU
    | ac m =>
      cases m <;> try exact hU
      case envelope e =>
        dsimp only
        split
        · let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time
            (.observation ⟨e.slot,e.root,e.payload⟩))
          exact (show RelayFrom S T from hU).retry T.pending.length
        · exact hU

private theorem RelayFrom.act {S : Wire.Object p.n → Prop} {L : Local ep p}
    (h : RelayFrom S L) (d : Duty)
    (hi : ∀ e ∈ L.inbox, ∀ x ∈ e.1.parts, S x) : RelayFrom S (Family.act L d).1 := by
  classical
  cases d with
  | receive t =>
    exact List.foldlRecOn (motive := RelayFrom S) L.inbox (fun U (o, ds) => Family.process U o ds)
      (show RelayFrom S {L with inbox := [], time := t} from h)
      (fun U hU (o, ds) he => hU.process o ds (hi (o, ds) he))
  | tick _ => exact h
  | release => exact h.release
  | offer _ | propose _ => simp only [Family.act]; split <;> exact h
  | attest => simp only [Family.act]; split; · exact h
              split; · exact h
              split <;> exact h

private theorem ingest_inbox (U : Local ep p) (x : Wire.Object p.n)
    (xs : List (Wire.Item p.n × Nat)) : (Family.ingest U x xs).inbox = U.inbox := by
  classical
  unfold Family.ingest
  dsimp only
  split; · rfl
  split; · rfl
  split; · split <;> rfl
  split
  · split <;> rfl
  · split <;> rfl
  · rfl
  · split
    · split
      · suffices ∀ (T : Local ep p) (b : Prop) (db : Decidable b)
            (cs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)),
            (@ite _ b db {T with certificates := cs, reservations := rs} T).inbox = T.inbox by
          exact this ..
        intro T b db cs rs
        cases db with
        | isTrue hb => rw [ite_eq_left hb]
        | isFalse hb => rw [ite_eq_right hb]
      · rfl
    · rfl

private theorem release_inbox (U : Local ep p) : (Family.release U).inbox = U.inbox := by
  classical
  simp only [Family.release]
  split <;> rfl

private theorem retry_inbox (U : Local ep p) (k : Nat) : (Family.retry k U).inbox = U.inbox := by
  classical
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    simp only [Family.retry]
    split
    · rfl
    · rw [ih,release_inbox,ingest_inbox]

private theorem process_inbox (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.process L o ds).inbox = L.inbox := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U : Local ep p => U.inbox = L.inbox) _ _ rfl
  intro U h x _
  rw [retry_inbox,release_inbox,ingest_inbox,h]

private theorem recordOwn_inbox (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.recordOwn L o ds).inbox = L.inbox := by
  classical
  let W := Family.release (Family.ingest L o ds)
  let U := Family.retry W.pending.length W
  have hU : U.inbox = L.inbox := by rw [retry_inbox,release_inbox,ingest_inbox]
  simp only [Family.recordOwn]
  cases hm : o.msg with
  | item _ => exact hU
  | data b =>
    cases b with
    | fg _ | forwarded => exact hU
    | ac m =>
      cases m <;> try exact hU
      case envelope e =>
        dsimp only
        split
        · rw [retry_inbox]
          exact hU
        · exact hU

private def SeenEnvelopes (L : Local ep p) : Prop :=
  ∀ E, Wire.backed L.seen (.envelope E) → L.node.ac.holds E

set_option backward.isDefEq.respectTransparency false in
private theorem SeenEnvelopes.ingest {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.ingest L o ds) := by
  classical
  let U := Family.ingest L o ds
  have old (E : Envelope p.n) (hw : L.node.ac.holds E) : U.node.ac.holds E :=
    ⟨hw.choose, ingest_envelopes_subset L o ds hw.choose_spec⟩
  have seen : U.seen ⊆ o :: L.seen := by
    unfold U Family.ingest
    dsimp only
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · exact fun _ hx => List.mem_cons_of_mem _ hx
    split
    · split <;> exact List.Subset.refl _
    · split <;> exact List.Subset.refl _
    · exact List.Subset.refl _
    · split
      · split
        · simp only [apply_ite (f := Local.seen), transition, ite_self]
          exact List.Subset.refl _
        · exact List.Subset.refl _
      · exact List.Subset.refl _
  rintro E ⟨x,hx,hm,ha⟩
  rcases List.mem_cons.mp (seen hx) with rfl | hx
  · by_cases ho : x ∈ L.seen
    · exact old E (h E ⟨x,ho,hm,ha⟩)
    · exact ingest_envelope_of_fresh L x ds hm ha ho
  · exact old E (h E ⟨x,hx,hm,ha⟩)

private theorem SeenEnvelopes.release {L : Local ep p} (h : SeenEnvelopes L) :
    SeenEnvelopes (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

private theorem SeenEnvelopes.retry {L : Local ep p} (h : SeenEnvelopes L) (k : Nat) :
    SeenEnvelopes (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      have h' : SeenEnvelopes {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

private theorem process_holds_part {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n}
    (he : Wire.backed o.parts (.envelope E)) : (Family.process L o ds).node.ac.holds E := by
  classical
  obtain ⟨x,hx,hm,ha⟩ := he
  unfold Family.process
  let step := fun (U : Local ep p) y =>
    let W := Family.release (Family.ingest U y ds)
    Family.retry W.pending.length W
  have stepSeen (U : Local ep p) (hU : SeenEnvelopes U) (y : Wire.Object p.n) :
      SeenEnvelopes (step U y) := (hU.ingest y ds).release.retry _
  have keep (U : Local ep p) (y : Wire.Object p.n) :
      U.node.ac.envelopes ⊆ (step U y).node.ac.envelopes :=
    List.Subset.trans (ingest_envelopes_subset U y ds)
      ((release_envelopes _) ▸ retry_envelopes_subset _ _)
  have contains (U : Local ep p) (hU : SeenEnvelopes U) : (step U x).node.ac.holds E := by
    by_cases hn : x ∈ U.seen
    · obtain ⟨t,ht⟩ := hU E ⟨x,hn,hm,ha⟩
      exact ⟨t,keep U x ht⟩
    · obtain ⟨t,ht⟩ := ingest_envelope_of_fresh U x ds hm ha hn
      exact ⟨t,retry_envelopes_subset _ _ ((release_envelopes _).symm ▸ ht)⟩
  change (o.parts.reverse.foldl step L).node.ac.holds E
  have hx' : x ∈ o.parts.reverse := List.mem_reverse.mpr hx
  obtain ⟨front,back,hs⟩ := List.mem_iff_append.mp hx'
  rw [hs,List.foldl_append,List.foldl_cons]
  have hf : SeenEnvelopes (front.foldl step L) :=
    List.foldlRecOn front step h (fun U hu y _ => stepSeen U hu y)
  exact List.foldlRecOn (motive := fun U => U.node.ac.holds E) back step
    (contains _ hf) fun U ⟨t,ht⟩ y _ => ⟨t,keep U y ht⟩

private theorem SeenEnvelopes.process {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := SeenEnvelopes) _ _ h fun U hu y _ =>
    (hu.ingest y ds).release.retry _

private theorem SeenEnvelopes.recordOwn {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    SeenEnvelopes (Family.recordOwn L o ds) := by
  classical
  let W := Family.release (Family.ingest L o ds)
  let U := Family.retry W.pending.length W
  have hU : SeenEnvelopes U := (h.ingest o ds).release.retry _
  have obs (e : Envelope p.n) : SeenEnvelopes (Family.transition U (Goldilocks.Node.onMessage
      U.key U.node U.time (.observation ⟨e.slot,e.root,e.payload⟩))) := by
    intro P hP
    obtain ⟨t,ht⟩ := hU P hP
    exact ⟨t,(onMessage_envelopes U _).symm ▸ receive_envelopes_subset (params U) _ _ _ ht⟩
  simp only [Family.recordOwn]
  split
  · split
    · exact (obs _).retry _
    · exact hU
  · exact hU

private theorem recordOwn_holds_envelope {L : Local ep p} (h : SeenEnvelopes L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) {E : Envelope p.n}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E)) :
    (Family.recordOwn L o ds).node.ac.holds E := by
  classical
  let W := Family.ingest L o ds
  let Z := Family.release W
  let U := Family.retry Z.pending.length Z
  have hw : W.node.ac.holds E := by
    by_cases hn : o ∈ L.seen
    · have hW : W = L := by unfold W Family.ingest; dsimp only; rw [ite_eq_left hn]
      exact hW.symm ▸ h E ⟨o,hn,hm,ha⟩
    · exact ingest_envelope_of_fresh L o ds hm ha hn
  have hu : U.node.ac.holds E :=
    ⟨hw.choose, retry_envelopes_subset _ _ ((release_envelopes _).symm ▸ hw.choose_spec)⟩
  unfold Family.recordOwn
  rw [hm]
  dsimp only
  by_cases hb : E.signer = L.key ∧ Wire.authentic o (.envelope E) ∧
      ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ E.Binds B id
  · rw [ite_eq_left hb]
    let m : Message p.n := .observation ⟨E.slot,E.root,E.payload⟩
    let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
    have ht : T.node.ac.holds E := ⟨hu.choose,
      (onMessage_envelopes U m).symm ▸ receive_envelopes_subset (params U) _ _ _ hu.choose_spec⟩
    exact ⟨ht.choose, retry_envelopes_subset _ _ ht.choose_spec⟩
  · rw [ite_eq_right hb]
    exact hu

private theorem SeenEnvelopes.act {L : Local ep p} (h : SeenEnvelopes L) (d : Duty) :
    SeenEnvelopes (Family.act L d).1 := by
  have keep (U : Local ep p) (e : U.seen = L.seen)
      (hU : L.node.ac.envelopes ⊆ U.node.ac.envelopes) : SeenEnvelopes U := by
    intro E he
    obtain ⟨t,ht⟩ := h E (e ▸ he)
    exact ⟨t,hU ht⟩
  cases d with
  | tick t => exact keep _ rfl (act_envelopes_subset L (.tick t))
  | release => exact h.release
  | receive t =>
    exact List.foldlRecOn (motive := SeenEnvelopes) L.inbox _
      (show SeenEnvelopes {L with time := t, inbox := []} from h) fun U hu (o, ds) _ =>
        hu.process o ds
  | propose s =>
    refine keep _ ?_ (act_envelopes_subset L (.propose s))
    simp only [Family.act]
    split <;> rfl
  | offer s =>
    refine keep _ ?_ (act_envelopes_subset L (.offer s))
    simp only [Family.act]
    split <;> rfl
  | attest =>
    refine keep _ ?_ (act_envelopes_subset L .attest)
    simp only [Family.act]
    split
    · rfl
    split
    · rfl
    · split <;> rfl

private def LocallyBacked (L : Local ep p) : Prop :=
  PoolBacked L.node.ac (fun m => Wire.backed L.seen m ∨
    ∃ c ∈ L.outbox, c.1 = .data (.ac m))

private theorem LocallyBacked.transition {L : Local ep p} (h : LocallyBacked L)
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L))))
    (hstep : ∀ Q : Message p.n → Prop, (∀ m, Wire.backed L.seen m → Q m) → PoolBacked L.node.ac Q →
      (∀ l, .ac l ∈ r.2 → ∀ e ∈ l.emits, Q e.msg) → PoolBacked r.1.ac Q) :
    LocallyBacked (Family.transition L r) := by
  apply hstep
  · exact fun _ h => Or.inl h
  · constructor
    · intro a ha
      rcases h.1 a ha with h | ⟨c,hc,hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,List.mem_append_left _ hc,hm⟩
    · intro a ha
      rcases h.2 a ha with h | ⟨c,hc,hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,List.mem_append_left _ hc,hm⟩
  · intro l hl e he
    refine Or.inr ⟨(.data (.ac e.msg), L.seen.filter fun o => o.auth ≠ .none),
      List.mem_append_right _ ?_,rfl⟩
    exact List.mem_flatMap.mpr ⟨.ac l,hl,List.mem_map_of_mem he⟩

private theorem LocallyBacked.onMessage {L : Local ep p} (h : LocallyBacked L)
    (m : Message p.n)
    (hm : Wire.backed L.seen m ∨ (∃ o, m = .observation o)) :
    LocallyBacked (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) := by
  apply h.transition
  intro Q hseen hQ he
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  have hr : PoolBacked A Q := by
    rcases hm with hm | ⟨o,rfl⟩
    · exact PoolBacked.receive sp hQ (hseen _ hm)
    · dsimp only [A, AC.receive]
      split <;> exact hQ
  change PoolBacked (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 Q
  apply PoolBacked.tryHead sp
  · unfold PoolBacked
    rw [(optimistic_pools sp A Φ L.time).1, (optimistic_pools sp A Φ L.time).2]
    exact hr
  · intro e he'
    exact he _ List.mem_cons_self e he'

private theorem LocallyBacked.onBlock {L : Local ep p} (h : LocallyBacked L) (B : Beacon p.n) :
    LocallyBacked (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  apply h.transition
  intro Q _ hQ he
  simp only [Goldilocks.Node.onBlock] at he ⊢
  split
  · exact hQ
  · rename_i hslot
    rw [ite_eq_right hslot] at he
    split
    · exact hQ
    · rename_i fg hfg
      simp only [hfg] at he
      let sp := params L
      let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
      let A := eraseState L.node.ac
      let C := eraseBlock B
      let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
        {A with blocks := (C,L.time) :: A.blocks}
      change PoolBacked (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 Q
      apply PoolBacked.tryHead sp
      · unfold PoolBacked
        rw [(optimistic_pools sp U Φ L.time).1, (optimistic_pools sp U Φ L.time).2]
        dsimp only [U]
        split <;> exact hQ
      · intro e hem
        apply he _ (List.mem_cons_of_mem _ List.mem_cons_self) e
        exact hem

private theorem LocallyBacked.seen_cons {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (xs : List (Wire.Object p.n)) :
    LocallyBacked {L with seen := o :: L.seen, relay := xs} := by
  have mono : ∀ m, Wire.backed L.seen m → Wire.backed (o :: L.seen) m := by
    rintro m ⟨x,hx,hm,ha⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,hm,ha⟩
  exact ⟨fun e he => (h.1 e he).imp_left (mono _), fun e he => (h.2 e he).imp_left (mono _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem LocallyBacked.ingest {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.ingest L o ds) := by
  classical
  simp only [Family.ingest]
  split
  · exact h
  split
  · exact h
  split
  · exact h
  have hn := h.seen_cons o (if o.auth = .none then L.relay else o :: L.relay)
  split
  next m hm =>
    split
    · rename_i ha
      exact hn.onMessage m (Or.inl ⟨o,List.mem_cons_self,hm,ha⟩)
    · exact hn
  next =>
    split
    · apply hn.transition
      exact fun _ _ h _ => h
    · exact hn
  next => exact hn
  next i hi =>
    split
    next k slot digest hk hd =>
      split
      · have go (U : Local ep p) (hU : LocallyBacked U) (b : Prop) [Decidable b]
            (certs : List (Nat × PaymentEvidence p.n)) (rs : List (Bid p.n × Nat)) :
            LocallyBacked (if b then {U with certificates := certs, reservations := rs}
              else U) := by
          split <;> exact hU
        apply go
        apply LocallyBacked.onBlock
        exact hn
      · exact hn
    next => exact hn

private theorem LocallyBacked.release {L : Local ep p} (h : LocallyBacked L) :
    LocallyBacked (Family.release L) := by
  classical
  simp only [Family.release]
  split
  · exact h
  · exact ⟨fun e he => (h.1 e he).imp_right fun ⟨c,hc,hm⟩ =>
      ⟨c,List.mem_append_left _ hc,hm⟩, fun e he => (h.2 e he).imp_right fun ⟨c,hc,hm⟩ =>
      ⟨c,List.mem_append_left _ hc,hm⟩⟩

private theorem LocallyBacked.retry {L : Local ep p} (h : LocallyBacked L) (k : Nat) :
    LocallyBacked (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact h
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      exact ih ((show LocallyBacked U from h).ingest e.1 e.2).release

private theorem LocallyBacked.process {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.process L o ds) := by
  unfold Family.process
  apply List.foldlRecOn (motive := fun U => LocallyBacked U) _ _ h
  intro U hu x _
  exact ((hu.ingest x ds).release).retry _

private theorem LocallyBacked.recordOwn {L : Local ep p} (h : LocallyBacked L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    LocallyBacked (Family.recordOwn L o ds) := by
  have hr := ((h.ingest o ds).release).retry (Family.release (Family.ingest L o ds)).pending.length
  simp only [Family.recordOwn]
  split
  · split
    · exact (hr.onMessage _ (Or.inr ⟨_,rfl⟩)).retry _
    · exact hr
  · exact hr

private theorem LocallyBacked.tick {L : Local ep p} (h : LocallyBacked L) (t : Time) :
    let rr := Goldilocks.Node.acCall L.key L.node t .tick
    LocallyBacked (Family.transition L (rr.1,[rr.2])) := by
  dsimp only
  apply h.transition
  intro Q _ hQ he
  exact PoolBacked.tick (params L) hQ (fun e hem => he _ List.mem_cons_self e hem)

private theorem LocallyBacked.act_before_clear {L : Local ep p} (h : LocallyBacked L)
    (d : Duty) (clear : ∀ s, d ≠ .tick s ∧ d ≠ .receive s) (hrel : d ≠ .release) :
    LocallyBacked (Family.act L d).1 := by
  cases d with
  | tick t => exact (clear t).1.elim rfl
  | receive t => exact (clear t).2.elim rfl
  | release => exact hrel.elim rfl
  | propose s =>
    have hAC : LocallyBacked {L with node := (Goldilocks.Node.acProposal L.node L.time).1} := by
      change PoolBacked (AC.proposal (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 _
      simp only [AC.proposal]
      split <;> exact h
    simp only [Family.act]
    split <;> exact hAC
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact h
    split
    · exact h
    · split <;> exact h

private theorem LocallyBacked.receive {L : Local ep p} (h : LocallyBacked L) (t : Time) :
    let U := L.inbox.foldl (fun u (o, ds) => Family.process u o ds)
      {L with time := t, inbox := []}
    LocallyBacked U := by
  dsimp only
  have h₀ : LocallyBacked {L with time := t, inbox := []} := h
  apply List.foldlRecOn (motive := fun U => LocallyBacked U) _ _ h₀
  intro U hu x _
  exact hu.process x.1 x.2

private theorem CastAppend.onMessage (L : Local ep p) (m : Message p.n)
    (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onMessage L.key L.node L.time m).1.ac L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  change CastAppend sp L.node.ac
    (AC.tryHead sp (AC.optimistic sp A Φ L.time) Φ L.time L.key).1 L.time
  have h := receive_pools sp (eraseState L.node.ac) L.time m
  have hr : CastAppend sp L.node.ac A L.time := ⟨h.1,h.2,[],receive_tallies sp _ _ _,by simp⟩
  exact (hr.trans sp
    (.optimistic sp A Φ L.time L.time)).trans sp
      (.tryHead sp _ Φ L.time L.key (erased_frame_root_unique L)
        (fun B hB => by
          rw (config := {transparency := .default}) [optimistic_blocks]
          change ∃ t, (B,t) ∈ (AC.receive sp (eraseState L.node.ac) L.time m).blocks
          rw (config := {transparency := .default}) [receive_blocks, hb.erase]
          exact hb.frame hB)
        fun B u hB D hD hroot => by
          rw (config := {transparency := .default})
            [optimistic_blocks, receive_blocks, hb.erase] at hB
          exact hb.frame_eq hB hD hroot)

private theorem CastAppend.onBlock (L : Local ep p) (B : Beacon p.n)
    (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac
      (Goldilocks.Node.onBlock L.key L.node L.time B).1.ac L.time := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact .of_eq _ rfl
  split
  · exact .of_eq _ rfl
  · rename_i fg hfg
    let sp := params L
    let Φ := eraseFrame (Goldilocks.Node.frame {L.node with fg := fg})
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    change CastAppend sp L.node.ac
      (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1 L.time
    have hU : CastAppend sp L.node.ac U L.time := by dsimp only [U]; split <;> exact .of_eq _ rfl
    have hpost := hb.onBlock B
    unfold Goldilocks.Node.onBlock at hpost
    rw [ite_eq_right (by assumption), hfg] at hpost
    change BlockCorrespondence {L with node := (Goldilocks.Node.acCall L.key
      {L.node with fg := fg} L.time (.block B)).1} at hpost
    exact (hU.trans sp (.optimistic sp U Φ L.time L.time)).trans sp
      (.tryHead sp _ Φ L.time L.key (erased_frame_root_unique {L with node := {L.node with fg}})
        (fun D hD => by
          obtain ⟨u,hu⟩ := hpost.frame hD
          change (D,u) ∈ (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks at hu
          rw (config := {transparency := .default}) [tryHead_blocks] at hu
          exact ⟨u,hu⟩)
        fun D u hD E hE hr => by
          have hd : (D,u) ∈
              (AC.tryHead sp (AC.optimistic sp U Φ L.time) Φ L.time L.key).1.blocks := by
            rw (config := {transparency := .default}) [tryHead_blocks]
            exact hD
          exact hpost.frame_eq hd hE hr)

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.ingest (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.ingest L o ds).node.ac L.time := by
  classical
  let sp := params L
  unfold Family.ingest
  dsimp only
  by_cases hs : o ∈ L.seen
  · rw [ite_eq_left hs]
    exact .of_eq _ rfl
  rw [ite_eq_right hs]
  by_cases hf : Family.futureSlot L o
  · rw [ite_eq_left hf]
    exact .of_eq _ rfl
  rw [ite_eq_right hf]
  by_cases hd : Family.missingDependency L o
  · rw [ite_eq_left hd]
    exact .of_eq _ rfl
  rw [ite_eq_right hd]
  cases hm : o.msg with
  | data b =>
    cases b with
    | ac m =>
      dsimp only
      by_cases ha : Wire.authentic o m
      · rw [ite_eq_left ha]
        exact CastAppend.onMessage L m hb
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | fg a =>
      dsimp only
      by_cases ha : o.auth = .signed a.val .fg ∧ a.WellFormed
      · rw [ite_eq_left ha]
        exact .of_eq _ rfl
      · rw [ite_eq_right ha]
        exact .of_eq _ rfl
    | forwarded => exact .of_eq _ rfl
  | item i =>
    dsimp only
    cases ha : o.auth with
    | signed k role =>
      cases role <;> try exact CastAppend.of_eq _ rfl
      case proposer slot =>
        cases he : ds.lookup i with
        | none => exact .of_eq _ rfl
        | some digest =>
          dsimp only
          let B := i.beacon ep.genesisRoot digest k
          by_cases h : (L.node.fg.blocks B.root).isNone ∧ i.slot = slot ∧
              i.header.bid.slot = slot ∧
              (∃ P, L.node.fg.blocks (Wire.parentRoot ep.genesisRoot i.parent) = some P ∧
                (i.header.parentPayload = none ∨
                  i.header.parentPayload = some P.acPayload.bid.digest)) ∧
              (∀ a ∈ i.atts, a.WellFormed ∧ ∃ x ∈ o.parts,
                x.auth = .signed a.val .fg ∧ x.msg = .data (.fg a)) ∧
              (i.header.bid.builder = k ∨ Wire.backed o.parts (.bid i.header.bid))
          · have go (U : Local ep p) (hU : CastAppend sp L.node.ac U.node.ac L.time)
                (b : Prop) (db : Decidable b) (certs : List (Nat × PaymentEvidence p.n))
                (reservations : List (Bid p.n × Nat)) : CastAppend sp L.node.ac
                  (@ite _ b db {U with certificates := certs, reservations} U).node.ac L.time := by
              cases db with
              | isTrue hb => rw [ite_eq_left hb]; exact hU
              | isFalse hb => rw [ite_eq_right hb]; exact hU
            rw [ite_eq_left h]
            apply go
            let screen {α : Type} (msg : Ballot p.n α → Message p.n) (d : Declaration p.n α) :=
              let held := d.held.filter fun v => v.slot + 1 = slot ∧ Wire.backed o.parts (msg v)
              (⟨held, d.support ∩ held⟩ : Declaration p.n α)
            let U : Local ep p := {L with node := {L.node with ac := {L.node.ac with
              declarations := Function.update L.node.ac.declarations B.root
                (screen .head i.header.heads, screen .ptc i.header.payloads)}}}
            exact CastAppend.onBlock U B hb
          · rw [ite_eq_right h]
            exact .of_eq _ rfl
    | _ => exact .of_eq _ rfl

private theorem release_time (L : Local ep p) : (Family.release L).time = L.time := by
  simp only [Family.release]
  split <;> rfl

private theorem ingest_time (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) : (Family.ingest L o ds).time = L.time :=
  congrArg Prod.snd (ingest_key_time L o ds)

private theorem CastAppend.release (L : Local ep p) :
    CastAppend (params L) L.node.ac (Family.release L).node.ac L.time := by
  simp only [Family.release]
  split <;> exact .of_eq _ rfl

private theorem CastAppend.retry (L : Local ep p) (k : Nat) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (retry k L).node.ac L.time ∧ (retry k L).time = L.time := by
  classical
  induction k generalizing L with
  | zero => exact ⟨.of_eq _ rfl,rfl⟩
  | succ k ih =>
    simp only [Family.retry]
    split
    · exact ⟨.of_eq _ rfl,rfl⟩
    · rename_i e he
      let U := {L with pending := L.pending.erase e}
      let W := Family.ingest U e.1 e.2
      have hW : W.time = L.time := ingest_time U _ _
      have hZ : (Family.release W).time = L.time := (release_time W).trans hW
      have hZb : BlockCorrespondence (Family.release W) :=
        (BlockCorrespondence.ingest (L := U) hb _ _).release
      have hR := (ih (Family.release W) hZb).1
      rw [hZ] at hR
      exact ⟨((CastAppend.ingest U e.1 e.2 hb).trans _ (hW ▸ CastAppend.release W)).trans _
          hR, (ih (Family.release W) hZb).2.trans hZ⟩

private theorem CastAppend.foldl {α : Type} (L : Local ep p) (xs : List α)
    (f : Local ep p → α → Local ep p)
    (hb : BlockCorrespondence L)
    (h : ∀ L x, BlockCorrespondence L → CastAppend (params L) L.node.ac (f L x).node.ac L.time ∧
      (f L x).time = L.time ∧ BlockCorrespondence (f L x)) :
    CastAppend (params L) L.node.ac (xs.foldl f L).node.ac L.time ∧
      (xs.foldl f L).time = L.time := by
  induction xs generalizing L with
  | nil => exact ⟨.of_eq _ rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hc, ht, hb'⟩ := h L x hb
    exact ⟨hc.trans _ (ht ▸ (ih (f L x) hb').1), (ih (f L x) hb').2.trans ht⟩

private theorem CastAppend.process (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (process L o ds).node.ac L.time ∧
      (process L o ds).time = L.time :=
  foldl L _ _ hb fun U x hu => by
    let W := Family.ingest U x ds
    let Z := Family.release W
    have hW : W.time = U.time := ingest_time U _ _
    have hZ : Z.time = U.time := (release_time W).trans hW
    have hZb : BlockCorrespondence Z := (hu.ingest x ds).release
    have hR := retry Z Z.pending.length hZb
    exact ⟨((ingest U x ds hu).trans _ (hW ▸ release W)).trans _ (hZ ▸ hR.1),
      hR.2.trans hZ, hZb.retry _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.recordOwn (L : Local ep p) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.recordOwn L o ds).node.ac L.time := by
  let W := Family.ingest L o ds
  let Z := Family.release W
  have hW : W.time = L.time := ingest_time L _ _
  have hZ : Z.time = L.time := (release_time W).trans hW
  have hZb : BlockCorrespondence Z := (hb.ingest o ds).release
  have hp : CastAppend (params L) L.node.ac (Family.retry Z.pending.length Z).node.ac L.time :=
    ((ingest L o ds hb).trans _ (hW ▸ release W)).trans _ (hZ ▸ (retry Z Z.pending.length hZb).1)
  unfold Family.recordOwn
  dsimp only
  cases hm : o.msg with
  | item _ => exact hp
  | data b =>
    cases b with
    | ac m =>
      cases m <;> try exact hp
      case envelope e =>
        dsimp only
        let U := Family.retry Z.pending.length Z
        by_cases he : e.signer = L.key ∧ Wire.authentic o (.envelope e) ∧
            ∃ B u, (B,u) ∈ U.node.ac.blocks ∧ e.Binds B id
        · rw [ite_eq_left he]
          let m : Message p.n := Message.observation ⟨e.slot,e.root,e.payload⟩
          let T := Family.transition U (Goldilocks.Node.onMessage U.key U.node U.time m)
          have hUb : BlockCorrespondence U := hZb.retry _
          have hU : U.time = L.time := (retry Z Z.pending.length hZb).2.trans hZ
          have hT : T.time = L.time := hU
          exact (hp.trans _ (hU ▸ onMessage U m hUb)).trans _
            (hT ▸ (retry T T.pending.length (hUb.onMessage m)).1)
        · rw [ite_eq_right he]
          exact hp
    | _ => exact hp

set_option maxHeartbeats 800000 in
-- The duty cases reduce both the AC adapter and the dependent node projections.
set_option backward.isDefEq.respectTransparency false in
private theorem CastAppend.act (L : Local ep p) (d : Duty) (hb : BlockCorrespondence L) :
    CastAppend (params L) L.node.ac (Family.act L d).1.node.ac
      (match d with | .receive t | .tick t => t | _ => L.time) := by
  cases d with
  | propose s =>
      have h : CastAppend (params L) L.node.ac
          (Goldilocks.Node.acProposal L.node L.time).1.ac L.time := by
        change CastAppend (params L) L.node.ac (AC.proposal (params L) (eraseState L.node.ac)
          (eraseFrame (Goldilocks.Node.frame L.node)) L.time).1 L.time
        unfold AC.proposal
        dsimp only
        split <;> dsimp only
        · exact .of_eq _ rfl
        · refine ⟨List.Subset.refl _,List.Subset.refl _,[_],rfl,?_⟩
          intro q hq
          obtain rfl := List.mem_singleton.mp hq
          exact ⟨castInput_none _ rfl,fun hn => (hn rfl).elim⟩
      simp only [Family.act]
      split <;> exact h
  | tick t =>
      change CastAppend (params L) L.node.ac (AC.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key).1 t
      exact CastAppend.tick (params L) (eraseState L.node.ac)
        (eraseFrame (Goldilocks.Node.frame L.node)) t L.key (erased_frame_root_unique L)
          (fun B hB => hb.erase.symm ▸ hb.frame hB)
          (fun _ _ hB _ hD hr => hb.frame_eq (hb.erase ▸ hB) hD hr)
  | receive t =>
      let U := {L with time := t, inbox := []}
      exact (foldl U L.inbox (fun W (o, ds) => Family.process W o ds) hb
        (fun W (o, ds) h => ⟨(process W o ds h).1, (process W o ds h).2,h.process o ds⟩)).1
  | release => exact CastAppend.release _
  | offer s =>
      simp only [Family.act]
      by_cases h : ep.bidValue L.key.val ≤ ep.collateral L.key.val
      · rw [ite_eq_left h]; exact .of_eq _ rfl
      · rw [ite_eq_right h]; exact .of_eq _ rfl
  | attest =>
      simp only [Family.act]
      have hAC : (Goldilocks.Node.acToFG L.node L.time).1.ac.tallies = L.node.ac.tallies := rfl
      by_cases h : (params L).toParams.IsPublic L.time
      · rw [ite_eq_right (not_not_intro h)]
        cases hb : (Goldilocks.Node.acToFG L.node L.time).2.2 with
        | none => exact .of_eq _ hAC
        | some B =>
          dsimp only
          cases ha : (Goldilocks.Node.acToFG L.node L.time).1.fg.attest
            (Goldilocks.Node.acToFG L.node L.time).1.record L.key B with
          | none => exact .of_eq _ hAC
          | some ar => exact .of_eq _ hAC
      · rw [ite_eq_left h]
        exact .of_eq _ rfl

end Family

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

private noncomputable abbrev RunProto := protoOf (epbsFamily ep) r.1

private def RelayKnown (nd : Model.Node (RunProto r)) : Prop :=
  RelayFrom (fun x => x ∈ closure nd.seen) nd.st ∧ ∀ x ∈ nd.st.inbox, x.1 ∈ closure nd.seen

private theorem closure_parts {seen : List (RunProto r).Object} {o x : (RunProto r).Object}
    (ho : o ∈ closure seen) (hx : x ∈ o.parts) : x ∈ closure seen := by
  obtain ⟨p,hp,hpo⟩ := (mem_closure_iff _ _).mp ho
  exact (mem_closure_iff _ _).mpr ⟨p,hp,hpo.trans hx⟩

private theorem relayKnown_releaseAll (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (h : RelayKnown r nd) :
    RelayKnown r (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1 := by
  induction cs generalizing nd with
  | nil => exact h
  | cons c cs ih =>
    simp only [releaseAll]
    split
    · apply ih
      let ds := digests (P := RunProto r) r.2.hash c
      have incl {x : (RunProto r).Object} (hx : x ∈ closure nd.seen) :
          x ∈ closure (nd.seen ++ [c]) := closure_mono (fun _ hx => List.mem_append_left _ hx) hx
      have hc : c ∈ closure (nd.seen ++ [c]) := mem_closure_of_mem (by simp)
      refine ⟨RelayFrom.recordOwn ⟨fun _ hx => incl (h.1.1 _ hx),
        fun _ hx => incl (h.1.2 _ hx)⟩ c ds hc,?_⟩
      intro x hx
      exact incl (h.2 x (recordOwn_inbox _ _ _ ▸ hx))
    · exact ih nd h

private theorem relayKnown_runDuties (v : V) (nd : Model.Node (RunProto r)) (ds : List Duty)
    (h : RelayKnown r nd) : RelayKnown r (r.2.runDuties v nd ds).1 := by
  induction ds generalizing nd with
  | nil => exact h
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    apply ih
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    split
    · apply relayKnown_releaseAll r
      refine ⟨h.1.act d (fun x hx _ hx' => closure_parts r (h.2 x hx) hx'),?_⟩
      have hI : (Family.act nd.st d).1.inbox ⊆ nd.st.inbox := by
        classical
        cases d with
        | receive t =>
          let U : Family.Local ep (pubOf r.1) := {nd.st with inbox := [],time := t}
          have he : (Family.act nd.st (.receive t)).1.inbox = [] := by
            exact List.foldlRecOn (motive := fun W : Family.Local ep (pubOf r.1) => W.inbox = [])
              nd.st.inbox (fun W (o,dg) => Family.process W o dg) (b := U) rfl
              (fun W he (o,dg) _ => (process_inbox W o dg).trans he)
          rw (config := {transparency := .default}) [he]
          exact List.nil_subset _
        | tick _ => exact List.Subset.refl _
        | release =>
          change (Family.release nd.st).inbox ⊆ nd.st.inbox
          rw (config := {transparency := .default}) [release_inbox]
        | offer _ | propose _ => simp only [Family.act]; split <;> exact List.Subset.refl _
        | attest => simp only [Family.act]; split; · exact List.Subset.refl _
                    split; · exact List.Subset.refl _
                    split <;> exact List.Subset.refl _
      exact fun _ hx => h.2 _ (hI hx)
    · exact h

private theorem relayKnown_atCut (v : V) (i : Nat) : RelayKnown r (r.2.stateBefore i v) := by
  induction i with
  | zero =>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> intro _ h <;> cases h
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      simpa only [Run.stateBefore,List.take_add_one,he,Option.toList_none,List.append_nil] using ih
    | some e =>
      rw (config := {transparency := .default}) [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t),nd.seen⟩
          have hU : RelayKnown r U := by
            refine ⟨⟨?_,ih.1.2⟩,ih.2⟩
            intro _ h
            cases h
          cases h : r.1.awake v t
          · rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t h]
            exact hU
          · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t h]
            exact relayKnown_releaseAll r v _ _ (relayKnown_runDuties r v U _ hU)
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          let nd := r.2.stateBefore i v
          let U : Model.Node (RunProto r) :=
            ⟨(RunProto r).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩
          have incl {x : (RunProto r).Object} (h : x ∈ closure nd.seen) : x ∈ closure U.seen :=
            closure_mono (fun _ hx => List.mem_append_left _ hx) h
          have hU : RelayKnown r U := by
            refine ⟨⟨?_,fun x hx => incl (ih.1.2 x hx)⟩,?_⟩
            · intro _ h
              cases h
            · intro x hx
              let entry : Wire.Object (Fintype.card V) × List (Wire.Item (Fintype.card V) × Nat) :=
                (o,digests r.2.hash o)
              change x ∈ nd.st.inbox ++ [entry] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact incl (ih.2 x hx)
              · obtain rfl := List.mem_singleton.mp hx
                exact mem_closure_of_mem (by change o ∈ nd.seen ++ [o]; simp)
          rw (config := {transparency := .default}) [r.2.deliver_eq nd v o t]
          exact relayKnown_releaseAll r v _ _ (relayKnown_runDuties r v U _ hU)
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step,Function.update_self]
          exact ⟨⟨ih.1.1,fun _ h => nomatch h⟩,fun _ h => nomatch h⟩
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step,Function.update_of_ne (Ne.symm hw)] <;> exact ih

private theorem gossip_carries_relay (v : V) (nd : Model.Node (RunProto r)) (t : Time)
    (h : RelayKnown r nd) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed nd.st.relay (.envelope E)) :
    ∃ o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (RunProto r) nd.st t)).2,
      ¬ (RunProto r).isFGAtt o ∧ Wire.backed o.parts (.envelope E) := by
  classical
  obtain ⟨x,hx,hm,ha⟩ := hE
  let o : (RunProto r).Object := .mk .none (.data .forwarded) nd.st.relay
  have hnil : nd.st.relay.isEmpty = false := by
    cases hl : nd.st.relay with
    | nil => cases hl ▸ hx
    | cons => rfl
  have hcs : gossipCandidates (RunProto r) nd.st t = [o] := by
    change (if nd.st.relay.isEmpty then [] else [(Msg.data Wire.Body.forwarded, nd.st.relay)] :
      List (Family.Candidate (Fintype.card V))).map _ = [o]
    rw [hnil]
    rfl
  have hReady : releasable nd.seen o = true :=
    List.all_eq_true.mpr (fun z hz => decide_eq_true (h.1.1 z hz))
  have hDep : (RunProto r).dependencies.ready (closure nd.seen) o = true := rfl
  refine ⟨o,?_,?_,x,Obj.Contains.step hx (Obj.Contains.refl x),hm,ha⟩
  · rw [hcs,releaseAll,hReady,hDep]
    exact List.mem_cons_self
  · rintro ⟨_,hmsg,_⟩
    cases hmsg

private theorem runDuties_envelope_source (v : V) (nd : Model.Node (RunProto r))
    (ds : List Duty) (t : Time) (htime : nd.st.time = t)
    (hReceive : ∀ u, Duty.receive u ∈ ds → u = t) (hPending : PendingItems nd.st)
    {E : Envelope (Fintype.card V)} {u : Time} :
    PendingItems (r.2.runDuties v nd ds).1.st ∧ (r.2.runDuties v nd ds).1.st.time = t ∧
    ((E,u) ∈ (r.2.runDuties v nd ds).1.st.node.ac.envelopes →
      (E,u) ∈ nd.st.node.ac.envelopes ∨ u = t ∧
        (Wire.backed (r.2.runDuties v nd ds).1.st.relay (.envelope E) ∨
          Wire.backed (r.2.runDuties v nd ds).2 (.envelope E))) := by
  let Q : Family.Local ep (pubOf r.1) → Prop := fun L => PendingItems L ∧ L.time = t
  have hr (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)) dg
      (h : Q L) : Q (Family.recordOwn L o dg) :=
    ⟨(recordOwn_envelope_source (E := E) (u := u) h.1 o dg).1,
      (congrArg Prod.snd (Family.recordOwn_key_time L o dg)).trans h.2⟩
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (hd : d ∈ ds) (h : Q L) :
      Q (Family.act L d).1 := by
    refine ⟨(act_envelope_source (E := E) (u := u) h.1 d).1,?_⟩
    refine (congrArg Prod.snd (Family.act_key_time L d)).trans ?_
    cases d <;> first | exact h.2 | exact hReceive _ hd
  let final := r.2.runDuties v nd ds
  let S : Family.Local ep (pubOf r.1) → Prop := fun L => Q L ∧
    ((E,u) ∈ L.node.ac.envelopes → (E,u) ∈ nd.st.node.ac.envelopes ∨ u = t ∧
      (Wire.backed L.relay (.envelope E) ∨ Wire.backed final.2 (.envelope E)))
  have mono {xs ys : List (Wire.Object (Fintype.card V))} (h : xs ⊆ ys)
      (hb : Wire.backed xs (.envelope E)) : Wire.backed ys (.envelope E) := by
    obtain ⟨x,hx,hm,ha⟩ := hb
    exact ⟨x,h hx,hm,ha⟩
  have advance {L U : Family.Local ep (pubOf r.1)} (hL : S L) (hU : Q U)
      (hs : L.relay ⊆ U.relay) (hstep : (E,u) ∈ U.node.ac.envelopes →
        (E,u) ∈ L.node.ac.envelopes ∨ u = t ∧ (Wire.backed U.relay (.envelope E) ∨
          Wire.backed final.2 (.envelope E))) : S U := by
    refine ⟨hU,fun hx => ?_⟩
    rcases hstep hx with hold | hnew
    · exact (hL.2 hold).imp id (fun ⟨ht,hb⟩ => ⟨ht,hb.imp (mono hs) id⟩)
    · exact Or.inr hnew
  have hS : S final.1.st := r.2.runDuties_invariant S v ds nd (fun L d hd hL => by
    apply advance hL (ha L d hd hL.1) (act_relay_subset L d)
    intro hx
    rcases (act_envelope_source hL.1.1 d).2 hx with old | ⟨w,hdw,hw,hb⟩
    · exact Or.inl old
    · exact Or.inr ⟨hw.trans (hReceive w (hdw ▸ hd)),Or.inl hb⟩)
    (fun L o dg ho hL => by
      apply advance hL (hr L o dg hL.1) (recordOwn_relay_subset L o dg)
      intro hx
      rcases (recordOwn_envelope_source hL.1.1 o dg).2 hx with old | ⟨hw,hm,hb⟩
      · exact Or.inl old
      · exact Or.inr ⟨hw.trans hL.1.2,Or.inr ⟨o,ho,hm,hb⟩⟩)
    ⟨⟨hPending,htime⟩,Or.inl⟩
  exact ⟨hS.1.1,hS.1.2,hS.2⟩

private theorem blockCorrespondence_atCut (v : V) (i : Nat) :
    BlockCorrespondence (Reads.atCut r v i) := by
  change BlockCorrespondence (r.2.stateBefore i v).st
  induction i with
  | zero => exact BlockCorrespondence.init _ _
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant BlockCorrespondence _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant BlockCorrespondence _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ih.keep rfl ih.erase
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

private theorem seenEnvelopes_atCut (v : V) (i : Nat) : SeenEnvelopes (Reads.atCut r v i) := by
  change SeenEnvelopes (r.2.stateBefore i v).st
  induction i with
  | zero => rintro E ⟨o,ho,_,_⟩; cases ho
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant SeenEnvelopes _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant SeenEnvelopes _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ih
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

private theorem restart_le_atCut (hv : (epbsSystem ep V).Valid r) (v : V) {k i : Nat}
    {u : Time} (hk : k < i) (he : r.2.events[k]? = some (.restart v u)) :
    (u : WithBot Time) ≤ (Reads.atCut r v i).node.ac.restartTime := by
  change (u : WithBot Time) ≤ (r.2.stateBefore i v).st.node.ac.restartTime
  induction i with
  | zero => omega
  | succ i ih =>
    rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hi | rfl
    · specialize ih hi
      cases ht : r.2.events[i]? with
      | none =>
        have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp ht
        unfold Run.stateBefore at ih ⊢
        rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
      | some e =>
        rw [r.2.stateBefore_succ ht]
        by_cases hw : e.node = v
        · let Q := fun L : Family.Local ep (pubOf r.1) => (u : WithBot Time) ≤ restartStamp L
          have ha (L : Family.Local ep (pubOf r.1)) d (h : Q L) : Q (Family.act L d).1 := by
            unfold Q at h ⊢; rwa [act_restartTime]
          have hr (L : Family.Local ep (pubOf r.1)) o ds (h : Q L) :
              Q (Family.recordOwn L o ds) := by
            unfold Q at h ⊢; rwa [recordOwn_restartTime]
          cases e with
          | tick w t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d) (fun L o ds _ => hr L o ds) ih
          | deliver w o t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            exact r.2.deliver_invariant Q _ v o t
              (fun L d _ => ha L d) (fun L x ds _ => hr L x ds) ih
          | restart w t =>
            change w = v at hw; subst w
            rw [Run.step, Function.update_self]
            have ⟨hl, hh⟩ := List.getElem?_eq_some_iff.mp he
            have ⟨hl', hh'⟩ := List.getElem?_eq_some_iff.mp ht
            have h := List.pairwise_iff_getElem.mp hv.sorted k i hl hl' hi
            rw [hh, hh'] at h
            exact WithBot.coe_le_coe.mpr (h.elim LT.lt.le fun h' => h'.1.le)
        · cases e <;> simp only [Event.node] at hw <;>
            rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih
    · rw [r.2.stateBefore_succ he, Run.step, Function.update_self]
      exact le_rfl

private theorem releaseAll_holds_envelope (v : V) (nd : Model.Node (RunProto r))
    (cs : List (RunProto r).Object) (h : SeenEnvelopes nd.st)
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (ho : o ∈ (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).2) :
    (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) nd cs).1.st.node.ac.holds E := by
  induction cs generalizing nd with
  | nil => exact (List.not_mem_nil ho).elim
  | cons c cs ih =>
    rw [releaseAll] at ho ⊢
    by_cases hready : (releasable nd.seen c &&
        (RunProto r).dependencies.ready (closure nd.seen) c) = true
    · rw [ite_eq_left hready] at ho ⊢
      let nd' : Model.Node (RunProto r) :=
        ⟨Family.recordOwn nd.st c (digests r.2.hash c), nd.seen ++ [c]⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact releaseAll_invariant (P := RunProto r) (fun U => U.node.ac.holds E) _ _ _ _
          (fun U x ds _ ⟨t,ht⟩ => ⟨t,recordOwn_envelopes_subset U x ds ht⟩)
          (recordOwn_holds_envelope h o _ hm ha)
      · exact ih nd' (h.recordOwn c _) ho
    · rw [ite_eq_right hready] at ho ⊢
      exact ih nd h ho

private theorem runDuties_holds_envelope (v : V) (nd : Model.Node (RunProto r))
    (ds : List Duty) (h : SeenEnvelopes nd.st)
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (ho : o ∈ (r.2.runDuties v nd ds).2) : (r.2.runDuties v nd ds).1.st.node.ac.holds E := by
  induction ds generalizing nd with
  | nil => exact (List.not_mem_nil ho).elim
  | cons d ds ih =>
    rw (config := {transparency := .default}) [r.2.runDuties_cons] at ho ⊢
    let mid := (r.2.dutyStep v nd d).1
    have hs : SeenEnvelopes mid.st := by
      unfold mid
      rw (config := {transparency := .default}) [r.2.dutyStep_eq]
      split
      · exact releaseAll_invariant (P := RunProto r) SeenEnvelopes _ _ _ _
          (fun U x dg _ hh => hh.recordOwn x dg) (h.act d)
      · exact h
    rcases List.mem_append.mp ho with ho | ho
    · apply r.2.runDuties_invariant (fun U => U.node.ac.holds E) v ds mid
        (fun U d _ ⟨t,ht⟩ => ⟨t,act_envelopes_subset U d ht⟩)
        (fun U x dg _ ⟨t,ht⟩ => ⟨t,recordOwn_envelopes_subset U x dg ht⟩)
      unfold mid
      rw (config := {transparency := .default}) [r.2.dutyStep_eq] at ho ⊢
      by_cases hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role d)
      · rw [ite_eq_left hsel] at ho ⊢
        exact releaseAll_holds_envelope r v _ _ (h.act d) hm ha ho
      · rw [ite_eq_right hsel] at ho
        exact (List.not_mem_nil ho).elim
    · exact ih mid hs ho

private theorem event_holds_released_envelope {v : V} {i : Nat} {t : Time}
    {E : Envelope (Fintype.card V)} {o : (RunProto r).Object}
    (hm : o.msg = .data (.ac (.envelope E))) (ha : Wire.authentic o (.envelope E))
    (he : r.2.SendsAt v i t) (ho : o ∈ r.2.releasesAt i) :
    (Reads.atCut r v (i + 1)).node.ac.holds E := by
  let nd := r.2.stateBefore i v
  let Q : Family.Local ep (pubOf r.1) → Prop := fun U => U.node.ac.holds E
  have hg (U : Model.Node (RunProto r)) : o ∉
      (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) U
        (gossipCandidates (RunProto r) U.st t)).2 := by
    intro h
    obtain ⟨_,_,heq⟩ := mem_gossipCandidates.mp (releaseAll_subset r.2.hash (r.2.ownKey v) U _ _ h)
    rw [heq] at ha
    cases ha
  have finish (U : Model.Node (RunProto r)) (h : Q U.st) :
      Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v) U
        (gossipCandidates (RunProto r) U.st t)).1.st :=
    releaseAll_invariant (P := RunProto r) Q _ _ _ _
      (fun S x dg _ hS => ⟨hS.choose,recordOwn_envelopes_subset S x dg hS.choose_spec⟩) h
  have hSeen := seenEnvelopes_atCut r v i
  change Q (r.2.stateBefore (i + 1) v).st
  rcases he with ht | ⟨x,hd⟩
  · rw [r.2.stateBefore_succ ht, Run.step, Function.update_self]
    simp only [Run.releasesAt, ht] at ho
    by_cases hw : r.1.awake v t = true
    · rw (config := {transparency := .default}) [r.2.tick_of_awake nd v t hw] at ho ⊢
      let U : Model.Node (RunProto r) :=
        ⟨(RunProto r).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩
      have hU : SeenEnvelopes U.st := hSeen
      exact finish _ (runDuties_holds_envelope r v U _ hU hm ha
        ((List.mem_append.mp ho).resolve_right (hg _)))
    · have hfa : r.1.awake v t = false := Bool.eq_false_iff.mpr hw
      rw (config := {transparency := .default}) [r.2.tick_of_asleep nd v t hfa] at ho
      exact (List.not_mem_nil ho).elim
  · rw [r.2.stateBefore_succ hd, Run.step, Function.update_self]
    simp only [Run.releasesAt, hd] at ho
    rw (config := {transparency := .default}) [r.2.deliver_eq nd v x t] at ho ⊢
    let U : Model.Node (RunProto r) :=
      ⟨(RunProto r).process nd.st x (digests r.2.hash x), nd.seen ++ [x]⟩
    have hU : SeenEnvelopes U.st := hSeen
    exact finish _ (runDuties_holds_envelope r v U _ hU hm ha
      ((List.mem_append.mp ho).resolve_right (hg _)))

private theorem deliver_holds_part (hv : (epbsSystem ep V).Valid r)
    (v : V) (i : Nat) (o : Wire.Object (Fintype.card V)) (t : Time)
    (he : r.2.events[i]? = some (.deliver v o t)) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed o.parts (.envelope E)) : (Reads.atCut r v (i+1)).node.ac.holds E := by
  classical
  let nd := r.2.stateBefore i v
  let p := RunProto r
  let x : Wire.Object (pubOf r.1).n := o
  let wire : (protoOf (epbsFamily ep) r.1).Object := o
  let d : List (Wire.Item (pubOf r.1).n × Nat) := Model.digests r.2.hash o
  let s : Family.Local ep (pubOf r.1) := {nd.st with
    relay := []
    inbox := nd.st.inbox ++ [(x,d)]}
  have hsel : r.2.ownKey v ∈ r.2.sel (p.role (.receive t)) := by
    change r.2.ownKey v ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  change (r.2.stateBefore (i+1) v).st.node.ac.holds E
  rw [r.2.stateBefore_succ he]
  change (Function.update (r.2.stateBefore i) v (r.2.deliver nd v o t).1 v).st.node.ac.holds E
  rw [Function.update_self]
  change (let nd₁ : Model.Node p := ⟨s,nd.seen ++ [wire]⟩
    let duties := r.2.runDuties v nd₁ [.receive t,.release]
    (releaseAll p r.2.hash (r.2.ownKey v) duties.1
      (gossipCandidates p duties.1.st t)).1.st.node.ac.holds E)
  dsimp only
  let Q := fun L : Family.Local ep (pubOf r.1) => L.node.ac.holds E
  have hr (U : Family.Local ep (pubOf r.1)) (x : Wire.Object (Fintype.card V)) ds (h : Q U) :
      Q (Family.recordOwn U x ds) := ⟨h.choose,recordOwn_envelopes_subset U x ds h.choose_spec⟩
  have ha (U : Family.Local ep (pubOf r.1)) d (h : Q U) : Q (Family.act U d).1 :=
    ⟨h.choose,act_envelopes_subset U d h.choose_spec⟩
  apply releaseAll_invariant (P := p) Q _ _ _ _ (fun U x ds _ => hr U x ds)
  rw (config := {transparency := .default}) [r.2.runDuties_cons]
  apply r.2.runDuties_invariant Q v _ _ (fun U d _ => ha U d) (fun U x ds _ => hr U x ds)
  rw (config := {transparency := .default}) [r.2.dutyStep_eq, ite_eq_left hsel]
  apply releaseAll_invariant (P := p) Q _ _ _ _ (fun U x ds _ => hr U x ds)
  change Q (Family.act s (.receive t)).1
  change (s.inbox.foldl (fun (U : Family.Local ep (pubOf r.1)) (x, ds) => Family.process U x ds)
    {s with time := t, inbox := []}).node.ac.holds E
  rw [show s.inbox = nd.st.inbox ++ [(x,d)] from rfl, List.foldl_append]
  have h₀ : SeenEnvelopes {s with time := t, inbox := []} := seenEnvelopes_atCut r v i
  have hs : SeenEnvelopes (nd.st.inbox.foldl (fun U (x, ds) => Family.process U x ds)
      {s with time := t, inbox := []}) :=
    List.foldlRecOn (motive := SeenEnvelopes) _ _ h₀ (fun U h (x, ds) _ => h.process x ds)
  exact process_holds_part hs x d hE

private theorem envelopes_cut_subset (v : V) (i : Nat) :
    (Reads.atCut r v i).node.ac.envelopes ⊆ (Reads.atCut r v (i+1)).node.ac.envelopes := by
  change (r.2.stateBefore i v).st.node.ac.envelopes ⊆
    (r.2.stateBefore (i+1) v).st.node.ac.envelopes
  let Q := fun L : Family.Local ep (pubOf r.1) =>
    (r.2.stateBefore i v).st.node.ac.envelopes ⊆ L.node.ac.envelopes
  have ha (L : Family.Local ep (pubOf r.1)) (d : Duty) (h : Q L) : Q (Family.act L d).1 :=
    List.Subset.trans h (act_envelopes_subset L d)
  have hr (L : Family.Local ep (pubOf r.1)) (o : Wire.Object (Fintype.card V)) ds
      (h : Q L) : Q (Family.recordOwn L o ds) :=
    List.Subset.trans h (recordOwn_envelopes_subset L o ds)
  cases he : r.2.events[i]? with
  | none =>
    have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
    unfold Run.stateBefore
    rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ i))]
  | some e =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : e.node = v
    · cases e with
      | tick w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.tick_invariant Q _ v t (fun L d _ => ha L d)
          (fun L o ds _ => hr L o ds) (List.Subset.refl _)
      | deliver w o t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact r.2.deliver_invariant Q _ v o t (fun L d _ => ha L d)
          (fun L o ds _ => hr L o ds) (List.Subset.refl _)
      | restart w t =>
        change w = v at hw
        subst w
        rw [Run.step, Function.update_self]
        exact List.Subset.refl _
    · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]

private theorem envelopes_cut_mono (v : V) {i j : Nat} (hij : i ≤ j) :
    (Reads.atCut r v i).node.ac.envelopes ⊆ (Reads.atCut r v j).node.ac.envelopes := by
  induction j, hij using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k _ ih => exact List.Subset.trans ih (envelopes_cut_subset r v k)

private theorem send_earlier_index (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j : Nat} {t : Time} (hs : r.2.SendsAt v i t)
    {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e) (ht : t < e.time) : i < j := by
  have earlier {src : Event V (RunProto r).Object} (hi : r.2.events[i]? = some src)
      (htime : src.time = t) : i < j := by
    obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', hgetj⟩ := List.getElem?_eq_some_iff.mp hj
    by_contra hn
    rcases (Nat.le_of_not_gt hn).lt_or_eq with hji | rfl
    · have h := List.pairwise_iff_getElem.mp hv.sorted j i hj' hi' hji
      rw [hgetj, hgeti] at h
      change e.time < src.time ∨ _ at h
      rw [htime] at h
      exact h.elim (fun h => ht.not_gt h) (fun h => ht.ne h.1.symm)
    · rw [hgetj] at hgeti
      exact ht.ne (htime.symm.trans (congrArg Event.time hgeti).symm)
  rcases hs with hi | ⟨x,hi⟩
  · exact earlier hi rfl
  · exact earlier hi rfl

private theorem envelope_at_cut_of_earlier_release (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    {t : Time} {o : Wire.Object (Fintype.card V)} (hs : r.2.releases v o t) (ht : t < e.time)
    {E : Envelope (Fintype.card V)} (hm : o.msg = .data (.ac (.envelope E)))
    (ha : Wire.authentic o (.envelope E)) : (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨i,hi,ho⟩ := hs
  obtain ⟨u,hu⟩ := event_holds_released_envelope r hm ha hi ho
  exact ⟨u,envelopes_cut_mono r v (send_earlier_index r hv hi hj ht) hu⟩

private theorem envelope_at_cut_of_receives (hv : (epbsSystem ep V).Valid r)
    {v : V} {i j : Nat} {t : Time} {o : Wire.Object (Fintype.card V)}
    (he : r.2.events[i]? = some (.deliver v o t)) (hij : i < j)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E)) :
    (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨u,hu⟩ := deliver_holds_part r hv v i o t he hE
  exact ⟨u,envelopes_cut_mono r v hij hu⟩

private theorem envelope_at_cut_of_earlier_receipt (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    {t : Time} {o : Wire.Object (Fintype.card V)} (hr : r.2.receives v o t) (ht : t < e.time)
    {E : Envelope (Fintype.card V)} (hE : Wire.backed o.parts (.envelope E)) :
    (Reads.atCut r v j).node.ac.holds E := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hgetj⟩ := List.getElem?_eq_some_iff.mp hj
  apply envelope_at_cut_of_receives r hv hi _ hE
  by_contra hn
  have hji : j ≤ i := Nat.le_of_not_gt hn
  rcases hji.lt_or_eq with hji | rfl
  · have hs := List.pairwise_iff_getElem.mp hv.sorted j i hj' hi' hji
    rw [hgetj, hgeti] at hs
    exact hs.elim (fun h => ht.not_gt h) (fun h => ht.ne h.1.symm)
  · rw [hgetj] at hgeti
    exact ht.ne (congrArg Event.time hgeti).symm

/-- Delivery used for resolution needs the exact envelope, but not a fresh receipt or a
sample. The strict time bound places any earlier receipt before the target event. -/
private theorem transported_envelope_at_cut (hv : (epbsSystem ep V).Valid r)
    {dl dlF : Time → Time} {cut : Time} (hnet : r.2.log.Delivers r.2.point dl dlF cut)
    {v w : V} {t a : Time} {o : Wire.Object (Fintype.card V)}
    (hs : r.2.releases v o t) (hn : ¬ (RunProto r).isFGAtt o)
    (hta : t ≤ a) (hc : dl a ≤ cut) (hh : dl a ≤ r.2.horizon)
    (hw : r.2.point.HonestAt w (dl a)) (ha : r.2.point.AwakeOnClosed w a (dl a))
    {j : Nat} {e : Event V (RunProto r).Object} (hj : r.2.events[j]? = some e)
    (hstrict : dl a < e.time) {E : Envelope (Fintype.card V)}
    (hE : Wire.backed o.parts (.envelope E))
    (hOwn : ∀ u, u ≤ dl a → r.2.releases w o u → (Reads.atCut r w j).node.ac.holds E) :
    (Reads.atCut r w j).node.ac.holds E := by
  have hvT : r.2.point.HonestAt v t := by
    obtain ⟨i, hi, _⟩ := hs
    rcases hi with he | ⟨x, he⟩
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
      exact hv.honest_only _ (hget ▸ List.getElem_mem hlt)
    · obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp he
      exact hv.honest_only _ (hget ▸ List.getElem_mem hlt)
  obtain ⟨u, hu, hsend | hrecv, _⟩ := hnet.msgs v o t hs hvT hn w a hta hc hh hw ha
  · exact hOwn u hu hsend
  · exact envelope_at_cut_of_earlier_receipt r hv hj hrecv (hu.trans_lt hstrict) hE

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
      it.header.heads = q.heads ∧ q.ptc = some it.header.payloads ∧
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
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,hj⟩
  · simp only [hj, not_false_eq_true, ↓reduceIte, List.not_mem_nil] at hm

private theorem slot_at_start (L : Family.Local ep (pubOf r.1)) (s : Nat) :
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
  have hj := (propose_act_views hact htall).2.2.2.2.2.2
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
  let Q := fun U : Family.Local ep (pubOf r.1) => (u : WithBot Time) ≤ restartStamp U
  have hL : Q L := hreach Q
    (fun U d h => by unfold Q at *; rwa [act_restartTime])
    (fun U x ds h => by unfold Q at *; rwa [recordOwn_restartTime]) (fun _ _ _ h => h) hcut
  have hslot : (Family.params L).slot L.time = s+1 := hLt.symm ▸ slot_at_start r L (s+1)
  have hcast : ((s+1 : Nat) : Int) - 1 = s := by omega
  unfold AC.joined at hj
  rw [hslot,hcast] at hj
  exact hau.not_ge (WithBot.coe_le_coe.mp (hL.trans hj))

private theorem proposed_carrier_views {i : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hpos : 0 < C.slot)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) :
    ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o C ∧
      C.acPayload.heads = q.heads ∧ q.ptc = some C.acPayload.payloads := by
  obtain ⟨htick,o,ho,it,hm,ha,hC⟩ := hC
  obtain ⟨T,_,⟨args,hact,_⟩,⟨q',_,htall,_,huniq⟩,_,_⟩ :=
    released_item_propose hpos htick ho hm
  obtain rfl := huniq q hq hk
  obtain ⟨_,_,hh,hp,_⟩ := propose_act_views hact htall
  refine ⟨o,ho,⟨it,hm,ha,hC⟩,?_⟩
  have eh : C.acPayload.heads = it.header.heads :=
    congrArg (fun B => B.acPayload.heads) hC
  have ep : C.acPayload.payloads = it.header.payloads :=
    congrArg (fun B => B.acPayload.payloads) hC
  exact ⟨eh.trans hh,hp.trans (congrArg some ep.symm)⟩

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
  obtain ⟨_,hargs,_,_,hw,hf,_⟩ := propose_act_views hact htall
  have hb : BlockCorrespondence L := hreach BlockCorrespondence (fun _ d h => h.act d)
    (fun _ x ds h => h.recordOwn x ds) (fun _ _ _ h => h)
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

omit [DecidableEq V] in
private theorem backed_by_proposal_parts {E : Env V} {T : Family.Local ep (pubOf E)}
    {it : Wire.Item (Fintype.card V)} {o : Wire.Object (Fintype.card V)}
    {args : List (Wire.Object (Fintype.card V))} {s : Nat}
    (hm : (Model.Msg.item it, args) ∈ (Family.act T (.propose s)).2)
    (ho : o.carried = args) {q : Tally (Fintype.card V)}
    (hq : (Family.act T (.propose s)).1.node.ac.tallies = q :: T.node.ac.tallies)
    {m : Message (Fintype.card V)} (hn : ∀ x, Wire.authentic x m → x.auth ≠ .none)
    (hback : Wire.backed T.seen m) : Wire.backed o.parts m := by
  classical
  obtain ⟨_,hargs,_,_,_⟩ := propose_act_views hm hq
  obtain ⟨x,hx,hxm,hxa⟩ := hback
  have hcarried : x ∈ o.carried := by
    rw [ho,hargs]
    exact List.mem_filter.mpr ⟨hx,decide_eq_true (hn x hxa)⟩
  exact ⟨x,Obj.Contains.step hcarried (Obj.Contains.refl x),hxm,hxa⟩

open Classical in
private theorem proposed_screened_heads {i s : Nat} {C : Beacon (Fintype.card V)}
    (hC : Proposed ep r i C) (hCs : C.slot = s + 1)
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r (r.2.key C.proposer) i)
    (hk : q.kind = .proposer) (hs : (Family.params (Reads.atCut r (r.2.key C.proposer) i)).slot
      q.time = s + 1) : ∃ L : Family.Local ep (pubOf r.1),
      WalkInput (Family.params L) q true (eraseState L.node.ac) ∧
      ∃ o ∈ r.2.releasesAt i, SignedProposal ep r o C ∧
        ((∀ a ∈ L.node.ac.heads, Wire.backed L.seen (.head a.1)) →
          let held := q.heads.held.filter fun b =>
            b.slot + 1 = C.slot ∧ Wire.backed o.parts (.head b)
          (⟨held,q.heads.support ∩ held⟩ : Declaration (Fintype.card V) Node) = q.heads) := by
  classical
  have hpos : 0 < C.slot := by omega
  obtain ⟨htick,o,ho,it,hm,ha,hbc⟩ := hC
  obtain ⟨L,_,⟨args,hact,hoeq⟩,⟨q',_,htall,_,huniq⟩,_,_⟩ :=
    released_item_propose hpos htick ho hm
  obtain rfl := huniq q hq hk
  obtain ⟨_,_,_,_,hw,_⟩ := propose_act_views hact htall
  have hp : q.heads = (eraseState L.node.ac).headView q.frame s ⊤ := by
    rw [(walkInput_views _ _ hw).1]
    simp [AC.views, show (Family.params L).slot q.time = s + 1 from hs]
    rfl
  refine ⟨L,hw,o,ho,⟨it,hm,ha,hbc⟩,fun hBacking => ?_⟩
  have hSupport : q.heads.support ⊆ q.heads.held := by
    rw [hp]
    exact fun _ hb => (mem_read_support.mp hb).1
  have hHeld : ∀ b ∈ q.heads.held, b.slot + 1 = C.slot ∧ Wire.backed o.parts (.head b) := by
    intro b hb
    rw [hp] at hb
    obtain ⟨u,hu,hbs,_⟩ := mem_read_held.mp hb
    refine ⟨by rw [hbs,hCs], backed_by_proposal_parts hact (by rw [hoeq]; rfl) htall ?_ ?_⟩
    · intro x hx
      change x.auth = .signed b.signer (.c1 b.slot) at hx
      rw [hx]
      exact fun he => nomatch he
    · exact hBacking (b,u) hu
  dsimp only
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

private theorem castAppend_tick (nd : Model.Node (RunProto r)) (v : V) (t : Time)
    (hb : BlockCorrespondence nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t := by
  suffices hh : CastAppend (Family.params nd.st) nd.st.node.ac (r.2.tick nd v t).1.st.node.ac t ∧
      (r.2.tick nd v t).1.st.time = t ∧ BlockCorrespondence (r.2.tick nd v t).1.st from hh.1
  apply r.2.tick_invariant (fun U =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ BlockCorrespondence U)
  · intro U d hd h
    have ht : ∀ u, (d = .tick u ∨ d = .receive u) → u = t := by
      intro u he
      change List.Mem d ([Duty.tick t] ++ (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then
        [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
        (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then
          [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++
        [.receive t,.release,.attest]) at hd
      rcases he with rfl | rfl <;> split_ifs at hd <;>
        simp only [List.cons_append, List.nil_append] at hd <;>
        (repeat first | rfl | contradiction | cases ‹List.Mem _ _›)
    have ha := CastAppend.act U d h.2.2
    have hc := congrArg Prod.snd (Family.act_key_time U d)
    refine ⟨h.1.trans _ ?_, hc.trans ?_,h.2.2.act d⟩
    · cases d <;> first
      | exact h.2.1 ▸ ha
      | exact ht _ (Or.inl rfl) ▸ ha
      | exact ht _ (Or.inr rfl) ▸ ha
    · cases d <;> first | exact h.2.1 | exact ht _ (Or.inr rfl)
  · intro U o ds _ h
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U o ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U o ds)).trans h.2.1,h.2.2.recordOwn o ds⟩
  · exact ⟨.of_eq _ rfl,rfl,hb⟩

private theorem castAppend_deliver (hv : (epbsSystem ep V).Valid r)
    (nd : Model.Node (RunProto r)) (v : V)
    (o : Wire.Object (Fintype.card V)) (t : Time) (hb : BlockCorrespondence nd.st) :
    CastAppend (Family.params nd.st) nd.st.node.ac (r.2.deliver nd v o t).1.st.node.ac t := by
  -- The only change of clock in this event is the first duty, before it processes the packet.
  let wire : (RunProto r).Object := o
  let part : Wire.Object (pubOf r.1).n := o
  let ds : List (Wire.Item (pubOf r.1).n × Nat) := Model.digests r.2.hash wire
  let pre : Model.Node (RunProto r) := ⟨{nd.st with
    relay := []
    inbox := nd.st.inbox ++ [(part,ds)]}, nd.seen ++ [wire]⟩
  let mid := (r.2.dutyStep v pre (.receive t)).1
  let Q := fun U : Family.Local ep (pubOf r.1) =>
    CastAppend (Family.params nd.st) nd.st.node.ac U.node.ac t ∧ U.time = t ∧ BlockCorrespondence U
  have hr : ∀ U x ds, Q U → Q (Family.recordOwn U x ds) := fun U x ds h =>
    ⟨h.1.trans _ (h.2.1 ▸ CastAppend.recordOwn U x ds h.2.2),
      (congrArg Prod.snd (Family.recordOwn_key_time U x ds)).trans h.2.1,h.2.2.recordOwn x ds⟩
  have hm : Q mid.st := by
    change Q (r.2.dutyStep v pre (.receive t)).1.st
    have hsel : r.2.ownKey v ∈ r.2.sel ((RunProto r).role (.receive t)) := by
      change r.2.ownKey v ∈ r.2.sel .localDuty
      rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
      exact Finset.mem_univ _
    rw (config := {transparency := .default}) [r.2.dutyStep_eq]
    rw [ite_eq_left hsel]
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    exact ⟨CastAppend.act pre.st (.receive t) hb,
      congrArg Prod.snd (Family.act_key_time pre.st (.receive t)),
      BlockCorrespondence.act (L := pre.st) hb (.receive t)⟩
  have hpost : Q (r.2.deliver nd v o t).1.st := by
    change Q (releaseAll (RunProto r) r.2.hash (r.2.ownKey v)
      (r.2.runDuties v pre [.receive t,.release]).1 _).1.st
    apply releaseAll_invariant (P := RunProto r) Q _ _ _ _ (fun U x ds _ => hr U x ds)
    rw (config := {transparency := .default}) [r.2.runDuties_cons]
    refine r.2.runDuties_invariant Q v [.release] mid ?_ (fun U x ds _ => hr U x ds) hm
    intro U d hd h
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨h.1.trans _ (h.2.1 ▸ CastAppend.act U .release h.2.2),
      (congrArg Prod.snd (Family.act_key_time U .release)).trans h.2.1,h.2.2.act .release⟩
  exact hpost.1

private theorem castAppend_cut (hv : (epbsSystem ep V).Valid r) (v : V) (j : Nat) :
    ∃ qs, (Reads.atCut r v (j+1)).node.ac.tallies = qs ++ (Reads.atCut r v j).node.ac.tallies ∧
      ∀ q ∈ qs,
        CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac q ∧
          (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  change ∃ qs, (r.2.stateBefore (j+1) v).st.node.ac.tallies =
      qs ++ (r.2.stateBefore j v).st.node.ac.tallies ∧ ∀ q ∈ qs,
      CastInput (Family.params (r.2.stateBefore j v).st) (r.2.stateBefore (j+1) v).st.node.ac q ∧
        (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1))
  cases he : r.2.events[j]? with
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    refine ⟨[],?_,by simp⟩
    change (r.2.stateBefore (j+1) v).st.node.ac.tallies = (r.2.stateBefore j v).st.node.ac.tallies
    unfold Run.stateBefore
    rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
  | some e =>
    rw [r.2.stateBefore_succ he]
    rw [show r.2.cutTime (j+1) = e.time from by simp [Run.cutTime,he]]
    cases e with
    | tick w t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_tick r (r.2.stateBefore j v) v t (blockCorrespondence_atCut r v j)).2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | deliver w o t =>
      by_cases hw : w = v
      · subst w
        rw [Run.step, Function.update_self]
        exact (castAppend_deliver r hv (r.2.stateBefore j v) v o t
          (blockCorrespondence_atCut r v j)).2.2
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl
    | restart w t =>
      by_cases hw : w = v
      · subst w
        refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_self]
        rfl
      · refine ⟨[],?_,by simp⟩
        rw [Run.step, Function.update_of_ne (Ne.symm hw)]
        rfl

private theorem castInput_atCut (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) :
    CastInput (Family.params (Reads.atCut r v j)) (Reads.atCut r v (j+1)).node.ac q ∧
      (q.emittedHead ≠ none → q.time = r.2.cutTime (j+1)) := by
  obtain ⟨qs, hqs, hcast⟩ := castAppend_cut r hv v j
  simp only [Reads.talliesAt, hqs, List.length_append, Nat.add_sub_cancel, List.take_append,
    List.take_length, Nat.sub_self, List.take_zero, List.append_nil] at hq
  exact hcast q (List.mem_reverse.mp hq)

private theorem cast_event (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ e, r.2.events[j]? = some e ∧ e.time = q.time := by
  have ht := (castInput_atCut r hv hq).2 (by simp [hh])
  cases he : r.2.events[j]? with
  | some e => exact ⟨e, rfl, by simpa [Run.cutTime, he] using ht.symm⟩
  | none =>
    have hlen : r.2.events.length ≤ j := List.getElem?_eq_none_iff.mp he
    have hcuts : r.2.stateBefore (j+1) = r.2.stateBefore j := by
      unfold Run.stateBefore
      rw [List.take_of_length_le hlen, List.take_of_length_le (hlen.trans (Nat.le_succ j))]
    unfold Reads.talliesAt at hq
    change q ∈ (((r.2.stateBefore (j+1) v).st.node.ac.tallies.take
      ((r.2.stateBefore (j+1) v).st.node.ac.tallies.length -
        (r.2.stateBefore j v).st.node.ac.tallies.length)).reverse) at hq
    rw [hcuts, Nat.sub_self, List.take_zero, List.reverse_nil] at hq
    exact (List.not_mem_nil hq).elim

/-- The emitted HEAD in an event tally comes from a concrete pre-cast walk, even when
the event subsequently processes other parts or retries. -/
theorem walkInput_of_head_cast (hv : (epbsSystem ep V).Valid r)
    {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let sp := Family.params (Reads.atCut r v j)
    ∃ A, q.kind = .voter ∧ h.slot = sp.slot q.time ∧
      q.time ≤ sp.ts (sp.slot q.time) + sp.Δ ∧ AC.joined sp A q.time ∧
      Set.InjOn Goldilocks.Block.root q.frame.tree ∧
      WalkInput sp q false A ∧ A.heads ⊆ (Reads.atCut r v (j+1)).node.ac.heads ∧
      A.ptc ⊆ (Reads.atCut r v (j+1)).node.ac.ptc ∧
      (∀ B ∈ q.frame.tree, ∃ t, (B,t) ∈ A.blocks) ∧
      (∀ B t, (B,t) ∈ A.blocks → ∀ D ∈ q.frame.tree, D.root = B.root → D = B) ∧
      ∃ self e, e ∈ (AC.tryHead sp A q.frame q.time self).2 ∧ e.msg = .head h :=
  (castInput_atCut r hv hq).1 h hh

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
  obtain ⟨A,_,hys,_,_,hr,hw,_,_,_,_,self,e,he,hm⟩ := walkInput_of_head_cast r hv hyq hh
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
    ∃ ptc, qy.ptc = some ptc ∧ (ScoreViewAgree C.acPayload.heads qy.heads →
      ∀ B ∈ qp.frame.tree, B.slot ≤ s →
      (B.slot = s → ScoreViewAgree C.acPayload.payloads ptc) →
      (dp ⟨B.root,.full⟩ ↔ dy ⟨B.root,.full⟩) → (dp ⟨B.root,.empty⟩ ↔ dy ⟨B.root,.empty⟩) →
      (B.slot < s → (ForkChoice.parentViable qp.frame B ↔ ForkChoice.parentViable qy.frame B)) →
      chooseStatus qp.frame ap (s+1) B C.acPayload.heads C.acPayload.payloads dp P.holds id =
      chooseStatus qy.frame ay (s+1) B qy.heads ptc dy Y.holds id) := by
  let L := Reads.atCut r (r.2.key C.proposer) i
  let sp := Family.params L
  have hpos : 0 < C.slot := by omega
  obtain ⟨_,_,_,hc,_⟩ := proposed_carrier_views r hC hpos hpq hpk
  obtain ⟨_,_,hpr⟩ := proposed_walkInput r hC hpos hpq hpk
  obtain ⟨_,_,_,_,_,hyr,_⟩ := walkInput_of_head_cast r hv hyq hh
  have hps : sp.slot qp.time = s+1 := hpt ▸ slot_at_start r L (s+1)
  have hptc := (walkInput_views sp Y hY).2
  refine ⟨_,hptc,?_⟩
  rw [hc]
  intro hhead B hB hs hptc hfull hempty hparent
  exact walk_eq_of_views_and_domain sp hP hY hpd hyd hpr hyr htree hB hs hhead
    (tally_proposer_support sp P hP hps) hptc hfull hempty hparent

private theorem proposed_cast_opponents (hv : (epbsSystem ep V).Valid r)
    {s i j : Nat} {C : Beacon (Fintype.card V)} {y : V}
    (hCs : C.slot = s + 1) (hC : Proposed ep r i C)
    {qp qy : Tally (Fintype.card V)}
    (hpq : qp ∈ Reads.talliesAt r (r.2.key C.proposer) i) (hpk : qp.kind = .proposer)
    (hpt : qp.time = 4 * r.1.ΔAC * (s + 1 : Nat))
    (hyq : qy ∈ Reads.talliesAt r y j) {h : HeadVote (Fintype.card V)}
    (hh : qy.emittedHead = some h) (hs : h.slot = s + 1)
    (htree : {B ∈ qp.frame.tree | B.slot ≤ s} = {B ∈ qy.frame.tree | B.slot ≤ s})
    (hCy : C ∈ qy.frame.tree)
    (hSync : AdmissionSync ep r s State.heads qp.heads)
    (hj : j + 1 ≤ r.2.events.length)
    (hHonest : r.2.point.HonestAt y qy.time)
    {P Y : State (Fintype.card V)}
    (hP : WalkInput (Family.params (Reads.atCut r (r.2.key C.proposer) i)) qp true P)
    (hY : WalkInput (Family.params (Reads.atCut r y j)) qy false Y)
    (hyPool : Y.heads ⊆ (Reads.atCut r y (j + 1)).node.ac.heads)
    (hCA : C ∈ Y.blocks.map Prod.fst)
    (hUnique : ∀ B ∈ qy.frame.tree, B.slot = s + 1 → B = C)
    (hd : (Y.declarations C.root).1 = qp.heads)
    (hRes : ∀ v ∈ (Y.headView qy.frame s (Goldilocks.AC.ETime.of
        (Goldilocks.AC.freeze (Family.params (Reads.atCut r y j)) (s + 1)))).support,
        v ∈ qp.heads.held → P.headStamp qp.frame v < ⊤)
    (hBack : qy.time = 4 * r.1.ΔAC * (s + 1 : Nat) + r.1.ΔAC →
        ∀ v ∈ qp.heads.support, Y.headStamp qy.frame v < ⊤) :
    ∀ B ∈ qp.frame.tree, B.slot ≤ s →
      let a : Node := ⟨B.root,.pending⟩
      opponents qy.frame qy.heads a ⊆ opponents qp.frame C.acPayload.heads a ∧
      (qy.time = 4 * r.1.ΔAC * (s+1 : Nat) + r.1.ΔAC →
        opponents qy.frame qy.heads a = opponents qp.frame C.acPayload.heads a) := by
  let L := Reads.atCut r (r.2.key C.proposer) i
  let sp := Family.params L
  have hpos : 0 < C.slot := by omega
  obtain ⟨_,_,_,hc,_⟩ := proposed_carrier_views r hC hpos hpq hpk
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
  obtain ⟨hf,hr⟩ := opponents_of_walkInputs sp hP hY hps hySlot hpr hyr htree hCy hCs hCA hUnique
    hd hHeld hRes hB hsB
  exact ⟨hf,fun ht => hr (hBack ht)⟩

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
      (Y.declarations C.root).1 = qp.heads)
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
  refine proposed_cast_opponents r hv hCs hC hpq hpk hpt hyq hh hs htree hCy hSync hj hHonest
    hP hY hpool (List.mem_map.mpr ⟨(C,u),hu,rfl⟩) hUnique (hDecl Y hY) ?_ ?_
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
  · intro ht v hv
    have hps : (Family.params L).slot qp.time = s+1 := hpt ▸ slot_at_start r L (s+1)
    have hheads : qp.heads = (eraseState L.node.ac).headView qp.frame s ⊤ := by
      rw [(walkInput_views _ _ hP).1]
      simp [AC.views, hps]
      rfl
    rw [hheads] at hv
    exact headStamp_of_earlier_support hv htree
      (fun B u hb hroot D hD hDroot => hPR B u hb D hD (hDroot.trans hroot.symm)) hYB
      (fun _ E u hE _ => hReverse ht L o hP ho hSigned Y hY E ⟨u,hE⟩)

end Run

end Consensus.EpbsGoldilocks

end

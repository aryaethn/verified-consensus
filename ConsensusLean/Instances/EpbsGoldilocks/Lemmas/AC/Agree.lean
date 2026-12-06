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


public section

namespace Consensus.EpbsGoldilocks

variable (sp : Goldilocks.AC.ACParams)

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

private theorem equivocation_cards {α : Type} {d : Declaration n α}
    {k : Fin n} {u v : Ballot n α} (hu : u ∈ d.held) (hv : v ∈ d.held)
    (huk : u.signer = k) (hvk : v.signer = k) (hne : u ≠ v) :
    1 < (d.held.filter fun b => b.signer = k).card := by
  classical
  by_contra! h
  exact hne (Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ⟨hu,huk⟩)
    _ (Finset.mem_filter.mpr ⟨hv,hvk⟩))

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

section Run

open Model
variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
variable (r : (epbsSystem ep V).Run)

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

end Run

end Consensus.EpbsGoldilocks

end

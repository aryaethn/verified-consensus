module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WildcardLead
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusChoice

/-! # A cast walk passes a node below a wildcard cover

The edge inputs of `walk_through` from a cover of a node `y` in the cast views, counting
equivocations as wildcards: every signer of `S` participates and equivocates or holds a supported
ballot at or above `y`, and the participants outside `S`, together with the equivocators, are
fewer than `S` (the form `CastVoterCover` returns, JointCarry.lean). Every node `x` below `y` and
above the recorded anchor is then below the raw cast walk head: each child on the way leads
(`AC.covered_child_leads`) and each older split elects the status toward `y`
(`chooseStatus_of_carried_cover`). This serves the optimistic origin of the proposer's anchor,
whose three-quarter quorum is relayed into the cast views. -/

public section

namespace Consensus.EpbsGoldilocks

variable {sp : Goldilocks.AC.ACParams}

open Classical in
/-- **A node below a wildcard cover is below the raw cast walk head.** In the recorded cast walk
(`hA`, `hq`), let `x` (of beacon `b`) be above `aq` and below `y`, and let `S` cover `y` in
`q.heads` with the participants outside `S` or equivocating fewer than `|S|`. If every edge
`B → C` between `aq` and `x` has `C`'s PENDING node and `B`'s chosen status in `dq` and an older
split, and a refined `x` is in `dq` with `b.slot + 2 ≤ slot`, then `x` is below the raw walk
head. -/
theorem walk_through_of_cover {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x y : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x) (hxy : Extends q.frame x y) (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ q.heads.participants ∧
      (1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧ Extends q.frame y c.target))
    (hBad : (q.heads.participants.filter fun k => k ∉ S ∨
      1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧ b.slot + 2 ≤ sp.slot q.time) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  classical
  set P := q.heads.participants
  let E := S.filter fun i => 1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = i).card
  have hSP : S ⊆ P := fun k hk => (hS k hk).1
  -- The participants plus the equivocators of `S` are fewer than twice `S`.
  have hMargin : P.card + E.card < 2 * S.card := by
    have hsub : (P \ S) ∪ E ⊆ P.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hk
        exact Finset.mem_filter.mpr ⟨hp, Or.inl hn⟩
      · obtain ⟨hkS, he⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hSP hkS, Or.inr he⟩
    have hdisj : Disjoint (P \ S) E := by
      rw [Finset.disjoint_left]
      intro k hk hkE
      exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mp hkE).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h3 := Finset.card_sdiff_add_card_inter P S
    rw [Finset.inter_eq_right.mpr hSP] at h3
    omega
  -- The status toward a refined node below `y` is elected at an older split.
  have status : ∀ B : Beacon sp.n, B ∈ q.frame.tree → ∀ st : Status, st ≠ .pending →
      Extends q.frame ⟨B.root, st⟩ y → dq ⟨B.root, st⟩ → B.slot + 2 ≤ sp.slot q.time →
      chooseStatus q.frame aq (sp.slot q.time) B q.heads
        (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st := by
    intro B hB st hst hBy hd hs
    have hst' : st = if decide (st = .full) then .full else .empty := by
      cases st <;> simp_all
    rw [hst'] at hBy hd ⊢
    refine chooseStatus_of_carried_cover hs (decide (st = .full)) S P hSP subset_rfl
      (fun i hi => ?_) (fun z hF hE => ?_) hd hMargin
    · rcases (hS i hi).2 with he | ⟨c, hc, hci, hcs, hyc⟩
      · exact Or.inl he
      · exact Or.inr ⟨c, hc, hci, hcs, hBy.trans hyc⟩
    · exact absurd (split_exclusive hRoot hB (by simp) hF hE (by simp)) (by simp)
  refine walk_through hA hq hTree hRoot hb hxb hax ?_ ?_ ?_
  · intro B C st hB hC hBind haB hCx
    obtain ⟨-, hdB, hs⟩ := hDom B C st hB hC hBind haB hCx
    have hst : st ≠ .pending := fun h => by rw [h] at hBind; exact hBind.2.2
    have hBC : Extends q.frame ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hBind⟩⟩
    exact status B hB st hst ((hBC.trans hCx).trans hxy) hdB hs
  · intro B C st hB hC hBind haB hCx
    obtain ⟨hdC, -, -⟩ := hDom B C st hB hC hBind haB hCx
    obtain ⟨hgate, hlead⟩ := AC.covered_child_leads hRoot S E hS
      (fun k hk he => Finset.mem_filter.mpr ⟨hk, he⟩) (by omega) hB hC hBind (hCx.trans hxy)
    exact ⟨⟨hdC, Or.inr (Or.inr hgate)⟩, hlead⟩
  · intro hx
    obtain ⟨hd, hs⟩ := hHere hx
    have hxe : (⟨b.root, x.status⟩ : Node) = x := by
      obtain ⟨xr, xs⟩ := x
      change xr = b.root at hxb
      rw [hxb]
    exact status b hb x.status hx (by rw [hxe]; exact hxy) (by rw [hxe]; exact hd) hs

open Classical in
/-- **A node below a relayed optimistic quorum is below the raw cast walk head.** The ballots
`T` (an optimistic read's supporters, relayed into the cast views as C-AC's
`optSupporters_in_cast_views` gives) each have a participating signer and are either held,
supported and at or above `y`, or equivocated in the views. With `3c ≤ 4|signers(T)|`, at most `c`
participants and fewer than `c/2` equivocating participants, `walk_through_of_cover` applies to
the signers of `T`. -/
theorem walk_through_of_quorum {q : Tally sp.n} {A : State sp.n}
    (hA : WalkInput sp q false A) {aq : Node} {dq : Node → Prop}
    (hq : q.walkDomain = some (aq, dq)) (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x y : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x) (hxy : Extends q.frame x y) {c : Nat}
    (T : Finset (HeadVote sp.n))
    (hT : ∀ v ∈ T, v.signer ∈ q.heads.participants ∧
      ((v ∈ q.heads.held ∧ v ∈ q.heads.support ∧ Extends q.frame y v.target) ∨
        1 < (q.heads.held.filter fun (w : HeadVote sp.n) => w.signer = v.signer).card))
    (hq3 : 3 * c ≤ 4 * (T.image Ballot.signer).card) (hP : q.heads.participants.card ≤ c)
    (hEq : 2 * (q.heads.participants.filter fun k =>
      1 < (q.heads.held.filter fun (w : HeadVote sp.n) => w.signer = k).card).card < c)
    (hDom : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      dq ⟨C.root, .pending⟩ ∧ dq ⟨B.root, st⟩ ∧ B.slot + 2 ≤ sp.slot q.time)
    (hHere : x.status ≠ .pending → dq x ∧ b.slot + 2 ≤ sp.slot q.time) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  classical
  set P := q.heads.participants
  set S := T.image Ballot.signer
  have hS : ∀ k ∈ S, k ∈ P ∧
      (1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ v ∈ q.heads.held, v.signer = k ∧ v ∈ q.heads.support ∧ Extends q.frame y v.target) := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hp, ⟨hh, hs, hy⟩ | he⟩ := hT v hv
    · exact ⟨hp, Or.inr ⟨v, hh, rfl, hs, hy⟩⟩
    · exact ⟨hp, Or.inl he⟩
  have hSP : S ⊆ P := fun k hk => (hS k hk).1
  have hBad : (P.filter fun k => k ∉ S ∨
      1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card := by
    have hsub : (P.filter fun k => k ∉ S ∨
        1 < (q.heads.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ⊆
        (P \ S) ∪ P.filter fun k =>
          1 < (q.heads.held.filter fun (w : HeadVote sp.n) => w.signer = k).card := by
      intro k hk
      obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
      rcases hk with hn | he
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (P \ S) (P.filter fun k =>
      1 < (q.heads.held.filter fun (w : HeadVote sp.n) => w.signer = k).card)
    have h3 := Finset.card_sdiff_add_card_inter P S
    rw [Finset.inter_eq_right.mpr hSP] at h3
    omega
  exact walk_through_of_cover hA hq hTree hRoot hb hxb hax hxy S hS hBad hDom hHere

end Consensus.EpbsGoldilocks

end

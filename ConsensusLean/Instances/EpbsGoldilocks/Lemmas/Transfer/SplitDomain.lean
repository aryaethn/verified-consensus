module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockFrame
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree

/-! # The rival status at a replayed binding edge

At a binding edge `B → C` (status `st`) on the cast frame's ancestry of the unique current-slot
proposal `Q`, with `B` of slot at most `k` (the frames agree on blocks and viable heads up to slot
`k`), membership of the *rival* node `⟨B, σ⟩` (`σ ≠ st`) in the cast walk's restricted domain gives
its membership in the proposer's unrestricted domain (`domain_empty_of_cast`,
`domain_full_of_cast`, the latter with the proposer's readiness of `B`). The viable witness of a
rival node cannot be `Q`: `Q` is reached through `C`, the only child of `B` on its ancestry. -/

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Slots grow along ancestry in a bound tree. -/
private theorem slot_le_of_anc {T : Set (Beacon n)} (hBound : BoundTree T) {X Y : Beacon n}
    (h : Goldilocks.Anc T X Y) : X.slot ≤ Y.slot := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih =>
    obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1 _ hp.1 hp.2.2
    exact ih.trans hs.2.1.le

/-- Ancestry below slot `k` carries to a frame with the same blocks up to slot `k`. -/
private theorem anc_transfer {Φ Ψ : Frame n} {k : Nat} (hBound : BoundTree Φ.tree)
    (hTree : {X ∈ Ψ.tree | X.slot ≤ k} = {X ∈ Φ.tree | X.slot ≤ k}) {X W : Beacon n}
    (h : Φ.Anc X W) (hW : W ∈ Φ.tree) (hWs : W.slot ≤ k) : Ψ.Anc X W := by
  revert hW hWs
  induction h with
  | refl => exact fun _ _ => .refl
  | @tail P W' _ hp ih =>
    intro hW hWs
    obtain ⟨st, hs⟩ := boundTree_iff.mp hBound _ hp.2.1 _ hp.1 hp.2.2
    have hPs : P.slot ≤ k := hs.2.1.le.trans hWs
    exact (ih hp.1 hPs).tail ⟨(hTree.ge ⟨hp.1, hPs⟩).1, (hTree.ge ⟨hW, hWs⟩).1, hp.2.2⟩

private theorem child_binding_unique' {B Q : Beacon n} {u v : Status}
    (hu : ChildBinds B Q u) (hv : ChildBinds B Q v) : u = v := by
  have hU := hu.2.2
  have hV := hv.2.2
  clear hu hv
  cases u <;> cases v <;> simp_all

/-- Two children of `B` on the ancestry of one block are equal. -/
private theorem child_eq_of_common {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) (hBound : BoundTree Φ.tree)
    {B C C' Q : Beacon n} {st σ : Status} (hB : B ∈ Φ.tree) (hBC : ChildBinds B C st)
    (hBC' : ChildBinds B C' σ) (hCQ : Φ.Anc C Q) (hC'Q : Φ.Anc C' Q) : C = C' := by
  have step : ∀ {X Y : Beacon n} {u v : Status}, ChildBinds B X u → ChildBinds B Y v →
      Φ.Anc X Y → X = Y := by
    intro X Y u v hX hY hXY
    rcases hXY.cases_tail with he | ⟨P, hXP, hPY⟩
    · exact he.symm
    · obtain rfl : P = B := hRoot hPY.1 hB (Option.some.inj (hPY.2.2.symm.trans hY.1))
      exact absurd (slot_le_of_anc hBound hXP) (not_le.mpr hX.2.1)
  rcases anc_comparable_of_common hRoot hCQ hC'Q with h | h
  · exact step hBC hBC' h
  · exact (step hBC' hBC h).symm

/-- **The viable part of a rival node carries from the cast frame to the proposer frame.** -/
theorem rivalViable_of_cast {Φ Ψ : Frame n} {k : Nat} {S : Set (Beacon n)}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) (hBound : BoundTree Φ.tree)
    (hTree : {X ∈ Ψ.tree | X.slot ≤ k} = {X ∈ Φ.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ Φ.tree, X.slot ≤ k → (X ∈ Φ.viableHeads ↔ X ∈ Ψ.viableHeads))
    (hRooted : ∀ X ∈ Ψ.tree, Ψ.Anc Ψ.F X) (hS : S ⊆ Φ.tree)
    (hSlots : ∀ X ∈ Φ.tree, X.slot ≤ k + 1) {Q : Beacon n}
    (hUnique : ∀ X ∈ Φ.tree, X.slot = k + 1 → X = Q)
    {B C : Beacon n} {st σ : Status} (hB : B ∈ Φ.tree) (hBs : B.slot ≤ k)
    (hBC : ChildBinds B C st) (hCQ : Φ.Anc C Q) (hσ : σ ≠ st)
    (h : ∃ B' ∈ Φ.viableTree S, B'.root = B.root ∧
      (B' ∈ Φ.viableHeads ∨ ∃ C' ∈ Φ.viableTree S, ChildBinds B' C' σ)) :
    B ∈ Ψ.viableTree Ψ.tree ∧
      (B ∈ Ψ.viableHeads ∨ ∃ C' ∈ Ψ.viableTree Ψ.tree, ChildBinds B C' σ) := by
  obtain ⟨B', ⟨hB'S, -, -⟩, hB'r, hcase⟩ := h
  obtain rfl : B' = B := hRoot (hS hB'S) hB hB'r
  have toVT : ∀ X W, X ∈ Φ.tree → X.slot ≤ k → W ∈ S → W ∈ Φ.viableHeads → W.slot ≤ k →
      Φ.Anc X W → X ∈ Ψ.viableTree Ψ.tree := fun X W hX hXs hWS hWv hWs hXW =>
    ⟨(hTree.ge ⟨hX, hXs⟩).1, hRooted _ (hTree.ge ⟨hX, hXs⟩).1, W, (hTree.ge ⟨hS hWS, hWs⟩).1,
      (hViable W (hS hWS) hWs).mp hWv, anc_transfer hBound hTree hXW (hS hWS) hWs⟩
  rcases hcase with hv | ⟨C', ⟨hC'S, -, W, hWS, hWv, hC'W⟩, hBC'⟩
  · exact ⟨toVT B' B' hB hBs hB'S hv hBs .refl, Or.inl ((hViable B' hB hBs).mp hv)⟩
  have hC' : C' ∈ Φ.tree := hS hC'S
  have hBC'a : Φ.Anc B' C' := Relation.ReflTransGen.single ⟨hB, hC', hBC'.1⟩
  rcases (hSlots W (hS hWS)).lt_or_eq with hWs | hWs
  · have hWs' : W.slot ≤ k := Nat.lt_succ_iff.mp hWs
    have hC's : C'.slot ≤ k := (slot_le_of_anc hBound hC'W).trans hWs'
    exact ⟨toVT B' W hB hBs hWS hWv hWs' (hBC'a.trans hC'W),
      Or.inr ⟨C', toVT C' W hC' hC's hWS hWv hWs' hC'W, hBC'⟩⟩
  · obtain rfl : W = Q := hUnique W (hS hWS) hWs
    obtain rfl : C = C' := child_eq_of_common hRoot hBound hB hBC hBC' hCQ hC'W
    exact absurd (child_binding_unique' hBC' hBC) hσ

/-- The recorded domain of a walk input lies in a walk domain over a subset of its frame. -/
theorem domain_of_walkInput {sp : Goldilocks.AC.ACParams} {q : Tally sp.n} {A : State sp.n}
    {proposer : Bool} (hA : WalkInput sp q proposer A) {a : Node} {d : Node → Prop}
    (hq : q.walkDomain = some (a, d)) {x : Node} (hx : d x) :
    ∃ S ⊆ q.frame.tree, AC.domain sp A q.frame S x := by
  have h1 : (AC.walk sp A q.frame q.time proposer).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) := by rw [show _ = _ from hA]; exact hq
  simp only [AC.walk, List.head?_cons, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  rcases hx.1 with ⟨hdom, -⟩ | ⟨-, -, -, hdom⟩
  · refine ⟨_, ?_, hdom⟩
    split
    · exact subset_rfl
    · exact fun B hB => hB.1
  · exact ⟨_, subset_rfl, hdom⟩

/-- The proposer's recorded domain contains its unrestricted walk domain. -/
theorem dp_of_domain {sp : Goldilocks.AC.ACParams} {p : Tally sp.n} {P : State sp.n}
    (hP : WalkInput sp p true P) {a : Node} {d : Node → Prop}
    (hp : p.walkDomain = some (a, d)) {x : Node}
    (hx : AC.domain sp P p.frame p.frame.tree x) : d x := by
  have h1 : (AC.walk sp P p.frame p.time true).1.tallies.head?.bind Tally.walkDomain =
      some (a, d) := by rw [show _ = _ from hP]; exact hp
  simp only [AC.walk, List.head?_cons, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  exact ⟨Or.inl ⟨by simpa using hx, by simp⟩, by simp⟩

/-- The binding edge's child on the proposal's line is an ancestor of the proposal. -/
private theorem anc_of_line {n : Nat} {Φ : Frame n}
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {C Q : Beacon n} (hC : C ∈ Φ.tree)
    (hQ : Q ∈ Φ.tree) (h : Extends Φ ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩) : Φ.Anc C Q := by
  obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hRoot hC h
  obtain rfl : D = Q := hRoot hD hQ hDr
  exact hCD

/-- **`hSplitE`**: at a FULL binding edge on the proposal's line, a rival EMPTY node of the cast
domain is in the proposer domain. -/
theorem splitE_of_frames {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n} {P A : State sp.n}
    (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .full →
      Extends q.frame ap ⟨B.root, .full⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .empty⟩ → dp ⟨B.root, .empty⟩ := by
  intro B C hB hC hBC _ hCQ hd
  obtain ⟨S, hS, B', hB', hr, hst⟩ := domain_of_walkInput hA hq hd
  rcases hst with hpend | ⟨-, hrest⟩
  · cases hpend
  have hBs : B.slot ≤ k := Nat.lt_succ_iff.mp (hBC.2.1.trans_le (hSlots C hC))
  obtain ⟨hvt, hcase⟩ := rivalViable_of_cast hRoot hCastBound hTree hViable hRooted hS hSlots
    hUnique hB hBs hBC (anc_of_line hRoot hC hQ hCQ) (fun h => by cases h) ⟨B', hB', hr, hrest⟩
  exact dp_of_domain hP hp ⟨B, hvt, rfl, Or.inr ⟨(fun h => by cases h), hcase⟩⟩

/-- **`hSplitF`, from the proposer's readiness**: at an EMPTY binding edge on the proposal's
line, a rival FULL node of the cast domain is in the proposer domain when the proposer holds a
sampled envelope binding `B`. -/
theorem splitF_of_frames {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n} {P A : State sp.n}
    (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hReadyP : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      ReadyPayload B P.holds P.sampled id) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → dp ⟨B.root, .full⟩ := by
  intro B C hB hC hBC _ hCQ hd
  obtain ⟨S, hS, B', hB', hr, hst⟩ := domain_of_walkInput hA hq hd
  rcases hst with hpend | ⟨-, hrest⟩
  · cases hpend
  have hBs : B.slot ≤ k := Nat.lt_succ_iff.mp (hBC.2.1.trans_le (hSlots C hC))
  obtain ⟨hvt, hcase⟩ := rivalViable_of_cast hRoot hCastBound hTree hViable hRooted hS hSlots
    hUnique hB hBs hBC (anc_of_line hRoot hC hQ hCQ) (fun h => by cases h) ⟨B', hB', hr, hrest⟩
  exact dp_of_domain hP hp
    ⟨B, hvt, rfl, Or.inr ⟨(fun _ => hReadyP B C hB hC hBC hCQ hd), hcase⟩⟩

/-- **`splitF_of_frames` under a gate.** For any gate `G` on rival beacons (such as the
direct-majority or older-FULL premise of the replay), the proposer's readiness of `B` is needed
only for rivals that pass `G`, and then a cast-domain FULL rival is a proposer-domain one. -/
theorem splitF_of_frames_gated {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q) (G : Beacon sp.n → Prop)
    (hReadyP : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ → G B →
      ReadyPayload B P.holds P.sampled id) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → G B → dp ⟨B.root, .full⟩ := by
  intro B C hB hC hBC _ hCQ hd hG
  obtain ⟨S, hS, B', hB', hr, hst⟩ := domain_of_walkInput hA hq hd
  rcases hst with hpend | ⟨-, hrest⟩
  · cases hpend
  have hBs : B.slot ≤ k := Nat.lt_succ_iff.mp (hBC.2.1.trans_le (hSlots C hC))
  obtain ⟨hvt, hcase⟩ := rivalViable_of_cast hRoot hCastBound hTree hViable hRooted hS hSlots
    hUnique hB hBs hBC (anc_of_line hRoot hC hQ hCQ) (fun h => by cases h) ⟨B', hB', hr, hrest⟩
  exact dp_of_domain hP hp
    ⟨B, hvt, rfl, Or.inr ⟨(fun _ => hReadyP B C hB hC hBC hCQ hd hG), hcase⟩⟩

/-- **A FULL rival through a FULL child is ready at the proposer.** At a binding edge `B → C`
(EMPTY) on `Q`'s line, a cast-domain FULL rival `⟨B, FULL⟩` with `B` not a viable head has a FULL
child `C'` of `B` in the cast frame. `C'` is not `Q` (which descends from `B` through the EMPTY
child), so its slot is at most `k`, and `C'` and `B` are in the proposer's frame (`hTree`). Given
that the proposer is ready for every beacon with a FULL child in its frame (`hChildReady`, the
admission rule of a FULL-binding header), the rival is in the proposer's domain. Any slot of `B`
at most `k`. -/
theorem splitF_of_full_child {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hChildReady : ∀ B C', B ∈ p.frame.tree → C' ∈ p.frame.tree → ChildBinds B C' .full →
      ReadyPayload B P.holds P.sampled id) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B ∉ q.frame.viableHeads → dp ⟨B.root, .full⟩ := by
  refine splitF_of_frames_gated hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots
    hUnique (fun B => B ∉ q.frame.viableHeads) fun B C hB hC hBC hCQ hd hnh => ?_
  obtain ⟨S, hS, B', ⟨hB'S, -, -⟩, hr, hst⟩ := domain_of_walkInput hA hq hd
  have hBB : B = B' := (hRoot (hS hB'S) hB hr).symm
  subst hBB
  rcases hst with hpend | ⟨-, hrest⟩
  · cases hpend
  rcases hrest with hh | ⟨C', ⟨hC'S, -, -⟩, hBC'⟩
  · exact absurd hh hnh
  have hC' : C' ∈ q.frame.tree := hS hC'S
  have hC's : C'.slot ≤ k := by
    rcases Nat.lt_or_ge C'.slot (k + 1) with h | h
    · omega
    · obtain rfl : C' = Q := hUnique C' hC' (le_antisymm (hSlots C' hC') h)
      have hcq := anc_of_line hRoot hC hQ hCQ
      obtain rfl : C = C' := child_eq_of_common hRoot hCastBound hB hBC hBC' hcq .refl
      have h1 := hBC.2.2
      have h2 := hBC'.2.2
      simp only at h1 h2
      rw [h1] at h2
      cases h2
  have hBs : B.slot ≤ k := (Nat.lt_of_lt_of_le hBC'.2.1 hC's).le
  have hBp : B ∈ p.frame.tree := (hTree.ge ⟨hB, hBs⟩).1
  have hC'p : C' ∈ p.frame.tree := (hTree.ge ⟨hC', hC's⟩).1
  exact hChildReady B C' hBp hC'p hBC'

/-- **The older rival-FULL edge, modulo the viable-head case.** `splitF_of_full_child` when `B` is
not a viable head of the cast frame; the named premise `hHead` (guarded by the edge hypotheses
and the gate `G`, such as `OlderFullWins`) when it is. -/
theorem splitF_older_of_head {sp : Goldilocks.AC.ACParams} {p q : Tally sp.n}
    {P A : State sp.n} (hP : WalkInput sp p true P) (hA : WalkInput sp q false A)
    {ap aq : Node} {dp dq : Node → Prop} (hp : p.walkDomain = some (ap, dp))
    (hq : q.walkDomain = some (aq, dq)) {k : Nat} {Q : Beacon sp.n} (hQ : Q ∈ q.frame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    (hCastBound : BoundTree q.frame.tree)
    (hRooted : ∀ X ∈ p.frame.tree, p.frame.Anc p.frame.F X)
    (hTree : {X ∈ p.frame.tree | X.slot ≤ k} = {X ∈ q.frame.tree | X.slot ≤ k})
    (hViable : ∀ X ∈ q.frame.tree, X.slot ≤ k → (X ∈ q.frame.viableHeads ↔ X ∈ p.frame.viableHeads))
    (hSlots : ∀ X ∈ q.frame.tree, X.slot ≤ k + 1)
    (hUnique : ∀ X ∈ q.frame.tree, X.slot = k + 1 → X = Q)
    (hChildReady : ∀ B C', B ∈ p.frame.tree → C' ∈ p.frame.tree → ChildBinds B C' .full →
      ReadyPayload B P.holds P.sampled id) (G : Beacon sp.n → Prop)
    (hHead : ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → B ∈ q.frame.viableHeads →
      ChildBinds B C .empty → Extends q.frame ap ⟨B.root, .empty⟩ →
      Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ → dq ⟨B.root, .full⟩ →
      B.slot < k → G B → dp ⟨B.root, .full⟩) :
    ∀ B C, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C .empty →
      Extends q.frame ap ⟨B.root, .empty⟩ → Extends q.frame ⟨C.root, .pending⟩ ⟨Q.root, .pending⟩ →
      dq ⟨B.root, .full⟩ → B.slot < k → G B → dp ⟨B.root, .full⟩ := by
  intro B C hB hC hBC hap hCQ hd hBs hG
  by_cases hh : B ∈ q.frame.viableHeads
  · exact hHead B C hB hC hh hBC hap hCQ hd hBs hG
  · exact splitF_of_full_child hP hA hp hq hQ hRoot hCastBound hRooted hTree hViable hSlots
      hUnique hChildReady B C hB hC hBC hap hCQ hd hh

end Consensus.EpbsGoldilocks

end

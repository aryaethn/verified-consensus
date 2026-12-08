module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable

/-! # The recorded cast walk: its anchor below a node, and a node on its path

Tally-local reductions of the two halves of stock's start-prefix pair
(`vote_anchor_below_of_earlier_heads_at`, `proposal_start_prefix_at`) for a cast walk read through
its recorded inputs `WalkInput sp q false A` and `q.walkDomain = some (aq, dq)`:

- `walkInput_anchor`, `walk_head_eq`: the recorded anchor is the anchor after unlocking the walk
  input against the cast views, and the raw (pre-retreat) walk head is `headWalk` from it.
- `walk_anchor_below`: `aq` is below a node `y` above the finalized root when every unexpired
  stored lock of the walk input rooted in the frame is below `y`.
- `walk_through`: a node `x` above `aq` is below the raw walk head when every edge between `aq`
  and `x` is chosen: its status, and its child against every sibling. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The anchor after `unlock` is below `y`** when `y` is above the finalized root and every
unexpired stored lock rooted in the frame is below `y`: `live` and `unlock` move targets down. -/
theorem extends_anchor_unlock_below {V : Declaration sp.n Node} {batch : Nat} {y : Node}
    (hFy : Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hlocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ l.target y) :
    Extends Φ (anchor sp (unlock sp A Φ t V batch) Φ t) y := by
  rcases anchor_cases (sp := sp) (A := unlock sp A Φ t V batch) (Φ := Φ) (t := t) with
    ha | ⟨k, hk, ha⟩
  · rw [ha]; exact hFy
  rw [← ha]
  obtain ⟨k₀, hk₀, -, -, -, -, -, -, hkk₀⟩ := mem_live hk
  obtain ⟨k₁, hk₁, -, -, -, hsame, hmove⟩ := unlock_locks hk₀
  obtain ⟨l, hl, he, hr, -, -, -, -, hk₁l⟩ := mem_live hk₁
  have h₁ : Extends Φ k₁.target y := hk₁l.trans (hlocks l hl he hr)
  have h₀ : Extends Φ k₀.target y := by
    by_cases hs : batch ≤ k₁.slot
    · rw [hsame hs]; exact h₁
    · rcases hmove (by omega) with h | ⟨x, hx, -, hxk, -⟩
      · rw [h]; exact hFy
      · rw [hx]; exact hxk.trans h₁
  exact hkk₀.trans h₀

end AC

variable {sp : Goldilocks.AC.ACParams}

/-- **The recorded walk inputs**: the recorded tally reads the walk views, its anchor is the
anchor after unlocking against them, and the raw walk head is `headWalk` from that anchor. -/
theorem walk_head_eq {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) :
    q.heads = AC.views sp A q.frame q.time false ∧
    aq = AC.anchor sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
      (sp.slot q.time - 1)) q.frame q.time ∧
    (AC.walk sp A q.frame q.time false).2.1 = headWalk q.frame aq (sp.slot q.time) q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false) q.heads dq A.holds id
      q.frame.tree.ncard (AC.beacon sp q.frame aq) aq.status := by
  unfold WalkInput at hA
  have hV : AC.views sp A q.frame q.time false = q.heads :=
    congrArg Tally.heads (List.cons.inj hA).1
  have hD : (AC.walk sp A q.frame q.time false).1.tallies.head?.bind Tally.walkDomain =
      some (aq, dq) := by rw [hA]; exact hq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hD)
  refine ⟨hV.symm, h1.symm, ?_⟩
  subst h1 h2
  rw [← hV]
  rfl

/-- The recorded anchor of a cast walk. -/
theorem walkInput_anchor {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) :
    aq = AC.anchor sp (AC.unlock sp A q.frame q.time (AC.views sp A q.frame q.time false)
      (sp.slot q.time - 1)) q.frame q.time :=
  (walk_head_eq hA hq).2.1

/-- **The recorded cast anchor is below `y`** (the tally-local half of stock's
`vote_anchor_below_of_earlier_heads_at`): `y` is above the finalized root and every unexpired
stored lock of the walk input rooted in the cast frame is below `y`. -/
theorem walk_anchor_below {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq)) {y : Node}
    (hFy : Extends q.frame ⟨q.frame.F.root, .pending⟩ y)
    (hlocks : ∀ l ∈ A.locks, sp.slot q.time ≤ l.expiry →
      (∃ B ∈ q.frame.tree, B.root = l.target.root) → Extends q.frame l.target y) :
    Extends q.frame aq y := by
  rw [walkInput_anchor hA hq]
  exact AC.extends_anchor_unlock_below hFy hlocks

section Through

variable {n : Nat} {Φ : Frame n}

/-- The walk head is above the status the walk takes at its start. -/
theorem headWalk_extends_status (a : Node) (s : Nat) (H V : Declaration n Node)
    (P : Beacon n → PtcCount n) (dom : Node → Prop) (held : Envelope n → Prop) (fuel : Nat)
    (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree) :
    Extends Φ ⟨B.root, if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i⟩
      (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  cases fuel with
  | zero => rw [headWalk]
  | succ k =>
    let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    rw [headWalk]
    change Extends Φ ⟨B.root, status⟩
      (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    · rename_i h
      have hC := h.choose_spec.1
      exact Relation.ReflTransGen.head ⟨B, hB, rfl, Or.inr ⟨rfl, h.choose, hC.1, rfl, hC.2.2.1⟩⟩
        (headWalk_extends a s H V P dom held k _ .pending hC.1)
    · exact .refl

/-- A path into a node of another root passes that node's PENDING split. -/
theorem extends_pending_of_root {y x : Node} (h : Extends Φ y x) (hr : y.root ≠ x.root) :
    Extends Φ y ⟨x.root, .pending⟩ := by
  rcases h.cases_tail with he | ⟨z, hyz, hzx⟩
  · exact (hr (by rw [he])).elim
  have hyx := hyz.tail hzx
  obtain ⟨B, -, hBz, hsplit | ⟨hxp, -⟩⟩ := hzx
  · obtain ⟨hzp, hxr, -⟩ := hsplit
    have hz : z = ⟨x.root, .pending⟩ := by
      obtain ⟨zr, zs⟩ := z
      simp only [Node.mk.injEq]
      exact ⟨hBz.symm.trans hxr.symm, hzp⟩
    exact hz ▸ hyz
  · have hx : (⟨x.root, .pending⟩ : Node) = x := by
      obtain ⟨xr, xs⟩ := x
      change xs = .pending at hxp
      rw [hxp]
    rw [hx]
    exact hyx

/-- At `x`'s own beacon the walk head is above `x` when the walk chooses `x`'s status there. -/
private theorem headWalk_here {a : Node} {s : Nat} {H V : Declaration n Node}
    {P : Beacon n → PtcCount n} {dom : Node → Prop} {held : Envelope n → Prop}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {x : Node} {b : Beacon n} (hb : b ∈ Φ.tree) (hxb : x.root = b.root)
    (hHere : x.status ≠ .pending → chooseStatus Φ a s b H (P b) dom held id V = x.status)
    (fuel : Nat) (i : Status) (hpath : Extends Φ ⟨b.root, i⟩ x) :
    Extends Φ x (headWalk Φ a s H P V dom held id fuel b i) := by
  obtain ⟨xr, xs⟩ := x
  change xr = b.root at hxb
  subst hxb
  by_cases hxi : xs = i
  · subst hxi
    exact headWalk_extends a s H V P dom held fuel b xs hb
  by_cases hxs : xs = .pending
  · subst hxs
    have hi : i ≠ .pending := fun h => hxi h.symm
    have h2 : Extends Φ ⟨b.root, .pending⟩ ⟨b.root, i⟩ :=
      .single ⟨b, hb, rfl, Or.inl ⟨rfl, rfl, hi⟩⟩
    have := extends_antisymm hTree hRoot hpath h2
    simp only [Node.mk.injEq] at this
    exact (hi this.2).elim
  by_cases hi : i = .pending
  · subst hi
    have h := headWalk_extends_status a s H V P dom held fuel b .pending hb
    simp only [↓reduceIte, hHere hxs] at h
    exact h
  · exact (hxi (split_exclusive hRoot hb hi hpath .refl hxs).symm).elim

/-- **The walk passes a node whose edges it chooses.** From a start `⟨B, i⟩` above `a₀` and below
`x` (a node of beacon `b`), the walk head is above `x` when every edge `B' → C` between `a₀` and
`x` has its status chosen and its child eligible and strictly ahead of every sibling, and, for a
refined `x`, the walk chooses `x`'s status at `b`. -/
theorem headWalk_through_edges (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {a a₀ : Node} {s : Nat}
    {H V : Declaration n Node} {P : Beacon n → PtcCount n} {dom : Node → Prop}
    {held : Envelope n → Prop} {x : Node} {b : Beacon n} (hb : b ∈ Φ.tree) (hxb : x.root = b.root)
    (hStatus : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a₀ ⟨B.root, st⟩ → Extends Φ ⟨C.root, .pending⟩ x →
        chooseStatus Φ a s B H (P B) dom held id V = st)
    (hChild : ∀ B C st, B ∈ Φ.tree → C ∈ Φ.tree → ChildBinds B C st →
      Extends Φ a₀ ⟨B.root, st⟩ → Extends Φ ⟨C.root, .pending⟩ x →
      (dom ⟨C.root, .pending⟩ ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨
        V.participants.card < 2 * V.score (Extends Φ ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ Φ.tree, ChildBinds B D st → D ≠ C →
        V.score (Extends Φ ⟨D.root, .pending⟩) true < V.score (Extends Φ ⟨C.root, .pending⟩) true)
    (hHere : x.status ≠ .pending → chooseStatus Φ a s b H (P b) dom held id V = x.status)
    (fuel : Nat) (B : Beacon n) (i : Status) (hB : B ∈ Φ.tree)
    (ha₀ : Extends Φ a₀ ⟨B.root, i⟩) (hpath : Extends Φ ⟨B.root, i⟩ x)
    (hfuel : Confirmation.rank Φ ⟨b.root, .pending⟩ ≤ Confirmation.rank Φ ⟨B.root, i⟩ + 2 * fuel) :
    Extends Φ x (headWalk Φ a s H P V dom held id fuel B i) := by
  classical
  induction fuel generalizing B i with
  | zero =>
    by_cases hr : b.root = B.root
    · obtain rfl : b = B := hRoot hb hB hr
      exact headWalk_here hTree hRoot hb hxb hHere 0 i hpath
    · have hp := extends_pending_of_root hpath (by rw [hxb]; exact Ne.symm hr)
      rw [hxb] at hp
      have hne : (⟨B.root, i⟩ : Node) ≠ ⟨b.root, .pending⟩ := fun h => hr (by
        simp only [Node.mk.injEq] at h; exact h.1.symm)
      have := rank_lt_of_extends hTree hRoot hp hne
      omega
  | succ k ih =>
    by_cases hr : b.root = B.root
    · obtain rfl : b = B := hRoot hb hB hr
      exact headWalk_here hTree hRoot hb hxb hHere (k + 1) i hpath
    obtain ⟨st, C, hC, hbind, hist, hCb⟩ :=
      extends_child hRoot hB hpath (by rw [hxb]; exact hr)
    have hBi : Extends Φ ⟨B.root, i⟩ ⟨B.root, st⟩ := by
      rcases hist with hi | hi
      · exact split_extends hB i st (fun h => (h hi).elim)
      · rw [hi]
    have ha₀st := ha₀.trans hBi
    let status := if i = .pending then chooseStatus Φ a s B H (P B) dom held id V else i
    have hst : status = st := by
      rcases hist with hi | hi
      · simp only [status, hi, ↓reduceIte]
        exact hStatus B C st hB hC hbind ha₀st hCb
      · have : i ≠ .pending := by
          intro hp
          rw [← hi, hp] at hbind
          exact hbind.2.2
        exact (ite_eq_right_of_eq_false _ _ (eq_false this)).trans hi
    obtain ⟨⟨hdom, hgate⟩, hmax⟩ := hChild B C st hB hC hbind ha₀st hCb
    let score (C : Beacon n) := V.score (Extends Φ ⟨C.root, .pending⟩) true
    let eligible (C : Beacon n) := C ∈ Φ.tree ∧ dom ⟨C.root, .pending⟩ ∧
      ChildBinds B C status ∧ (B ∉ Φ.viableHeads ∨ C.slot = s ∨ V.participants.card < 2 * score C)
    have hCe : eligible C := ⟨hC, hdom, hst ▸ hbind, hgate⟩
    have hex : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
        (score D = score C ∧ C.root ≤ D.root) := by
      refine ⟨C, hCe, fun D hD => ?_⟩
      by_cases hDC : D = C
      · subst hDC; exact Or.inr ⟨rfl, le_rfl⟩
      · exact Or.inl (hmax D hD.1 (hst ▸ hD.2.2.1) hDC)
    rw [headWalk]
    change Extends Φ _ (if h : ∃ C, eligible C ∧ ∀ D, eligible D → score D < score C ∨
          (score D = score C ∧ C.root ≤ D.root) then
        headWalk Φ a s H P V dom held id k h.choose .pending else ⟨B.root, status⟩)
    split
    swap
    · rename_i hno; exact (hno hex).elim
    rename_i hex
    have hchoose : hex.choose = C := by
      by_contra hne
      have h1 := hmax _ hex.choose_spec.1.1 (hst ▸ hex.choose_spec.1.2.2.1) hne
      rcases hex.choose_spec.2 C hCe with h2 | ⟨h2, -⟩
      · exact (lt_asymm h1 h2)
      · exact (h1.ne h2.symm)
    rw [hchoose]
    have hBC : Extends Φ ⟨B.root, st⟩ ⟨C.root, .pending⟩ :=
      .single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩
    apply ih C .pending hC (ha₀st.trans hBC) hCb
    have hne : (⟨B.root, st⟩ : Node) ≠ ⟨C.root, .pending⟩ := by
      intro h
      simp only [Node.mk.injEq] at h
      rw [h.2] at hbind
      exact hbind.2.2
    have h1 := rank_lt_of_extends hTree hRoot hBC hne
    have h2 : Confirmation.rank Φ ⟨B.root, i⟩ ≤ Confirmation.rank Φ ⟨B.root, st⟩ := by
      by_cases h : (⟨B.root, i⟩ : Node) = ⟨B.root, st⟩
      · rw [h]
      · exact (rank_lt_of_extends hTree hRoot hBi h).le
    have e1 := rank_pending_even (Φ := Φ) b
    have e2 := rank_pending_even (Φ := Φ) C
    omega

/-- **The raw cast walk head is above a node `x` above the recorded anchor** (the tally-local
half of stock's `proposal_start_prefix_at`), when the walk chooses every edge between `aq` and
`x` against the recorded views, PTC counts and domain, and, for a refined `x`, `x`'s status at
its beacon `b`. -/
theorem walk_through {q : Tally sp.n} {A : State sp.n} (hA : WalkInput sp q false A)
    {aq : Node} {dq : Node → Prop} (hq : q.walkDomain = some (aq, dq))
    (hTree : q.frame.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) q.frame.tree)
    {x : Node} {b : Beacon sp.n} (hb : b ∈ q.frame.tree) (hxb : x.root = b.root)
    (hax : Extends q.frame aq x)
    (hStatus : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
        chooseStatus q.frame aq (sp.slot q.time) B q.heads
          (AC.splitCount sp A q.frame (sp.slot q.time) false B) dq A.holds id = st)
    (hChild : ∀ B C st, B ∈ q.frame.tree → C ∈ q.frame.tree → ChildBinds B C st →
      Extends q.frame aq ⟨B.root, st⟩ → Extends q.frame ⟨C.root, .pending⟩ x →
      (dq ⟨C.root, .pending⟩ ∧ (B ∉ q.frame.viableHeads ∨ C.slot = sp.slot q.time ∨
        q.heads.participants.card <
          2 * q.heads.score (Extends q.frame ⟨C.root, .pending⟩) true)) ∧
      ∀ D ∈ q.frame.tree, ChildBinds B D st → D ≠ C →
        q.heads.score (Extends q.frame ⟨D.root, .pending⟩) true <
          q.heads.score (Extends q.frame ⟨C.root, .pending⟩) true)
    (hHere : x.status ≠ .pending → chooseStatus q.frame aq (sp.slot q.time) b q.heads
      (AC.splitCount sp A q.frame (sp.slot q.time) false b) dq A.holds id = x.status) :
    Extends q.frame x (AC.walk sp A q.frame q.time false).2.1 := by
  rw [(walk_head_eq hA hq).2.2]
  have har := root_of_extends_left ⟨b, hb, hxb.symm⟩ hax
  obtain ⟨hB, hBr⟩ := AC.beacon_spec (sp := sp) (Φ := q.frame) har
  have haq : (⟨(AC.beacon sp q.frame aq).root, aq.status⟩ : Node) = aq := by
    rw [hBr]
  refine headWalk_through_edges hTree hRoot hb hxb hStatus hChild hHere _ _ _ hB
    (by rw [haq]) (by rw [haq]; exact hax) ?_
  have hsub : {B ∈ q.frame.tree | Extends q.frame ⟨B.root, .pending⟩ ⟨b.root, .pending⟩} ⊆
      q.frame.tree := fun _ h => h.1
  have := Set.ncard_le_ncard hsub hTree
  unfold Confirmation.rank
  simp only [↓reduceIte]
  omega

end Through

end Consensus.EpbsGoldilocks

end

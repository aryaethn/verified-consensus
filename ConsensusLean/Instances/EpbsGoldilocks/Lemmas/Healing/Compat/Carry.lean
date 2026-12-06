module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Kernel

/-! # Carrying a fast lock into a later honest HEAD ballot (state level)

The beacon-level steps of the carry of a fast lock on `b` into the HEAD ballot of an honest
voter of a later slot, in the voter's frame. They generalise `tryHead_target_extends`
(`Batch/NextComparable`), whose walk step needs two thirds of the seats voting exactly `b`, to
the carry, where half of the committee is above `b` and the walk is driven by explicit status
and child choices:

* `unlock` moves every older lock onto `b`'s line when half of the committee is above `b` or
  equivocates in the unlock view; locks of the batch slot and later stay where `live` puts them,
  so with them on `b`'s line the anchor is on `b`'s line (`unlock_anchor_comparable`). A lock of
  the batch slot itself (the first successor of the lock's slot) is not unlocked: it carries
  through `live`.
* A walk from an anchor on `b`'s line, under a cover of an older `b` (signers each equivocating
  or voting at or above `b`, outnumbering the participants outside the cover or equivocating),
  ends at or above `b` (`headWalk_cover`, from the base `headWalk_reaches`): every split towards
  `b` is an older split, so no PTC count is read.
* The cast target stays at or above `b` after the readiness retreat, given that every FULL
  ancestor of `b` was sampled before the deadline (`tryHead_target_of_walk`).
* `tryHead_carry` composes the three. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **The anchor after the unlock is on `b`'s line.** Half of the committee is above `b` or
equivocates in the unlock view, and every unexpired stored lock of the batch slot or later with
a root in the frame is on `b`'s line. -/
theorem unlock_anchor_comparable (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {batch : Nat} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ v ∈ V.support, v.signer = k ∧ Extends Φ b v.target))
    (hLocks : ∀ l ∈ A.locks, batch ≤ l.slot → sp.slot t ≤ l.expiry →
      (∃ B ∈ Φ.tree, B.root = l.target.root) → Extends Φ b l.target ∨ Extends Φ l.target b) :
    Extends Φ b (anchor sp (unlock sp A Φ t V batch) Φ t) ∨
      Extends Φ (anchor sp (unlock sp A Φ t V batch) Φ t) b := by
  refine anchor_comparable hFb fun l hl => ?_
  obtain ⟨l₁, hl₁, -, -, -, -, -, -, hx₁⟩ := mem_live hl
  have hc : Extends Φ b l₁.target ∨ Extends Φ l₁.target b := by
    by_cases hs : l₁.slot < batch
    · exact unlock_comparable_of_opposed hRoot hFb H hH hVotes hl₁ hs
    · obtain ⟨l₀, hl₀, hslot, -, -, hkeep, -⟩ := unlock_locks hl₁
      obtain rfl := hkeep (by omega)
      obtain ⟨l₂, hl₂, he, hr, hslot₂, -, -, -, hx₂⟩ := mem_live hl₀
      exact comparable_of_extends hRoot (hLocks l₂ hl₂ (by omega) he hr) hx₂
  exact comparable_of_extends hRoot hc hx₁

/-- The rank of a PENDING node is at most twice the frame size. -/
theorem rank_pending_le (hTree : Φ.tree.Finite) (B : Beacon sp.n) :
    Confirmation.rank Φ ⟨B.root, .pending⟩ ≤ 2 * Φ.tree.ncard := by
  unfold Confirmation.rank
  have := Set.ncard_le_ncard (Set.sep_subset Φ.tree
    fun C => Extends Φ ⟨C.root, .pending⟩ ⟨B.root, .pending⟩) hTree
  simp only [ite_true]
  omega

open Classical in
/-- **Scores under a cover of `b`.** Let every signer of `S` be a participant that either
equivocates in `D` or holds a resolved vote at or above `b`. A node below `b` scores at least
`|S|` (an equivocator counts as a wildcard); a node off `b`'s line scores at most the number of
participants outside `S` or equivocating. -/
theorem score_bounds_cover (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {D : Declaration sp.n Node} {b x : Node} (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ D.participants ∧
      (1 < (D.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ b a.target)) :
    (Extends Φ x b → S.card ≤ D.score (Extends Φ x) true) ∧
      (¬ Extends Φ x b → ¬ Extends Φ b x → D.score (Extends Φ x) true ≤
        (D.participants.filter fun k => k ∉ S ∨
          1 < (D.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card) := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  constructor
  · intro hxb
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hp, he | ⟨a, ha, hka, hs, hb⟩⟩ := hS k hk
    · refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    · refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      dsimp only
      split
      · rfl
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hka⟩, hs, hxb.trans hb⟩
  · intro hxb hbx
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    dsimp only at hk
    split at hk
    · exact Or.inr ‹_›
    rename_i hne
    obtain ⟨v, hv, -, hxv⟩ := hk
    refine Or.inl fun hkS => ?_
    obtain ⟨-, he | ⟨a, ha, hka, -, hb⟩⟩ := hS k hkS
    · exact hne he
    have hva : v = a := Finset.card_le_one.mp (not_lt.mp hne) v hv a
      (Finset.mem_filter.mpr ⟨ha, hka⟩)
    subst hva
    exact (incomparable_of_extends hRoot ⟨hbx, hxb⟩ hb).1 hxv

open Classical in
/-- **A walk under a cover of an older `b` reaches `b`.** Every signer of `S` equivocates in the
walk's vote view or holds a resolved vote there at or above `b`'s PENDING node, fewer
participants are outside `S` or equivocating than `S` has members, every node on `b`'s line is
in the walk domain, and `b` is older than the walk's slot, so every split towards `b` is an older
split (no PTC count is read). This is `headWalk_majority` with a cover of `b`, stock's
`isBest_of_cover` (Goldilocks/Lemmas/Growing/AC/Optimistic.lean), instead of two thirds of the
seats voting exactly `b`. -/
theorem headWalk_cover (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {a : Node} {s : Nat}
    {H V : Declaration sp.n Node} {P : Beacon sp.n → PtcCount sp.n} {dom : Node → Prop}
    {held : Envelope sp.n → Prop} {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < s)
    (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ V.held, a.signer = k ∧ a ∈ V.support ∧ Extends Φ ⟨b.root, .pending⟩ a.target))
    (hCount : (V.participants.filter fun k => k ∉ S ∨
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card < S.card)
    (hDom : ∀ x, Extends Φ x ⟨b.root, .pending⟩ → dom x)
    {B : Beacon sp.n} {i : Status} (hB : B ∈ Φ.tree)
    (hpath : Extends Φ ⟨B.root, i⟩ ⟨b.root, .pending⟩) :
    Extends Φ ⟨b.root, .pending⟩ (headWalk Φ a s H P V dom held id Φ.tree.ncard B i) := by
  classical
  have hpart : V.participants.card < 2 * S.card := by
    have hsub : V.participants ⊆ (V.participants.filter fun k => k ∉ S ∨
        1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card) ∪ S := by
      intro k hk
      by_cases hkS : k ∈ S
      · exact Finset.mem_union_right _ hkS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, Or.inl hkS⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have up {x : Node} (hx : Extends Φ x ⟨b.root, .pending⟩) :
      S.card ≤ V.score (Extends Φ x) true :=
    (score_bounds_cover hRoot S hS).1 hx
  have down {x : Node} (hx : ¬ Extends Φ x ⟨b.root, .pending⟩)
      (hx' : ¬ Extends Φ ⟨b.root, .pending⟩ x) :
      V.score (Extends Φ x) true < S.card :=
    lt_of_le_of_lt ((score_bounds_cover hRoot S hS).2 hx hx') hCount
  -- a node of a beacon strictly older than `b` is not above `b`
  have below {X : Beacon sp.n} (hX : X ∈ Φ.tree) (hXb : X.slot < b.slot) (u : Status) :
      ¬ Extends Φ ⟨b.root, .pending⟩ ⟨X.root, u⟩ := fun h => by
    obtain ⟨Y, hY, hYr, hle⟩ := slot_le_of_extends hRoot h hb rfl
    obtain rfl := hRoot hY hX hYr
    omega
  refine headWalk_reaches hTree hRoot hb ?_ ?_ _ B i hB hpath ?_
  · intro B C st hB hC hbind hCb
    have hCslot : C.slot ≤ b.slot := by
      obtain ⟨X, hX, hXr, hle⟩ := slot_le_of_extends hRoot hCb hC rfl
      obtain rfl := hRoot hX hb hXr
      exact hle
    have hBs : B.slot + 1 < s := by have := hbind.2.1; omega
    have hBb : B.slot < b.slot := by have := hbind.2.1; omega
    have hst : st ≠ .pending := fun h => by rw [h] at hbind; exact hbind.2.2
    have hline : Extends Φ ⟨B.root, st⟩ ⟨b.root, .pending⟩ :=
      (Relation.ReflTransGen.single ⟨B, hB, rfl, Or.inr ⟨rfl, C, hC, rfl, hbind⟩⟩).trans hCb
    have hoff {u : Status} (hu : u ≠ .pending) (hne : u ≠ st) :
        ¬ Extends Φ ⟨B.root, u⟩ ⟨b.root, .pending⟩ :=
      fun h => hne (split_exclusive hRoot hB hu h hline hst)
    unfold chooseStatus
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    unfold ForkChoice.olderStatus
    dsimp only
    cases st with
    | pending => exact (hst rfl).elim
    | full =>
      have hf := up hline
      have he := down (hoff (u := .empty) (by decide) (by decide)) (below hB hBb _)
      rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨⟨hDom _ hline, Or.inr (by omega)⟩, Or.inr (by omega)⟩)]
    | empty =>
      have he := up hline
      have hf := down (hoff (u := .full) (by decide) (by decide)) (below hB hBb _)
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_),
        ite_eq_left_of_eq_true _ _ (eq_true (hDom _ hline))]
      rintro ⟨-, h | h⟩
      · exact h (hDom _ hline)
      · omega
  · intro B C st hB hC hbind hCb
    have hs := up hCb
    refine ⟨⟨hDom _ hCb, Or.inr (Or.inr (by omega))⟩, fun D hD hbD hDC => ?_⟩
    have hDoff : ¬ Extends Φ ⟨D.root, .pending⟩ ⟨b.root, .pending⟩ :=
      fun h => hDC (child_unique hRoot hB hD hC hbD hbind h hCb)
    have hDoff' : ¬ Extends Φ ⟨b.root, .pending⟩ ⟨D.root, .pending⟩ :=
      fun h => hDC (child_unique hRoot hB hD hC hbD hbind .refl (hCb.trans h))
    have := down hDoff hDoff'
    omega
  · have := rank_pending_le hTree (sp := sp) b
    omega

/-- **The cast target is at or above `b`.** The voter's walk head is at or above `b`, and every
FULL ancestor of `b` was sampled before the deadline, so the readiness retreat stops at or
above `b`. -/
theorem tryHead_target_of_walk (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (hH : Extends Φ ⟨b.root, .pending⟩ (walk sp A Φ t false).2.1)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target := by
  classical
  unfold tryHead
  dsimp only
  split
  · intro e he; exact (List.not_mem_nil he).elim
  generalize walk sp A Φ t false = w at hH ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hH ⊢
  split
  · intro e he; exact (List.not_mem_nil he).elim
  split
  · intro e he; exact (List.not_mem_nil he).elim
  intro e he a ha
  obtain rfl := List.mem_singleton.mp he
  cases ha
  dsimp only
  have hx := retreat_extends hTree hRoot hF (ready := fun x => ∀ C ∈ Φ.tree,
    Extends Φ ⟨C.root, .full⟩ x → ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
      (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id) hFb hH hReady
  exact extends_relabel hRoot ⟨b, hb, rfl⟩ (fun _ _ => by simp)
    (hx.trans (extends_present (root_of_extends ⟨b, hb, rfl⟩ hx) _)) fun h => h.1

/-- **The carry at the cast from the anchor (state level).** In the voter's frame at a cast of
slot `sp.slot t`, with the anchor after the unlock on the line of an older beacon `b` of the
finalized line, a cover `S` of `b` in the voter's merged view of slot `sp.slot t - 1` driving the
walk, the walk domain containing `b`'s line and every FULL ancestor of `b` sampled before the
deadline, every HEAD ballot the voter emits is at or above `b`. -/
theorem tryHead_carry_of_anchor (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ (views sp A Φ t false).participants ∧
      (1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧ a ∈ (views sp A Φ t false).support ∧
          Extends Φ ⟨b.root, .pending⟩ a.target))
    (hCount : ((views sp A Φ t false).participants.filter fun k => k ∉ S ∨
      1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card <
        S.card)
    (hAnchor : Extends Φ ⟨b.root, .pending⟩
        (anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t) ∨
      Extends Φ (anchor sp (unlock sp A Φ t (views sp A Φ t false) (sp.slot t - 1)) Φ t)
        ⟨b.root, .pending⟩)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target := by
  classical
  have hH : Extends Φ ⟨b.root, .pending⟩ (walk sp A Φ t false).2.1 := by
    unfold walk at hWalk ⊢
    dsimp only at hWalk hAnchor ⊢
    have hDom' := hWalk _ _ rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hDom' ⊢
    have hDom := fun x (hx : Extends Φ x ⟨b.root, .pending⟩) =>
      hDom' x (hAnch x (root_of_extends_left ⟨b, hb, rfl⟩ hx)) hx
    have hroot := anchor_root (sp := sp) (A := unlock sp A Φ t (views sp A Φ t false)
      (sp.slot t - 1)) (t := t) hF
    generalize anchor sp (unlock sp A Φ t _ _) Φ t = a at hAnchor hroot ⊢
    obtain ⟨hB, hBr⟩ := beacon_spec (sp := sp) hroot
    have ha : (⟨(beacon sp Φ a).root, a.status⟩ : Node) = a := by rw [hBr]
    rcases hAnchor with h | h
    · refine h.trans ?_
      nth_rewrite 1 [← ha]
      exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB
    · rw [← ha] at h
      exact headWalk_cover hTree hRoot hb hbs S hS hCount hDom hB h
  exact tryHead_target_of_walk hTree hRoot hF hb hFb hH hReady self


/-- **The carry at the cast (state level).** In the voter's frame at a cast of slot `sp.slot t`,
let `b` be an older beacon on the finalized line, and let `S` be a cover of `b` in the voter's
merged view of slot `sp.slot t - 1`: at least half of the committee, each an equivocator or
holding a resolved vote at or above `b`, outnumbering the participants outside `S` or
equivocating. If every unexpired lock of the batch slot or later is on `b`'s line, the walk
domain recorded for the cast contains `b`'s line, and every FULL ancestor of `b` was sampled
before the deadline, then every HEAD ballot the voter emits is at or above `b`.

The cover does both jobs: it moves every older lock onto `b`'s line at the unlock, and it drives
every split and descent of the walk towards `b`. Its three run-level sources are stock's: the
honest seats of the batch committee (next transfer, `next_transfer_from`), an optimistic lock's
three-quarter quorum (`optimistic_transfer_stored`) and a regular lock's counted supporters
(`first_transfer_stored`). -/
theorem tryHead_carry (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (S : Finset (Fin sp.n)) (hc : sp.committeeSize ≤ 2 * S.card)
    (hS : ∀ k ∈ S, k ∈ (views sp A Φ t false).participants ∧
      (1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧ a ∈ (views sp A Φ t false).support ∧
          Extends Φ ⟨b.root, .pending⟩ a.target))
    (hCount : ((views sp A Φ t false).participants.filter fun k => k ∉ S ∨
      1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card <
        S.card)
    (hLocks : ∀ l ∈ A.locks, sp.slot t - 1 ≤ l.slot → sp.slot t ≤ l.expiry →
      (∃ B ∈ Φ.tree, B.root = l.target.root) →
        Extends Φ ⟨b.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨b.root, .pending⟩)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target :=
  tryHead_carry_of_anchor hTree hRoot hF hb hbs hFb S hS hCount
    (unlock_anchor_comparable (A := A) (t := t) hRoot hFb S hc
      (fun k hk => (hS k hk).imp_right fun h => h.imp_right fun ⟨a, _, hka, hs, hab⟩ =>
        ⟨a, hs, hka, hab⟩) hLocks) hWalk hAnch hReady self

/-- **The anchor after the unlock is on `b`'s line when every lock is.** An unlocked lock's target
is the frame's root or a rooted ancestor of a live target (`unlock_locks`), and a live target is
an ancestor of a stored lock's target (`mem_live`), so comparability with `b` passes to it. No
committee bound is needed (the Sleepy carry: stock's `hlocks` over every live lock,
Goldilocks/Lemmas/Growing/Sleepy/Node/Transfer.lean). -/
theorem unlock_anchor_comparable_all (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {batch : Nat} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b)
    (hLocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ b l.target ∨ Extends Φ l.target b) :
    Extends Φ b (anchor sp (unlock sp A Φ t V batch) Φ t) ∨
      Extends Φ (anchor sp (unlock sp A Φ t V batch) Φ t) b := by
  refine anchor_comparable hFb fun l hl => ?_
  obtain ⟨l₁, hl₁, -, -, -, -, -, -, hx₁⟩ := mem_live hl
  obtain ⟨l₀, hl₀, -, -, -, hkeep, hmove⟩ := unlock_locks hl₁
  obtain ⟨l₂, hl₂, he, hr, -, -, -, -, hx₂⟩ := mem_live hl₀
  have h₀ := comparable_of_extends hRoot (hLocks l₂ hl₂ he hr) hx₂
  have h₁ : Extends Φ b l₁.target ∨ Extends Φ l₁.target b := by
    by_cases hs : batch ≤ l₀.slot
    · rw [hkeep hs]; exact h₀
    · rcases hmove (by omega) with h | ⟨x, hxe, -, hxl, -⟩
      · rw [h]; exact Or.inr hFb
      · rw [hxe]; exact comparable_of_extends hRoot h₀ hxl
  exact comparable_of_extends hRoot h₁ hx₁

/-- **The carry at the cast with every lock on `b`'s line (state level)**: `tryHead_carry` with
the committee bound replaced by every unexpired, rooted lock on `b`'s line
(`unlock_anchor_comparable_all`). -/
theorem tryHead_carry_all (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {b : Beacon sp.n} (hb : b ∈ Φ.tree) (hbs : b.slot < sp.slot t)
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ ⟨b.root, .pending⟩)
    (S : Finset (Fin sp.n))
    (hS : ∀ k ∈ S, k ∈ (views sp A Φ t false).participants ∧
      (1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ a ∈ (views sp A Φ t false).held, a.signer = k ∧ a ∈ (views sp A Φ t false).support ∧
          Extends Φ ⟨b.root, .pending⟩ a.target))
    (hCount : ((views sp A Φ t false).participants.filter fun k => k ∉ S ∨
      1 < ((views sp A Φ t false).held.filter fun (v : HeadVote sp.n) => v.signer = k).card).card <
        S.card)
    (hLocks : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ ⟨b.root, .pending⟩ l.target ∨ Extends Φ l.target ⟨b.root, .pending⟩)
    (hWalk : ∀ a d, (walk sp A Φ t false).1.tallies.head?.bind Tally.walkDomain = some (a, d) →
      ∀ x, Extends Φ ⟨Φ.F.root, .pending⟩ x → Extends Φ x ⟨b.root, .pending⟩ → d x)
    (hAnch : ∀ y : Node, (∃ B ∈ Φ.tree, B.root = y.root) → Extends Φ ⟨Φ.F.root, .pending⟩ y)
    (hReady : ∀ C ∈ Φ.tree, Extends Φ ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A Φ t self).2, ∀ a, e.msg = .head a →
      Extends Φ ⟨b.root, .pending⟩ a.target :=
  tryHead_carry_of_anchor hTree hRoot hF hb hbs hFb S hS hCount
    (unlock_anchor_comparable_all hRoot hFb hLocks) hWalk hAnch hReady self

end Consensus.EpbsGoldilocks.AC

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Kernel of post-reset fast-lock compatibility

State-level steps of the cross-node fast-lock argument, in one frame. A fast lock is written
either by the optimistic step (three quarters of the committee among the actual signers) or
by the regular step (half of the committee as non-equivocating resolved supporters, below a
strict majority of the participants).

* Two such signer sets of one slot meet: two three-quarter sets in an honest signer
  (`quorums_share_honest`), a three-quarter set and a half set in some signer
  (`quorum_meets_half`), two strict majorities of mutually held participants in some signer
  (`majorities_meet`). A common signer whose counted ballot is the same on both sides makes the
  two targets comparable (`comparable_of_common`).
* Across slots, `unlock` moves every older lock onto the line of a target that half of the
  committee supports or opposes by equivocation (`unlock_comparable_of_opposed`). The hypothesis
  that the counted ballots are in the reader's *resolved* support is where an optimistic lock's
  `actual` count, which reads held ballots, must meet the unlock count, which reads resolved
  ones.
* A fast lock whose honest counted ballots all extend `x` is comparable with `x`
  (`comparable_of_honest_ballots`). -/

public section

namespace Consensus.EpbsGoldilocks.Compat

variable {n : Nat}

/-- **Two three-quarter quorums of one committee share an honest signer** when strictly fewer
than half of the committee's seats are faulty. -/
theorem quorums_share_honest {K S T F : Finset (Fin n)} {c : Nat} (hS : S ⊆ K) (hT : T ⊆ K)
    (hK : K.card ≤ c) (h3S : 3 * c ≤ 4 * S.card) (h3T : 3 * c ≤ 4 * T.card)
    (hF : 2 * (K ∩ F).card < c) : ∃ k ∈ S, k ∈ T ∧ k ∉ F := by
  classical
  by_contra h
  push Not at h
  have hsub : S ∩ T ⊆ K ∩ F := fun k hk => by
    obtain ⟨hkS, hkT⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_inter.mpr ⟨hS hkS, h k hkS hkT⟩
  have hu : (S ∪ T).card ≤ c := (Finset.card_le_card (Finset.union_subset hS hT)).trans hK
  have hi := Finset.card_le_card hsub
  have he := Finset.card_union_add_card_inter S T
  omega

/-- **A half quorum contains an honest signer** when strictly fewer than half of the
committee's seats are faulty. -/
theorem half_quorum_honest {K S F : Finset (Fin n)} {c : Nat} (hS : S ⊆ K)
    (hc : c ≤ 2 * S.card) (hF : 2 * (K ∩ F).card < c) : ∃ k ∈ S, k ∉ F := by
  classical
  by_contra h
  push Not at h
  have := Finset.card_le_card (fun k hk => Finset.mem_inter.mpr ⟨hS hk, h k hk⟩ :
    S ⊆ K ∩ F)
  omega

/-- **A three-quarter quorum meets a half quorum** of the same nonempty committee. -/
theorem quorum_meets_half {K S T : Finset (Fin n)} {c : Nat} (hS : S ⊆ K) (hT : T ⊆ K)
    (hK : K.card ≤ c) (hc : 0 < c) (h3S : 3 * c ≤ 4 * S.card) (h2T : c ≤ 2 * T.card) :
    ∃ k ∈ S, k ∈ T := by
  classical
  by_contra h
  push Not at h
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun a hkS hkT => h a hkS hkT
  have hu := (Finset.card_le_card (Finset.union_subset hS hT)).trans hK
  rw [Finset.card_union_of_disjoint hd] at hu
  omega

/-- **Two strict majorities meet** when each side's participants include the other side's
counted signers. -/
theorem majorities_meet {S T P Q : Finset (Fin n)} (hSP : S ⊆ P) (hTP : T ⊆ P)
    (hSQ : S ⊆ Q) (hTQ : T ⊆ Q) (hP : P.card < 2 * S.card) (hQ : Q.card < 2 * T.card) :
    ∃ k ∈ S, k ∈ T := by
  classical
  by_contra h
  push Not at h
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun a hkS hkT => h a hkS hkT
  have hp := Finset.card_le_card (Finset.union_subset hSP hTP)
  have hq := Finset.card_le_card (Finset.union_subset hSQ hTQ)
  rw [Finset.card_union_of_disjoint hd] at hp hq
  omega

variable {Φ : Frame n}

/-- **A common counted ballot makes two targets comparable.** -/
theorem comparable_of_common (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {x y : Node} {b : HeadVote n} (hx : Extends Φ x b.target) (hy : Extends Φ y b.target) :
    Extends Φ x y ∨ Extends Φ y x :=
  extends_total hRoot hx hy

open Classical in
/-- Every actual signer of `x` has a held ballot extending `x` whose root is in the frame. -/
theorem mem_actual {V : Declaration n Node} {x : Node} {k : Fin n}
    (hk : k ∈ Confirmation.actual Φ V x) :
    ∃ b ∈ V.held, b.signer = k ∧ Extends Φ x b.target ∧ ∃ B ∈ Φ.tree, B.root = b.target.root := by
  unfold Confirmation.actual at hk
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hb, hx, hr⟩ := Finset.mem_filter.mp hb
  exact ⟨b, hb, rfl, hx, hr⟩

/-- **The direct supporters behind a score.** A score of at least `m` (without wildcard) names
`m` participants, each with exactly one held ballot, resolved and positive. -/
theorem exists_score_set {D : Declaration n Node} {P : Node → Prop} :
    ∃ T : Finset (Fin n), T.card = D.score P ∧ T ⊆ D.participants ∧
      ∀ k ∈ T, ∃ b ∈ D.held, b.signer = k ∧ b ∈ D.support ∧ P b.target ∧
        ∀ b' ∈ D.held, b'.signer = k → b' = b := by
  classical
  refine ⟨D.participants.filter fun i =>
      let own := D.held.filter fun v => v.signer = i
      if 1 < own.card then false = true else ∃ v ∈ own, v ∈ D.support ∧ P v.target,
    by unfold Declaration.score; convert rfl, Finset.filter_subset _ _, fun k hk => ?_⟩
  obtain ⟨-, hk⟩ := Finset.mem_filter.mp hk
  by_cases h : 1 < (D.held.filter fun v => v.signer = k).card
  · simp only [h, ite_true] at hk
    cases hk
  simp only [h, ite_false] at hk
  obtain ⟨b, hb, hs, hp⟩ := hk
  obtain ⟨hbh, rfl⟩ := Finset.mem_filter.mp hb
  refine ⟨b, hbh, rfl, hs, hp, fun b' hb' hk' => ?_⟩
  exact Finset.card_le_one.mp (not_lt.mp h) b' (Finset.mem_filter.mpr ⟨hb', hk'⟩) b hb


/-! ### Same-slot pairs in one frame -/

/-- **Two optimistic counts of one slot select comparable targets.** Both actual signer sets
are three quarters of a committee `K` with strictly fewer than half faulty seats, and an honest
signer holds the same ballot in both views. -/
theorem optimistic_pair_comparable (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {V₁ V₂ : Declaration n Node} {x₁ x₂ : Node} {K F : Finset (Fin n)} {c : Nat}
    (hK : K.card ≤ c) (hF : 2 * (K ∩ F).card < c)
    (h₁ : 3 * c ≤ 4 * (Confirmation.actual Φ V₁ x₁).card)
    (h₂ : 3 * c ≤ 4 * (Confirmation.actual Φ V₂ x₂).card)
    (hK₁ : Confirmation.actual Φ V₁ x₁ ⊆ K) (hK₂ : Confirmation.actual Φ V₂ x₂ ⊆ K)
    (hHonest : ∀ k ∉ F, ∀ b₁ ∈ V₁.held, ∀ b₂ ∈ V₂.held, b₁.signer = k → b₂.signer = k → b₁ = b₂) :
    Extends Φ x₁ x₂ ∨ Extends Φ x₂ x₁ := by
  obtain ⟨k, hk₁, hk₂, hkF⟩ := quorums_share_honest hK₁ hK₂ hK h₁ h₂ hF
  obtain ⟨b₁, hb₁, hs₁, he₁, -⟩ := mem_actual hk₁
  obtain ⟨b₂, hb₂, hs₂, he₂, -⟩ := mem_actual hk₂
  obtain rfl := hHonest k hkF b₁ hb₁ b₂ hb₂ hs₁ hs₂
  exact comparable_of_common hRoot he₁ he₂

/-- **An optimistic count and a regular fast test of one slot select comparable targets.** The
optimistic actual signers are three quarters of `K`; the regular direct supporters of `x₂` are
half of it; every ballot of the optimistic view is held in the regular view. -/
theorem optimistic_regular_comparable (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {V₁ V₂ : Declaration n Node} {x₁ x₂ : Node} {K : Finset (Fin n)} {c : Nat}
    (hK : K.card ≤ c) (hc : 0 < c)
    (h₁ : 3 * c ≤ 4 * (Confirmation.actual Φ V₁ x₁).card) (h₂ : c ≤ 2 * V₂.score (Extends Φ x₂))
    (hK₁ : Confirmation.actual Φ V₁ x₁ ⊆ K) (hK₂ : V₂.participants ⊆ K)
    (hHeld : ∀ b ∈ V₁.held, b ∈ V₂.held) :
    Extends Φ x₁ x₂ ∨ Extends Φ x₂ x₁ := by
  obtain ⟨T, hT, hTP, hTb⟩ := exists_score_set (D := V₂) (P := Extends Φ x₂)
  obtain ⟨k, hk₁, hk₂⟩ := quorum_meets_half hK₁ (hTP.trans hK₂) hK hc h₁ (hT ▸ h₂)
  obtain ⟨b₁, hb₁, hs₁, he₁, -⟩ := mem_actual hk₁
  obtain ⟨b₂, -, -, -, he₂, hu⟩ := hTb k hk₂
  obtain rfl := hu b₁ (hHeld b₁ hb₁) hs₁
  exact comparable_of_common hRoot he₁ he₂

/-- **Two regular confirmations of one slot are comparable.** Each is backed by a strict
majority of its view's participants as direct supporters, and each view holds the other's
resolved ballots. -/
theorem regular_pair_comparable (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {V₁ V₂ : Declaration n Node} {x₁ x₂ : Node}
    (h₁ : V₁.participants.card < 2 * V₁.score (Extends Φ x₁))
    (h₂ : V₂.participants.card < 2 * V₂.score (Extends Φ x₂))
    (h₁₂ : ∀ b ∈ V₁.support, b ∈ V₂.held) (h₂₁ : ∀ b ∈ V₂.support, b ∈ V₁.held) :
    Extends Φ x₁ x₂ ∨ Extends Φ x₂ x₁ := by
  classical
  obtain ⟨S, hS, hSP, hSb⟩ := exists_score_set (D := V₁) (P := Extends Φ x₁)
  obtain ⟨T, hT, hTQ, hTb⟩ := exists_score_set (D := V₂) (P := Extends Φ x₂)
  have cross : ∀ {D D' : Declaration n Node} {P : Node → Prop} {U : Finset (Fin n)},
      (∀ b ∈ D.support, b ∈ D'.held) →
      (∀ k ∈ U, ∃ b ∈ D.held, b.signer = k ∧ b ∈ D.support ∧ P b.target ∧
        ∀ b' ∈ D.held, b'.signer = k → b' = b) → U ⊆ D'.participants := by
    intro D D' P U hDD hU k hk
    obtain ⟨b, -, rfl, hs, -⟩ := hU k hk
    exact Finset.mem_image.mpr ⟨b, hDD b hs, rfl⟩
  obtain ⟨k, hkS, hkT⟩ := majorities_meet hSP (cross h₂₁ hTb) (cross h₁₂ hSb) hTQ
    (hS ▸ h₁) (hT ▸ h₂)
  obtain ⟨b₁, hb₁, hs₁, hsup, he₁, -⟩ := hSb k hkS
  obtain ⟨b₂, -, -, -, he₂, hu⟩ := hTb k hkT
  obtain rfl := hu b₁ (h₁₂ b₁ hsup) hs₁
  exact comparable_of_common hRoot he₁ he₂

/-- **A fast lock carried by honest ballots is comparable with what they extend.** The counted
signers `S` of a fast lock on `y` are half of a committee `K` with strictly fewer than half
faulty seats; each honest one has a ballot above both `y` and `x`. -/
theorem comparable_of_honest_ballots (hRoot : Set.InjOn (fun B : Beacon n => B.root) Φ.tree)
    {K S F : Finset (Fin n)} {c : Nat} {x y : Node} (hS : S ⊆ K) (hc : c ≤ 2 * S.card)
    (hF : 2 * (K ∩ F).card < c)
    (hBallot : ∀ k ∈ S, k ∉ F → ∃ b : HeadVote n, Extends Φ y b.target ∧ Extends Φ x b.target) :
    Extends Φ x y ∨ Extends Φ y x := by
  obtain ⟨k, hk, hkF⟩ := half_quorum_honest hS hc hF
  obtain ⟨b, hy, hx⟩ := hBallot k hk hkF
  exact comparable_of_common hRoot hx hy

end Consensus.EpbsGoldilocks.Compat

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **Unlock against a supported or equivocated target.** When signers of at least half the
committee are each an equivocator in the unlock view or have a resolved ballot above `b` there,
every older lock is moved onto `b`'s line. The resolved-support alternative is the step at which
an optimistic lock's held count must be resolved at the reader. -/
theorem unlock_comparable_of_opposed (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    {V : Declaration sp.n Node} {batch : Nat} {b : Node}
    (hFb : Extends Φ ⟨Φ.F.root, .pending⟩ b) (H : Finset (Fin sp.n))
    (hH : sp.committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, k ∈ V.participants ∧
      (1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = k).card ∨
        ∃ v ∈ V.support, v.signer = k ∧ Extends Φ b v.target))
    {l : Lock} (hl : l ∈ (unlock sp A Φ t V batch).locks) (hs : l.slot < batch) :
    Extends Φ b l.target ∨ Extends Φ l.target b := by
  classical
  obtain ⟨l₀, -, hslot, -, -, -, hmove⟩ := unlock_locks hl
  rcases hmove (hslot ▸ hs) with h | ⟨x, hxe, -, -, hcount⟩
  · rw [h]; exact Or.inr hFb
  rw [hxe]
  by_contra hx
  push Not at hx
  have hsub : H ⊆ V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧
        ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x := by
    intro k hk
    obtain ⟨hp, he | ⟨v, hv, rfl, hbv⟩⟩ := hVotes k hk
    · exact Finset.mem_filter.mpr ⟨hp, Or.inl he⟩
    · exact Finset.mem_filter.mpr ⟨hp, Or.inr ⟨v, hv, rfl,
        incomparable_of_extends hRoot ⟨hx.1, hx.2⟩ hbv⟩⟩
  have := Finset.card_le_card hsub
  omega

end AC

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

/-! # Two regular majorities share a counted ballot

The counting core of `no_conflicting_majorities` (X4,
ConsensusLeanTest/EpbsGoldilocks/G4aRejection/G4aPersistence.lean): two views `P` and `Q`, each
of which holds the other's resolved support (relay of the supporters before the other's read),
whose scores for `p` and `q` are strict majorities of their participants, have a counted ballot
in common. A signer counted on both sides has a single held ballot in each view, and its counted
ballot on one side is held on the other, so both count the same ballot. Two disjoint counted sets
would both lie among the participants of each view, so each would exceed the other. -/

public section

namespace Consensus.EpbsGoldilocks

open Classical in
private theorem mem_score_set {n : Nat} {α : Type} {d : Declaration n α} {p : α → Prop}
    {i : Fin n} :
    i ∈ (d.participants.filter fun i =>
      let own := d.held.filter fun v => v.signer = i
      if 1 < own.card then false = true else ∃ v ∈ own, v ∈ d.support ∧ p v.target) ↔
    i ∈ d.participants ∧ (d.held.filter fun v => v.signer = i).card ≤ 1 ∧
      ∃ v ∈ d.held, v.signer = i ∧ v ∈ d.support ∧ p v.target := by
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨v, hv, hs, hp⟩ := h
      obtain ⟨hv, hvi⟩ := Finset.mem_filter.mp hv
      exact ⟨hi, by omega, v, hv, hvi, hs, hp⟩
  · rintro ⟨hi, hc, v, hv, hvi, hs, hp⟩
    refine ⟨hi, ?_⟩
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvi⟩, hs, hp⟩

/-- **`Q` holds `v` or an equivocation of its signer**: the form in which the head relay
(`head_held_before_freeze`) delivers a ballot, `v` itself or two other ballots of its signer and
slot. -/
def HoldsOrEquivocates {n : Nat} {α : Type} (Q : Declaration n α) (v : Ballot n α) : Prop :=
  v ∈ Q.held ∨ ∃ a₁ ∈ Q.held, ∃ a₂ ∈ Q.held, a₁ ≠ a₂ ∧ a₁ ≠ v ∧ a₂ ≠ v ∧
    a₁.signer = v.signer ∧ a₂.signer = v.signer ∧ a₁.slot = v.slot ∧ a₂.slot = v.slot

theorem holdsOrEquivocates_iff {n : Nat} {α : Type} {Q : Declaration n α} {v : Ballot n α} :
    HoldsOrEquivocates Q v ↔ v ∈ Q.held ∨ ∃ a₁ ∈ Q.held, ∃ a₂ ∈ Q.held, a₁ ≠ a₂ ∧ a₁ ≠ v ∧
      a₂ ≠ v ∧ a₁.signer = v.signer ∧ a₂.signer = v.signer ∧ a₁.slot = v.slot ∧
      a₂.slot = v.slot := Iff.rfl

/-- A relayed ballot's signer participates, and holds it unless it holds two ballots. -/
private theorem relayed_facts {n : Nat} {α : Type} {Q : Declaration n α} {v : Ballot n α}
    (h : HoldsOrEquivocates Q v) : v.signer ∈ Q.participants ∧
      ((Q.held.filter fun w => w.signer = v.signer).card ≤ 1 → v ∈ Q.held) := by
  classical
  rcases h with h | ⟨a₁, h₁, a₂, h₂, hne, -, -, hs₁, hs₂, -⟩
  · exact ⟨Finset.mem_image.mpr ⟨v, h, rfl⟩, fun _ => h⟩
  · refine ⟨Finset.mem_image.mpr ⟨a₁, h₁, hs₁⟩, fun hc => ?_⟩
    exact absurd (Finset.card_le_one.mp hc a₁ (Finset.mem_filter.mpr ⟨h₁, hs₁⟩) a₂
      (Finset.mem_filter.mpr ⟨h₂, hs₂⟩)) hne

/-- **Two relayed regular majorities share a counted ballot.** Each view holds every resolved
supporter of the other, or an equivocation of its signer. -/
theorem majorities_share_ballot {n : Nat} {α : Type} (P Q : Declaration n α) (p q : α → Prop)
    (hPQ : ∀ v ∈ P.support, HoldsOrEquivocates Q v)
    (hQP : ∀ v ∈ Q.support, HoldsOrEquivocates P v)
    (hP : P.participants.card < 2 * P.score p) (hQ : Q.participants.card < 2 * Q.score q) :
    ∃ v ∈ P.held, p v.target ∧ q v.target := by
  classical
  unfold Declaration.score at hP hQ
  set A := P.participants.filter fun i =>
    let own := P.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ P.support ∧ p v.target with hA
  set B := Q.participants.filter fun i =>
    let own := Q.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ Q.support ∧ q v.target with hB
  by_cases hAB : ∃ i, i ∈ A ∧ i ∈ B
  · obtain ⟨i, hiA, hiB⟩ := hAB
    obtain ⟨-, -, v, hv, rfl, hvs, hvp⟩ := mem_score_set.mp hiA
    obtain ⟨-, hc, w, hw, hwi, -, hwq⟩ := mem_score_set.mp hiB
    have hvQ : v ∈ Q.held := (relayed_facts (hPQ v hvs)).2 hc
    obtain rfl : v = w := Finset.card_le_one.mp hc v (Finset.mem_filter.mpr ⟨hvQ, rfl⟩) w
      (Finset.mem_filter.mpr ⟨hw, hwi⟩)
    exact ⟨v, hv, hvp, hwq⟩
  · exfalso
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj => hAB ⟨i, hi, hj⟩
    have subQ : A ∪ B ⊆ Q.participants := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨-, -, v, -, rfl, hvs, -⟩ := mem_score_set.mp hi
        exact (relayed_facts (hPQ v hvs)).1
      · exact (Finset.mem_filter.mp hi).1
    have subP : A ∪ B ⊆ P.participants := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (Finset.mem_filter.mp hi).1
      · obtain ⟨-, -, v, -, rfl, hvs, -⟩ := mem_score_set.mp hi
        exact (relayed_facts (hQP v hvs)).1
    have h1 := Finset.card_le_card subQ
    have h2 := Finset.card_le_card subP
    rw [Finset.card_union_of_disjoint hdisj] at h1 h2
    have hA' : P.participants.card < 2 * A.card := hP
    have hB' : Q.participants.card < 2 * B.card := hQ
    omega

/-- **A relayed optimistic quorum meets a regular majority in a counted ballot.** Let `X` be
ballots satisfying `p` whose signers are at least three quarters of `c`, each held or equivocated
by the view `Q`, and let `Q`'s score for `q` be a strict majority of its participants, at most
`c`. Then `Q` holds a ballot satisfying both. -/
theorem quorum_meets_majority {n : Nat} {α : Type} (Q : Declaration n α) (X : Finset (Ballot n α))
    (p q : α → Prop) (c : Nat) (hXp : ∀ v ∈ X, p v.target)
    (hX : ∀ v ∈ X, HoldsOrEquivocates Q v) (hXc : 3 * c ≤ 4 * (X.image Ballot.signer).card)
    (hPc : Q.participants.card ≤ c) (hQ : Q.participants.card < 2 * Q.score q) :
    ∃ v ∈ Q.held, p v.target ∧ q v.target := by
  classical
  unfold Declaration.score at hQ
  set B := Q.participants.filter fun i =>
    let own := Q.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ Q.support ∧ q v.target with hB
  set A := X.image Ballot.signer with hA
  by_cases hAB : ∃ i, i ∈ A ∧ i ∈ B
  · obtain ⟨i, hiA, hiB⟩ := hAB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hiA
    obtain ⟨-, hc, w, hw, hwi, -, hwq⟩ := mem_score_set.mp hiB
    have hbQ : b ∈ Q.held := (relayed_facts (hX b hb)).2 hc
    obtain rfl : b = w := Finset.card_le_one.mp hc b (Finset.mem_filter.mpr ⟨hbQ, rfl⟩) w
      (Finset.mem_filter.mpr ⟨hw, hwi⟩)
    exact ⟨b, hbQ, hXp b hb, hwq⟩
  · exfalso
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj => hAB ⟨i, hi, hj⟩
    have sub : A ∪ B ⊆ Q.participants := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
        exact (relayed_facts (hX b hb)).1
      · exact (Finset.mem_filter.mp hi).1
    have h1 := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have hB' : Q.participants.card < 2 * B.card := hQ
    omega

/-- **Two optimistic quorums share a ballot** (X4's `same_slot_impossible`). Let `X` and `Y` be
ballots satisfying `p` and `q`, each with signers at least three quarters of `c`, all signers in a
seat set `C` of at most `c` seats of which fewer than half are faulty (`F`), and let a signer
outside `F` have one ballot among `X ∪ Y`. Then one ballot satisfies both. -/
theorem quorums_share_ballot {n : Nat} {α : Type} (X Y : Finset (Ballot n α)) (p q : α → Prop)
    (C F : Finset (Fin n)) (c : Nat) (hXp : ∀ v ∈ X, p v.target) (hYq : ∀ v ∈ Y, q v.target)
    (hXC : X.image Ballot.signer ⊆ C) (hYC : Y.image Ballot.signer ⊆ C) (hC : C.card ≤ c)
    (hF : 2 * (C ∩ F).card < c)
    (hX : 3 * c ≤ 4 * (X.image Ballot.signer).card) (hY : 3 * c ≤ 4 * (Y.image Ballot.signer).card)
    (hone : ∀ a ∈ X, ∀ b ∈ Y, a.signer = b.signer → a.signer ∉ F → a = b) :
    ∃ v : Ballot n α, p v.target ∧ q v.target := by
  classical
  set A := X.image Ballot.signer
  set B := Y.image Ballot.signer
  have hAB : (A ∩ B).card + C.card ≥ A.card + B.card := by
    have := Finset.card_union_add_card_inter A B
    have := Finset.card_le_card (Finset.union_subset hXC hYC)
    omega
  obtain ⟨i, hi, hiF⟩ : ∃ i ∈ A ∩ B, i ∉ F := by
    by_contra h
    push Not at h
    have hsub : A ∩ B ⊆ C ∩ F := fun i hi =>
      Finset.mem_inter.mpr ⟨hXC (Finset.mem_inter.mp hi).1, h i hi⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hiA
  obtain ⟨b, hb, hbs⟩ := Finset.mem_image.mp hiB
  obtain rfl := hone a ha b hb hbs.symm hiF
  exact ⟨a, hXp a ha, hYq a hb⟩

/-! ### Regular confirmations of one slot are comparable -/

/-- Refined paths of a frame whose blocks are erased blocks of `T` are paths of `T`: erasure keeps
roots, parents, slots and the payload binding. -/
theorem extends_of_sub_erase {n : Nat} {Φ Ψ : Frame n} {T : Set (Beacon n)}
    (h : Φ.tree ⊆ eraseBlock '' T) (hT : T ⊆ Ψ.tree) {x y : Node} (hx : Extends Φ x y) :
    Extends Ψ x y := by
  induction hx with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨B, hB, hBr, he⟩ := he
    obtain ⟨X, hX, rfl⟩ := h hB
    refine ih.tail ⟨X, hT hX, hBr, ?_⟩
    rcases he with he | ⟨hp, C, hC, hCr, hb⟩
    · exact Or.inl he
    · obtain ⟨Y, hY, rfl⟩ := h hC
      obtain ⟨h1, h2, h3⟩ := hb
      exact Or.inr ⟨hp, Y, hT hY, hCr, h1, h2, h3⟩

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest regular read of slot `s` confirming `x`**: a regular tally recorded at event `i`
by a node honest after the event, whose confirmation over its own frame and view is `x`. -/
def RegularRead (r : (epbsSystem ep V).Run) (v : V) (i : Nat) (q : Tally (Fintype.card V))
    (s : Nat) (x : Node) : Prop :=
  i < r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime (i + 1)) ∧
    q ∈ Reads.talliesAt r v i ∧ q.kind = .regular ∧ q.slot = s ∧
    Confirmation.getConfirmation q.frame s q.heads = some x

theorem regularRead_iff {v : V} {i : Nat} {q : Tally (Fintype.card V)} {s : Nat} {x : Node} :
    RegularRead r v i q s x ↔ i < r.2.events.length ∧
      r.2.point.HonestAt v (r.2.cutTime (i + 1)) ∧ q ∈ Reads.talliesAt r v i ∧
      q.kind = .regular ∧ q.slot = s ∧
      Confirmation.getConfirmation q.frame s q.heads = some x := Iff.rfl

/-- A refined path of an honest tally's frame is a run path. -/
theorem runExtends_of_tally (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    (hi : i < r.2.events.length) (hvi : r.2.point.HonestAt v (r.2.cutTime (i + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v i) {x y : Node}
    (h : Extends q.frame x y) : RunExtends r x y := by
  have hv' : r.2.ExecutionValid := hv
  obtain ⟨-, htree⟩ := tally_frame_retained r.2 hv' v i hi q hq
  have hsub := store_subset_honestBlocks hv (Nat.succ_le_of_lt hi) hvi
  have hreach := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v (i + 1))).1
  have hG := (Goldilocks.Store.accepted_tree _ _ _ _ hreach).2.2.1
  exact ⟨_, hsub hG, extends_of_sub_erase (Ψ := ⟨HonestBlocks r, _, ∅⟩) htree hsub h⟩

/-- **Named input: regular reads are relayed** (X4's `relay_before_freeze` for the regular read).
Every resolved supporter of an honest regular read of slot `s` is held, or equivocated, by every
other honest regular read of slot `s`.

Stated for F2's `head_held_before_freeze` (Lemmas/Healing/HeadRelay.lean), with `S = ts(s)`:
a supporter of a regular view of slot `s` is in the reader's pool with stamp `< S + 2Δ` (the early
cut of `AC.regular`), so the reader admitted it before `S + 2Δ`: F2's sender condition. The other
reader's regular read is the tick at `ts(s+1) + 2Δ = S + 6Δ ≥ S + 3Δ`, F2's freeze; its view holds
the whole slot-`s` pool (cut `⊤`), which contains the pool before the call. The remaining F2
premises (honest call, relay deadline by `S + 3Δ`, no restart after `S`) are the discharge's;
it needs the slot to start after the GST `g` and the relay deadline `S + 3Δ` to be within the
service horizon `z`. The second read itself may be after `z`. -/
def RegularRelayed (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂, RegularRead r v₁ i₁ q₁ s x₁ → RegularRead r v₂ i₂ q₂ s x₂ →
    g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v

theorem regularRelayed_iff {g z : Time} : RegularRelayed r g z ↔
    ∀ v₁ i₁ q₁ v₂ i₂ q₂ s x₁ x₂, RegularRead r v₁ i₁ q₁ s x₁ → RegularRead r v₂ i₂ q₂ s x₂ →
      g ≤ 4 * r.1.ΔAC * s → 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v := Iff.rfl

/-- **Two honest regular confirmations of one slot are comparable** (X4's
`no_conflicting_majorities`), when each read holds the other's resolved support or an
equivocation of its signer. -/
theorem regularReads_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {v₁ v₂ : V} {i₁ i₂ : Nat}
    {q₁ q₂ : Tally (Fintype.card V)} {s : Nat} {x₁ x₂ : Node}
    (h₁ : RegularRead r v₁ i₁ q₁ s x₁) (h₂ : RegularRead r v₂ i₂ q₂ s x₂)
    (h12 : ∀ v ∈ q₁.heads.support, HoldsOrEquivocates q₂.heads v)
    (h21 : ∀ v ∈ q₂.heads.support, HoldsOrEquivocates q₁.heads v) :
    NodesComparable r x₁ x₂ := by
  obtain ⟨hi₁, hv₁, hq₁, -, -, hc₁⟩ := h₁
  obtain ⟨hi₂, hv₂, hq₂, -, -, hc₂⟩ := h₂
  have hm₁ := (Confirmation.deepest_spec hc₁).1.2
  have hm₂ := (Confirmation.deepest_spec hc₂).1.2
  obtain ⟨b, -, hb₁, hb₂⟩ := majorities_share_ballot q₁.heads q₂.heads _ _ h12 h21 hm₁ hm₂
  exact nodesComparable_of_common hv hnc (runExtends_of_tally hv hi₁ hv₁ hq₁ hb₁)
    (runExtends_of_tally hv hi₂ hv₂ hq₂ hb₂)

/-- `regularReads_comparable` from the named relay input, for a slot after the GST whose relay
deadline is within the service horizon. -/
theorem regularReads_comparable_of_relayed (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hR : RegularRelayed r g z) {v₁ v₂ : V}
    {i₁ i₂ : Nat} {q₁ q₂ : Tally (Fintype.card V)} {s : Nat} {x₁ x₂ : Node}
    (h₁ : RegularRead r v₁ i₁ q₁ s x₁) (h₂ : RegularRead r v₂ i₂ q₂ s x₂)
    (hg : g ≤ 4 * r.1.ΔAC * s) (hsz : 4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z) :
    NodesComparable r x₁ x₂ :=
  regularReads_comparable hv hnc h₁ h₂ (regularRelayed_iff.mp hR _ _ _ _ _ _ _ _ _ h₁ h₂ hg hsz)
    (regularRelayed_iff.mp hR _ _ _ _ _ _ _ _ _ h₂ h₁ hg hsz)

end Consensus.EpbsGoldilocks

end

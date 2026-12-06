module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # Regular confirmation with the anchor above the candidate

`regular_confirms_split`: the conjunct-4 form of `regular_confirms_above`. Under an equivocating
proposer of the batch slot the honest targets above `x = ⟨b, FULL⟩` may split between siblings,
and an optimistic lock may put the reader's anchor on one side; the read still records and
fast-locks at or above `x` if the record is above `x` whenever the anchor is. -/

public section

namespace Consensus.EpbsGoldilocks

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **The regular confirmation of an honest supermajority above a candidate, with the anchor
possibly beside the honest targets.** As `regular_confirms_above`, but the anchor need only be
comparable with `x`: when it is at or below `x` the honest targets are on its line; when it is
above `x`, the record is already above `x` (`hRecA`), the confirmation may be vetoed, and `x`
itself is unvetoed, so the fast lock is still at or above `x`. -/
theorem regular_confirms_split (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {x : Node}
    (hx : Confirmation.Candidate Φ s x) (hgen : x.root ≠ sp.genesisRoot)
    (seats H : Finset (Fin sp.n)) (hHs : H ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 3 * (seats \ H).card < seats.card)
    (hPart : (A.headView Φ s ⊤).participants ⊆ seats)
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hAx : Extends Φ (anchor sp A Φ t) x ∨ Extends Φ x (anchor sp A Φ t))
    (hRecA : Extends Φ x (anchor sp A Φ t) → Extends Φ x A.latestConfirmed) :
    Extends Φ x (regular sp A Φ t s).latestConfirmed ∧
      (∃ y, Extends Φ x y ∧ (⟨y, s, true, fastExpiry sp A Φ t s⟩ : Lock) ∈
        (regular sp A Φ t s).locks) ∧
      ∀ l ∈ (regular sp A Φ t s).locks,
        l ∈ live sp A Φ t ∨ (l.slot = s ∧ (Extends Φ x l.target ∨ Extends Φ l.target x)) := by
  classical
  rcases hAx with hax | hxa
  · refine regular_confirms_above hTree hRoot hx hgen seats H hHs hseats hFault hPart hVotes
      fun k hk a ha hka => Or.inr (hax.trans ?_)
    obtain ⟨a₀, -, -, -, hb₀, hu₀⟩ := hVotes k hk
    rw [hu₀ a ha hka]
    exact hb₀
  let _ : DecidableEq Node := Classical.decEq _
  let D : Declaration sp.n Node := {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}
  have hD : D.participants ⊆ seats := hPart
  have hsd := Finset.card_sdiff_add_card_inter seats H
  rw [Finset.inter_eq_right.mpr hHs] at hsd
  have hpS := Finset.card_le_card hD
  -- honest positives for every ancestor of `x`
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x a.target ∧
      D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  have up : ∀ y, Extends Φ y x → H.card ≤ D.score (Extends Φ y) := by
    intro y hy
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hs, hy.trans hb⟩
  -- a node with more than the faulty share of positives is below some honest target
  have pos : ∀ y, (seats \ H).card < D.score (Extends Φ y) →
      ∃ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ Extends Φ y a.target := by
    intro y hy
    by_contra hno
    push Not at hno
    unfold Declaration.score at hy
    refine absurd hy (not_lt.mpr (Finset.card_le_card ?_))
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hD hp, fun hkH => ?_⟩
    obtain ⟨a, ha, rfl, -, -, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    exact hno _ hkH a ha rfl hk.2
  have line : ∀ y, (seats \ H).card < D.score (Extends Φ y) →
      (Extends Φ x y ∨ Extends Φ y x) := by
    intro y hy
    obtain ⟨k, hk, a, ha, rfl, hya⟩ := pos y hy
    obtain ⟨a', ha', ha'k, -, hxa', he⟩ := hown hk
    have : a = a' := by
      have : a ∈ D.held.filter (fun v => v.signer = a.signer) := Finset.mem_filter.mpr ⟨ha, rfl⟩
      rw [he] at this
      exact Finset.mem_singleton.mp this
    subst this
    exact extends_total hRoot hxa' hya
  have hpH : H.card ≤ D.participants.card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hown hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hux : H.card ≤ D.score (Extends Φ x) := up x Relation.ReflTransGen.refl
  have hxs : (seats \ H).card < D.score (Extends Φ x) := by omega
  have hroot : ∀ {p : Node → Prop}, (∀ y, p y → Confirmation.Candidate Φ s y) →
      ∀ y, p y → ∃ B ∈ Φ.tree, B.root = y.root := by
    intro p hp y hy
    obtain ⟨B, hB, -, hr, -⟩ := hp y hy
    exact ⟨B, hB, hr⟩
  let pc := fun y => Confirmation.Candidate Φ s y ∧ D.participants.card < 2 * D.score (Extends Φ y)
  have hxc : pc x := ⟨hx, by omega⟩
  obtain ⟨c, hc⟩ := Confirmation.deepest_exists hTree hxc (hroot fun y hy => hy.1)
  have hcs := (Confirmation.deepest_spec hc).1
  have hcl := line c (by have := hcs.2; omega)
  have hxc' : Extends Φ x c :=
    Confirmation.extends_deepest hTree hRoot hc hxc hcl
  have hget : Confirmation.getConfirmation Φ s D = some c := hc
  have hxv : ¬ veto sp A Φ t x := fun hv => hv.1 hxa
  unfold regular
  dsimp only
  rw [hget]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact hRecA hxa
    · unfold record
      split
      · exact hxc'.trans (by assumption)
      · exact hxc'
  · let pf := fun y => (Confirmation.Candidate Φ s y ∧ y ≠ ⟨sp.genesisRoot, .pending⟩ ∧
      Extends Φ y c ∧ ¬veto sp A Φ t y) ∧ sp.committeeSize ≤ 2 * D.score (Extends Φ y)
    have hxf : pf x := ⟨⟨hx, fun h => hgen (congrArg Node.root h), hxc', hxv⟩, by omega⟩
    obtain ⟨f, hf⟩ := Confirmation.deepest_exists hTree hxf (hroot fun y hy => hy.1.1)
    have hfs := (Confirmation.deepest_spec hf).1
    refine ⟨f, Confirmation.extends_deepest hTree hRoot hf hxf
      (extends_total hRoot hxc' hfs.1.2.2.1), ?_⟩
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hf]
    exact List.mem_singleton_self _
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · cases hf : Confirmation.deepest Φ _ with
        | none => rw [hf] at hl; simp at hl
        | some y =>
          rw [hf] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hf).1.1.2.2.1⟩
      · cases hz : Confirmation.deepest Φ _ with
        | none => rw [hz] at hl; simp at hl
        | some y =>
          rw [hz] at hl
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inr ⟨rfl, extends_total hRoot hxc' (Confirmation.deepest_spec hz).1.1.2.2.1⟩
    · exact Or.inl hl

end AC

end Consensus.EpbsGoldilocks

end

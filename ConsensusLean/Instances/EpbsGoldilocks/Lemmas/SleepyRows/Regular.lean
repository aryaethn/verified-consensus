module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A regular update with a strict honest majority of participants

The Sleepy form of `regular_confirms_above`: the honest signers need only outnumber the other
participants of the batch, not two thirds of the seats. Stock counterpart: the strict majority
of `update_adopts_extended_from` (`Goldilocks/Lemmas/Growing/Sleepy/Service/Later.lean:71`). -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- The declaration a regular update of slot `s` reads: all held votes, support resolved early. -/
noncomputable def regularView (A : State sp.n) (Φ : Frame sp.n) (s : Nat) : Declaration sp.n Node :=
  {A.headView Φ s ⊤ with support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support}

theorem regularView_eq (A : State sp.n) (Φ : Frame sp.n) (s : Nat) :
    regularView A Φ s =
      {A.headView Φ s ⊤ with
        support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} := by
  rfl

/-- **A regular update confirms at or above the honest common ancestor.** Each signer of `H`
has a unique held vote, early-resolved, at or above `x`, and they outnumber the other
participants. Then the update's result exists and is at or above `x`. -/
theorem regular_result_above (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {s : Nat} {x : Node}
    (hx : Confirmation.Candidate Φ s x) (H : Finset (Fin sp.n))
    (hVotes : ∀ k ∈ H, ∃ a ∈ (A.headView Φ s ⊤).held, a.signer = k ∧
      a ∈ (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support ∧ Extends Φ x a.target ∧
      ∀ a' ∈ (A.headView Φ s ⊤).held, a'.signer = k → a' = a)
    (hMaj : ((A.headView Φ s ⊤).participants \ H).card < H.card) :
    ∃ c, Confirmation.getConfirmation Φ s (regularView A Φ s) = some c ∧ Extends Φ x c := by
  classical
  let _ : DecidableEq Node := Classical.decEq _
  let D : Declaration sp.n Node := regularView A Φ s
  let O := D.participants \ H
  have hMaj' : O.card < H.card := hMaj
  have hown {k} (hk : k ∈ H) : ∃ a ∈ D.held, a.signer = k ∧ a ∈ D.support ∧ Extends Φ x a.target ∧
      D.held.filter (fun v => v.signer = k) = {a} := by
    obtain ⟨a, ha, hka, hs, hb, hu⟩ := hVotes k hk
    refine ⟨a, ha, hka, hs, hb, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, fun h => h ▸ ⟨ha, hka⟩⟩
  have hHP : H ⊆ D.participants := by
    intro k hk
    obtain ⟨a, ha, rfl, -⟩ := hown hk
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hsd : O.card + H.card = D.participants.card := by
    have := Finset.card_sdiff_add_card_inter D.participants H
    rwa [Finset.inter_eq_right.mpr hHP] at this
  have hux : H.card ≤ D.score (Extends Φ x) := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨a, ha, rfl, hs, hb, he⟩ := hown hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [he]
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
    exact ⟨hs, hb⟩
  -- a node with more positives than the other participants is below some honest target
  have pos : ∀ y, O.card < D.score (Extends Φ y) →
      ∃ k ∈ H, ∃ a ∈ D.held, a.signer = k ∧ Extends Φ y a.target := by
    intro y hy
    by_contra hno
    push Not at hno
    unfold Declaration.score at hy
    refine absurd hy (not_lt.mpr (Finset.card_le_card ?_))
    intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hp, fun hkH => ?_⟩
    obtain ⟨a, ha, rfl, -, -, he⟩ := hown hkH
    rw [he] at hk
    simp only [Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton,
      exists_eq_left] at hk
    exact hno _ hkH a ha rfl hk.2
  have line : ∀ y, O.card < D.score (Extends Φ y) → (Extends Φ x y ∨ Extends Φ y x) := by
    intro y hy
    obtain ⟨k, hk, a, ha, rfl, hya⟩ := pos y hy
    obtain ⟨a', ha', ha'k, -, hxa', he⟩ := hown hk
    have : a = a' := by
      have : a ∈ D.held.filter (fun v => v.signer = a.signer) := Finset.mem_filter.mpr ⟨ha, rfl⟩
      rw [he] at this
      exact Finset.mem_singleton.mp this
    subst this
    exact extends_total hRoot hxa' hya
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
  exact ⟨c, hc, Confirmation.extends_deepest hTree hRoot hc hxc hcl⟩

/-- **A regular result that is not vetoed is recorded**: the record moves to it or keeps a
node above it. -/
theorem regular_records {s : Nat} {c : Node}
    (hc : Confirmation.getConfirmation Φ s (regularView A Φ s) = some c)
    (hv : ¬ veto sp A Φ t c) : Extends Φ c (regular sp A Φ t s).latestConfirmed := by
  classical
  unfold regular
  dsimp only
  rw [show Confirmation.getConfirmation Φ s {A.headView Φ s ⊤ with
    support := (A.headView Φ s (ETime.of (sp.ts s + 2 * sp.Δ))).support} = some c from hc]
  dsimp only
  simp only [hv, ↓reduceIte]
  unfold record
  split
  · assumption
  · exact .refl

end Consensus.EpbsGoldilocks.AC

end

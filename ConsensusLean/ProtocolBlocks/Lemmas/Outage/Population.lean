module
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.GoldilocksBridge
import ConsensusLean.Lemmas.Problem.Facts.Regimes
import ConsensusLean.Lemmas.Tactic.Linarith

/-! Mirrors reusable declarations from the Goldilocks `Lemmas` tree:
* `Growing/Outage/Population.lean`
-/

public section

/-! # The outage population at an explicit retained window end -/

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks
open Goldilocks.Compose Goldilocks.Generic

open Goldilocks.AC (ACParams)
open Consensus.Goldilocks.Generic

variable {sp : ACParams}

section

variable {A : NodeAC sp.toParams} {tr : RunTrace A}
  {H : Time → Set (Fin sp.n)} {p : EnvPoint (Fin sp.n)}

/-- The ready validators retained through the outage window end. -/
def outageHolders (p : EnvPoint (Fin sp.n)) (c z : Time) : Set (Fin sp.n) :=
  {x | x ∈ (p.retain z).readyAt c z}

/-- The other validators seen awake in the retained look-back window. -/
def outageOpponents (p : EnvPoint (Fin sp.n)) (η c z : Time) : Set (Fin sp.n) :=
  {x | x ∈ (p.retain z).awakeIn (max 0 (z - η)) z \ (p.retain z).readyAt c z}

theorem mem_outageHolders {c z : Time} {x : Fin sp.n} :
    x ∈ outageHolders p c z ↔ x ∈ (p.retain z).readyAt c z := by rfl

theorem mem_outageOpponents {η c z : Time} {x : Fin sp.n} :
    x ∈ outageOpponents p η c z ↔
      x ∈ (p.retain z).awakeIn (max 0 (z - η)) z \ (p.retain z).readyAt c z := by rfl

theorem outageHolders_subset (hb : RunPointBinding tr H p) {c z : Time} :
    outageHolders p c z ⊆ H z := by
  classical
  intro x hx
  exact (hb.2.1 x z).2 (Finset.mem_filter.mp (mem_outageHolders.mp hx)).2.1

theorem outageOpponents_subset (hb : RunPointBinding tr H p) {η c z : Time} :
    outageOpponents p η c z ⊆ H z := by
  classical
  intro x hx
  obtain ⟨_, u, _, _, hh, _⟩ :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp (mem_outageOpponents.mp hx)).1
  exact (hb.2.1 x z).2 hh

theorem outageHolders_disjoint {η c z : Time} :
    Disjoint (outageHolders p c z) (outageOpponents p η c z) :=
  Set.disjoint_left.2 fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp (mem_outageOpponents.mp h₂)).2 (mem_outageHolders.mp h₁)

open Classical in
theorem outage_classify (hb : RunPointBinding tr H p) {η c z a : Time}
    (ha : max 0 (z - η) ≤ a) {x : Fin sp.n} {t : Time}
    (hat : a ≤ t) (htz : t ≤ z) (hx : x ∈ H z) (haw : tr.awake x t) :
    x ∈ outageHolders p c z ∪ outageOpponents p η c z := by
  by_cases hr : x ∈ (p.retain z).readyAt c z
  · exact Or.inl (mem_outageHolders.mpr hr)
  · exact Or.inr (mem_outageOpponents.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, t, ha.trans hat, htz, (hb.2.1 x z).1 hx,
        (hb.2.2.1 x t).1 haw⟩, hr⟩))

theorem outage_holder_awake (hb : RunPointBinding tr H p) {c z a : Time}
    (ha : max 0 (z - c - 1) ≤ a) {x : Fin sp.n} (hx : x ∈ outageHolders p c z)
    {t : Time} (hat : a ≤ t) (htz : t ≤ z) : tr.awake x t := by
  classical
  obtain ⟨-, -, hr⟩ := Finset.mem_filter.mp (mem_outageHolders.mp hx)
  exact (hb.2.2.1 x t).2 (hr t (ha.trans hat) htz)

/-- A shifted count at the window end reads the selection at its specified earlier time. -/
theorem outage_opponents_lt_at (hb : RunPointBinding tr H p)
    {cm : Time → Finset (Fin sp.n)} {η c L z : Time} (hη : 0 < η) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hzh : z ≤ p.horizon)
    (hc : ∀ δ, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) η c L 0 p.horizon)
    {t : Time} (hne : (cm t).Nonempty)
    (ha : max 0 (z - η) ≤ t) (htz : t ≤ z) :
    ((cm t : Set (Fin sp.n)) ∩
      ((H z)ᶜ ∪ outageOpponents p η c z)).ncard <
      ((cm t : Set (Fin sp.n)) ∩ outageHolders p c z).ncard := by
  classical
  have ht0 := (le_max_left 0 (z - η)).trans ha
  have hsel : max 0 (z - (z - t)) = t := by
    rw [sub_sub_cancel, max_eq_right ht0]
  have hcnt := hc (z - t) (sub_nonneg.mpr htz)
    (by have := (le_max_right 0 (z - η)).trans ha; linarith) z hz hzh
    (by simpa only [hsel] using hne)
  dsimp only at hcnt
  rw [ite_eq_right (not_le.mpr hη), hsel] at hcnt
  have h := EnvPoint.opponents_inter_lt_of_retain (p := p)
    (η := η) (c := c) (t := z) (d := z) (e := p.lookAhead L z) (cm t)
    (le_min (by linarith) hzh) hcnt
  have hf : (H z)ᶜ = (↑(p.faultyAt z) : Set (Fin sp.n)) := by
    ext x
    simp only [Set.mem_compl_iff, Finset.mem_coe, hb.2.1 x z, EnvPoint.HonestAt, not_not]
  rw [hf]
  change ((↑(cm t) : Set (Fin sp.n)) ∩
    (↑(p.faultyAt z) ∪ ↑((p.retain z).awakeIn (max 0 (z - η)) z \
      (p.retain z).readyAt c z))).ncard <
    ((↑(cm t) : Set (Fin sp.n)) ∩ ↑((p.retain z).readyAt c z)).ncard
  simpa only [← Finset.coe_union, ← Finset.coe_inter, Set.ncard_coe_finset,
    Finset.inter_comm, Finset.union_comm, EnvPoint.retain] using h

/-- At a slot start the shifted selection is exactly the run dictionary's committee. -/
theorem outage_opponents_lt_committee (hb : RunPointBinding tr H p)
    {cm : Time → Finset (Fin sp.n)} {η c L z : Time} (hη : 0 < η) (hL : 0 ≤ L)
    (hz : 0 ≤ z) (hzh : z ≤ p.horizon)
    (hc : ∀ δ, 0 ≤ δ → δ ≤ η →
      p.CommitteeSleepyOn (fun t => cm (max 0 (t - δ))) (1 / 2) η c L 0 p.horizon)
    {s : Nat} (hne : (cm (sp.ts s)).Nonempty)
    (ha : max 0 (z - η) ≤ sp.ts s) (hsz : sp.ts s ≤ z) :
    ((dictOfTime sp cm).committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)).ncard <
      ((dictOfTime sp cm).committee s ∩ outageHolders p c z).ncard := by
  have h := outage_opponents_lt_at hb hη hL hz hzh hc hne ha hsz
  simpa only [dictOfTime, sp.slotTime_eq, Goldilocks.AC.ACParams.ts] using h

/-- Disjoint holders turn the opponent comparison into a strict half-committee bound. -/
theorem outage_two_mul_opponents_lt (hb : RunPointBinding tr H p)
    {K : AC.CommitteeDict sp.n} {η c z : Time} {s : Nat}
    (h : (K.committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)).ncard <
      (K.committee s ∩ outageHolders p c z).ncard) :
    2 * (K.committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)).ncard <
      (K.committee s).ncard := by
  have hd : Disjoint (K.committee s ∩ outageHolders p c z)
      (K.committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)) := by
    apply Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.2 fun _ hx hf => hf (outageHolders_subset hb hx),
      outageHolders_disjoint⟩
  have hsum := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  have hle : (K.committee s ∩ outageHolders p c z ∪
      K.committee s ∩ ((H z)ᶜ ∪ outageOpponents p η c z)).ncard ≤ (K.committee s).ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  omega

end

end Consensus.ProtocolBlocks

end

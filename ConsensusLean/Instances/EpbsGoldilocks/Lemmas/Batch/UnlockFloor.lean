module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined

/-! # A floor for the anchor after `unlock`

The anchor of an unlocked state stays at or above a node `x` of the domain when every stored lock
is comparable with `x`, one stored lock is at or above `x`, and that lock is either exempt from
unlocking (of the batch or later) or fewer than half of the committee conflict with `x`. The
conflict count is bounded by the participants outside a set of signers that hold one ballot each
and support only ballots comparable with `x`. -/

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

open Classical in
/-- **Unlock conflicts outside the good signers.** If every participant in `G` holds one ballot
and each supported ballot of a signer in `G` is comparable with `x`, the conflicts of `x` are
participants outside `G`; fewer than half of the committee there bound them. -/
theorem unlock_conflicts_lt {V : Declaration sp.n Node} {x : Node} (G : Finset (Fin sp.n))
    (hOne : ∀ i ∈ G, (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ≤ 1)
    (hGood : ∀ v ∈ V.support, v.signer ∈ G → Extends Φ x v.target ∨ Extends Φ v.target x)
    (hBad : 2 * (V.participants \ G).card < sp.committeeSize) :
    2 * (V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧
        ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card < sp.committeeSize := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) hBad
  intro i hi
  obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_sdiff.mpr ⟨hp, fun hG => ?_⟩
  rcases hc with h | ⟨v, hv, rfl, h₁, h₂⟩
  · exact absurd (hOne i hG) (not_le.mpr h)
  · exact (hGood v hv hG).elim h₁ h₂

open Classical in
/-- **The anchor floor under `unlock`.** Let `x` be a domain node above the finalized root, every
stored unexpired lock with a root in the frame comparable with `x`, and one of them, `l₀`, at or
above `x`. If `l₀` is of the batch or later, or fewer than half of the committee conflict with
`x` in `V`, then the anchor after unlocking against `V` is at or above `x`. -/
theorem extends_anchor_unlock (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) (hF : Φ.F ∈ Φ.tree)
    {V : Declaration sp.n Node} {batch : Nat} {x : Node}
    (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x) (hdom : domain sp A Φ Φ.tree x)
    (hcmp : ∀ l ∈ A.locks, sp.slot t ≤ l.expiry → (∃ B ∈ Φ.tree, B.root = l.target.root) →
      Extends Φ x l.target ∨ Extends Φ l.target x)
    {l₀ : Lock} (h₀ : l₀ ∈ A.locks) (he : sp.slot t ≤ l₀.expiry)
    (hr : ∃ B ∈ Φ.tree, B.root = l₀.target.root) (hxl : Extends Φ x l₀.target)
    (hconf : batch ≤ l₀.slot ∨ 2 * (V.participants.filter fun i =>
      1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
        ∃ v ∈ V.support, v.signer = i ∧
        ¬Extends Φ x v.target ∧ ¬Extends Φ v.target x).card < sp.committeeSize) :
    Extends Φ x (anchor sp (unlock sp A Φ t V batch) Φ t) := by
  classical
  have hxr : ∃ B ∈ Φ.tree, B.root = x.root := by
    obtain ⟨B, hB, hBr, -⟩ := hdom
    exact ⟨B, hB.1, hBr⟩
  obtain ⟨l, hl, hls, -, hle, hxl'⟩ := exists_live hTree hRoot h₀ he hr hdom hxl
  -- The unlocked image of `l` is at or above `x`.
  have himg : ∃ l' ∈ (unlock sp A Φ t V batch).locks, l'.expiry = l.expiry ∧
      Extends Φ x l'.target := by
    unfold unlock
    refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    by_cases hs : l.slot < batch
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      have hc := hconf.resolve_left (by omega)
      let p := fun y => Extends Φ ⟨Φ.F.root, .pending⟩ y ∧ Extends Φ y l.target ∧
        2 * (V.participants.filter fun i =>
          1 < (V.held.filter fun (v : HeadVote sp.n) => v.signer = i).card ∨
            ∃ v ∈ V.support, v.signer = i ∧
            ¬Extends Φ y v.target ∧ ¬Extends Φ v.target y).card < sp.committeeSize
      have hpx : p x := ⟨hFx, hxl', hc⟩
      obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hpx fun y hy =>
        root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
      refine ⟨rfl, ?_⟩
      change Extends Φ x ((Confirmation.deepest Φ p).getD _)
      rw [hm]
      exact Confirmation.extends_deepest hTree hRoot hm hpx
        (extends_total hRoot hxl' (Confirmation.deepest_spec hm).1.2.1)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      exact ⟨rfl, hxl'⟩
  obtain ⟨l', hl', hle', hxl''⟩ := himg
  obtain ⟨l₁, hl₁, -, -, -, hxl₁⟩ := exists_live (A := unlock sp A Φ t V batch) hTree hRoot hl'
    (by rw [hle', hle]; exact he) (root_of_extends hxr hxl'') hdom hxl''
  refine extends_anchor hTree hRoot (fun k hk => ?_) hl₁ hxl₁
  -- Every live target after unlocking descends from a comparable stored target.
  obtain ⟨k₀, hk₀, -, -, -, -, -, -, hkk₀⟩ := mem_live hk
  obtain ⟨k₁, hk₁, -, -, -, hsame, hmove⟩ := unlock_locks hk₀
  have hc₁ : Extends Φ x k₁.target ∨ Extends Φ k₁.target x :=
    live_comparable hRoot (fun l hl he hr => hcmp l hl he hr) hk₁
  have hc₀ : Extends Φ x k₀.target ∨ Extends Φ k₀.target x := by
    by_cases hs : batch ≤ k₁.slot
    · rw [hsame hs]; exact hc₁
    · rcases hmove (by omega) with h | ⟨y, hy, -, hyk, -⟩
      · rw [h]; exact Or.inr hFx
      · rw [hy]; exact comparable_of_extends hRoot hc₁ hyk
  exact comparable_of_extends hRoot hc₀ hkk₀

end Consensus.EpbsGoldilocks.AC

end

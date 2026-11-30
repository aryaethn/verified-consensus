module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Locks
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Frame

public section

/-! # Goldilocks AC: unlocking is idempotent (A0.4 (d))

Every lock that `unlock` returns is live and on a block that is its own viable ancestor (a lock
block moved back to a candidate of `viable_ancestor` is moved to an ancestor that is again a
candidate) and, for a slot below `s`, its own unlock target (the deepest block below it with few
opponents is itself; when there is none, the target is `Φ.F`, whose own target is `Φ.F`). So a
second `unlock` returns each lock unchanged. -/

namespace Consensus.Goldilocks.AC

variable {sp : ACParams} {FGP : Type}

/-- A block below a candidate of `viable_ancestor` is a candidate. -/
private theorem candidate_of_anc {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) {X B : Blk sp.n FGP}
    (hXB : Φ.Anc X B) (hB : Φ.AncestorCandidate B) : Φ.AncestorCandidate X :=
  Frame.ancestorCandidate_of_anc hΦ hXB hB

/-- The unlock target of an unlock target is itself. -/
private theorem unlockTarget_idem {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (V : View sp.n) (s : Int)
    {B : Blk sp.n FGP} (hB : B ∈ Φ.tree) :
    unlockTarget sp Φ V s (unlockTarget sp Φ V s B) = unlockTarget sp Φ V s B := by
  have hT := (unlockTarget_anc sp hΦ V s hB).1
  obtain ⟨hU, hUT⟩ := unlockTarget_anc sp hΦ V s hT
  apply Anc.antisymm hΦ.coherent hUT
  rcases unlockTarget_eq_F_or_few sp Φ V s B with hF | hf
  · simpa only [hF] using hΦ.rooted.2 _ hU
  · exact anc_unlockTarget_of_few hΦ hT .refl hf

/-- Every lock that `unlock` returns is live, on a block that is its own viable ancestor and,
for a slot below `s`, its own unlock target. -/
private theorem unlock_fixed {Φ : Frm sp.n FGP} (hΦ : FrameOK Φ) (L : Set Lock) (t : Time)
    (s : Int) (V : View sp.n) :
    ∀ l ∈ unlock sp L Φ t s V, ∃ B ∈ Φ.tree, B.root = l.block ∧ l.LiveAt sp t ∧
      Φ.viableAncestor B = B ∧ ((l.slot : Int) < s → unlockTarget sp Φ V s B = B) := by
  intro l hl
  obtain ⟨_, ⟨_, -, B₀, hB₀, -, hlive, rfl⟩, B, hB, hBr, rfl⟩ := mem_unlock_iff.mp hl
  have hvt := (viableAncestor_anc hΦ hB₀).1
  obtain rfl : B = Φ.viableAncestor B₀ := hΦ.coherent.1 hB hvt hBr
  have hcand := (Frame.isViableAncestor_iff.mp (viableAncestor_spec hΦ hB₀)).2.1
  dsimp only at hlive ⊢
  split_ifs with hlt
  · obtain ⟨hTt, hTB⟩ := unlockTarget_anc sp hΦ V s hB
    exact ⟨_, hTt, rfl, hlive, Frame.viableAncestor_self_of_candidate hΦ
      (candidate_of_anc hΦ hTB hcand), fun _ => unlockTarget_idem hΦ V s hB⟩
  · exact ⟨_, hB, rfl, hlive, Frame.viableAncestor_self_of_candidate hΦ hcand,
      fun h => absurd h hlt⟩

variable (sp)

/-- **A0.4 (d).** -/
theorem unlock_idempotent : UnlockIdempotent sp := by
  intro FGP Φ L t s V hΦ
  have hfix := unlock_fixed hΦ L t s V
  -- the second unlocking returns each lock of the first unchanged
  have hid : ∀ l ∈ unlock sp L Φ t s V, ∀ B ∈ Φ.tree, B.root = l.block →
      (if (l.slot : Int) < s then
        (⟨(unlockTarget sp Φ V s B).root, l.slot, l.fast, l.expiry⟩ : Lock) else l) = l := by
    intro l hl B hB hBr
    obtain ⟨B₁, hB₁, hB₁r, -, -, hT⟩ := hfix l hl
    obtain rfl : B = B₁ := hΦ.coherent.1 hB hB₁ (hBr.trans hB₁r.symm)
    split_ifs with h
    · rw [hT h, hBr]
    · rfl
  have hlive : ∀ l ∈ unlock sp L Φ t s V,
      ∃ B ∈ Φ.tree, B.root = l.block ∧ l.LiveAt sp t ∧
        l = ⟨(Φ.viableAncestor B).root, l.slot, l.fast, l.expiry⟩ := by
    intro l hl
    obtain ⟨B, hB, hBr, hk, hva, -⟩ := hfix l hl
    exact ⟨B, hB, hBr, hk, by rw [hva, hBr]⟩
  ext l
  constructor
  · rintro ⟨l', ⟨l₁, hl₁, B₁, hB₁, hB₁r, -, rfl⟩, B, hB, hBr, rfl⟩
    obtain ⟨B₂, hB₂, hB₂r, -, hva, -⟩ := hfix l₁ hl₁
    obtain rfl : B₁ = B₂ := hΦ.coherent.1 hB₁ hB₂ (hB₁r.trans hB₂r.symm)
    have he : (⟨(Φ.viableAncestor B₁).root, l₁.slot, l₁.fast, l₁.expiry⟩ : Lock) = l₁ := by
      rw [hva, hB₁r]
    rw [he] at hBr ⊢
    rw [hid l₁ hl₁ B hB hBr]
    exact hl₁
  · intro hl
    obtain ⟨B, hB, hBr, hk, he⟩ := hlive l hl
    exact ⟨l, ⟨l, hl, B, hB, hBr, hk, he⟩, B, hB, hBr, (hid l hl B hB hBr).symm⟩

end Consensus.Goldilocks.AC

end

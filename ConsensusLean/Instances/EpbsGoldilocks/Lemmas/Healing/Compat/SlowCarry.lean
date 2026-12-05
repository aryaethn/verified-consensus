module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Slow-lock provenance and the first successor

The regular read counts a seat only if it holds a single ballot from that seat. If the
successor view's held names relay back to the reader (as themselves or equivocations),
that seat cannot equivocate in the successor view either. This matters because a wildcard
scores for the competing branch too: preserving just the score for the majority branch
does not suffice. -/

public section

namespace Consensus.EpbsGoldilocks

/-- A slow source lies below the confirmation of its honest regular writer. An optimistic
write cannot account for it, even if its target has since moved to an ancestor. -/
theorem slowSource_regularRead {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {σ : Nat} {l : Lock} {n : Nat} (hl : SourceLock r σ l n) (hf : l.fast = false) :
    ∃ v j q x, j < n ∧ RegularRead r v j q l.slot x ∧ RunExtends r l.target x := by
  obtain ⟨v, j, q, x, hw, hopt⟩ := sourceLock_writer hv hl
  obtain ⟨hjn, hj, hvj, hq, hslot, -, hconf, hx⟩ := writtenBy_iff.mp hw
  rcases Compat.confirms_iff.mp hconf with ⟨hreg, hget⟩ | ⟨hkind, -⟩
  · exact ⟨v, j, q, x, hjn, regularRead_iff.mpr ⟨hj, hvj, hq, hreg, hslot, hslot ▸ hget⟩, hx⟩
  · exact (Bool.false_ne_true (hf.symm.trans (hopt hkind))).elim

/-- The slot preceding a clean slow source's slot starts after GST. The first reset
signature must be after the reset cut: before then its height would be in the snapshot. -/
theorem slowSource_prevSlot_after_gst {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {g aR z : Time} {u σ : Nat}
    (hD : DrainedAt ep r g aR u z) (hσ : (aR / (4 * r.1.ΔAC)).toNat + ep.k + 5 ≤ σ)
    {l : Lock} {n : Nat} (hl : SourceLock r σ l n) :
    1 ≤ l.slot ∧ g ≤ 4 * r.1.ΔAC * (l.slot - 1 : Nat) := by
  obtain ⟨v, j, a, hv, hs, hh, hj⟩ := hD.2.2.2.1.2.1.1
  have ha : resetCut r g < aR := by
    by_contra! h
    have ht : evtTime r j ≤ resetCut r g := hj ▸ h
    have hv' : r.2.point.HonestAt v (resetCut r g) := by
      rwa [max_eq_left ht] at hv
    have := signed_height_le_at_resetCut hv' hs ht
    omega
  let d := 4 * r.1.ΔAC
  have hd : 0 < d := Int.mul_pos (by decide) r.1.ΔAC_pos
  have hcut : d * ((g / d).toNat + 3 : Nat) ≤ aR := (resetCut_eq g).symm.trans_le ha.le
  have hfloor : (g / d).toNat + 3 ≤ (aR / d).toNat := by
    have h : ((g / d).toNat + 3 : Nat) ≤ (aR / d : Int) := by
      apply (Int.le_ediv_iff_mul_le hd).2
      rwa [mul_comm]
    exact_mod_cast Int.toNat_le_toNat h
  change (aR / d).toNat + ep.k + 5 ≤ σ at hσ
  have hls := hl.slot_ge
  refine ⟨by omega, (g_le_floor g d hd).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact_mod_cast (show (g / d).toNat + 3 ≤ l.slot - 1 by omega)

open Classical in
/-- The supporters of a regular majority give a strict majority of unique supporters in
the successor view. The backward relay accounts for all held names, including merged ones.
`p` is evaluated in the reader's frame and `q` in the voter's. -/
theorem regularMajority_successor_cover {n : Nat} {α : Type} (R M : Declaration n α)
    (p q : α → Prop) (hRM : ∀ a ∈ R.support, HoldsOrEquivocates M a)
    (hMR : ∀ a ∈ M.held, HoldsOrEquivocates R a)
    (hSupport : ∀ a ∈ R.support, p a.target → a ∈ M.held → a ∈ M.support ∧ q a.target)
    (hR : R.participants.card < 2 * R.score p) :
    ∃ S : Finset (Fin n), M.participants.card < 2 * S.card ∧
      ∀ k ∈ S, ∃ a ∈ M.held, a.signer = k ∧ a ∈ M.support ∧ q a.target ∧
        ∀ b ∈ M.held, b.signer = k → b = a := by
  classical
  have relay {D : Declaration n α} {a : Ballot n α} (ha : HoldsOrEquivocates D a) :
      a.signer ∈ D.participants ∧
      ((D.held.filter fun b => b.signer = a.signer).card ≤ 1 → a ∈ D.held) := by
    rcases holdsOrEquivocates_iff.mp ha with h | ⟨b, hb, c, hc, hbc, -, -, hba, hca, -⟩
    · exact ⟨Finset.mem_image.mpr ⟨a, h, rfl⟩, fun _ => h⟩
    · refine ⟨Finset.mem_image.mpr ⟨b, hb, hba⟩, fun h => ?_⟩
      exact (hbc (Finset.card_le_one.mp h b (Finset.mem_filter.mpr ⟨hb, hba⟩)
        c (Finset.mem_filter.mpr ⟨hc, hca⟩))).elim
  have hpart : M.participants ⊆ R.participants := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact (relay (hMR a ha)).1
  let S := R.participants.filter fun k =>
    let own := R.held.filter fun a => a.signer = k
    if 1 < own.card then false = true else ∃ a ∈ own, a ∈ R.support ∧ p a.target
  refine ⟨S, (Finset.card_le_card hpart).trans_lt hR, fun k hk => ?_⟩
  have hs := (Finset.mem_filter.mp hk).2
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hsize
  obtain ⟨a, haOwn, hSa, hpa⟩ := hs
  obtain ⟨ha, rfl⟩ := Finset.mem_filter.mp haOwn
  have huniq : ∀ b ∈ M.held, b.signer = a.signer → b = a := by
    intro b hb hba
    have hc : (R.held.filter fun c => c.signer = b.signer).card ≤ 1 := by
      rw [hba]; omega
    exact Finset.card_le_one.mp (Nat.le_of_not_gt hsize)
      b (Finset.mem_filter.mpr ⟨(relay (hMR b hb)).2 hc, hba⟩) a
      (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  have haM : a ∈ M.held := by
    apply (relay (hRM a hSa)).2
    exact Finset.card_le_one.mpr fun b hb c hc =>
      (huniq b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).trans
        (huniq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2).symm
  obtain ⟨hMa, hqa⟩ := hSupport a hSa hpa haM
  exact ⟨a, haM, rfl, hMa, hqa, huniq⟩

end Consensus.EpbsGoldilocks

end

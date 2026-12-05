module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.JointCarry

/-! # The cast-finalized split for slow carry -/

public section

namespace Consensus.EpbsGoldilocks

open Family in
/-- Split on the finalized block actually used by the cast. If it already extends
the confirmation, the ballot carries the source; otherwise it is below the
confirmation, as required for successor support relay. -/
theorem slowCarry_castFinalized_split {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {b : HeadVote (Fintype.card V)} {j : Nat}
    {Q : Tally (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j)
    (hQb : Q.emittedHead = some b) (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time)
    {P X : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r)
    (hPX : Goldilocks.Anc (HonestBlocks r) P X)
    (hComp : ∀ F ∈ HonestBlocks r, F.root = Q.frame.F.root →
      Goldilocks.Anc (HonestBlocks r) X F ∨ Goldilocks.Anc (HonestBlocks r) F X) :
    BallotAbove r P.root b ∨ ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
      F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F X := by
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have ht : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
    simp only [Model.Run.cutTime, he]
    exact ht
  have hsub := store_subset_honestBlocks hv (emittedAt_lt_length hv hb) (ht ▸ hHon)
  have hcoh := heldBlocks_coherent hv hnc
  obtain ⟨st, hr, -, hst, -, hStore, -⟩ := castStore_of_cast hQ hQb
  have hFroot : st.F.root = Q.frame.F.root := by rw [hst]; rfl
  have hFm := hStore (Goldilocks.Store.cache_invariants _ _ _ _ hr).1
  have hFH := hsub hFm
  rcases hComp st.F hFH hFroot with hXF | hFX
  · exact Or.inl (ballotAbove_of_le_castF hv hQ hQb hHon hst hStore hP (hPX.trans hXF))
  · right
    intro F hFmem hFr
    have hEq : F = st.F := hcoh.1 (honestBlocks_subset_held (hsub hFmem))
      (honestBlocks_subset_held hFH) (hFr.trans hFroot.symm)
    exact hEq ▸ hFX

open Family in
/-- The post-reset attestation sources determine the finalized side of the carry split,
without assuming the cast already holds the source beacon. -/
theorem slowCarry_castFinalized_of_sources {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    (hf : (r.2.point.faultCount r.2.horizon : ℚ) < 1 / 3 * Fintype.card V) {H : Nat}
    {S : Lock → Nat → Prop} (hA : AttSourcedByLock r S H)
    {P : Beacon (Fintype.card V)} (hP : P ∈ HonestBlocks r) (hHigh : HighAt r H P.root)
    {j : Nat} {b : HeadVote (Fintype.card V)} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r (r.2.key b.signer) j) (hQb : Q.emittedHead = some b)
    (hHon : r.2.point.HonestAt (r.2.key b.signer) Q.time)
    (hLines : ∀ l n, n ≤ j → S l n → RootsComparable r l.target.root P.root) :
    BallotAbove r P.root b ∨ ∀ F ∈ (Reads.atCut r (r.2.key b.signer) (j + 1)).node.fg.tree,
      F.root = Q.frame.F.root → Goldilocks.Anc (HonestBlocks r) F P := by
  apply slowCarry_castFinalized_split hv hnc hQ hQb hHon hP (X := P) .refl
  intro F hF hFr
  obtain ⟨x, i, hi, hx, X, hX, hXr, hXh⟩ := highAt_iff.mp hHigh
  have hcoh := heldBlocks_coherent hv hnc
  have hXP := hcoh.1 (FGProjection.RunCuts.mem_heldBlocks.mpr ⟨x, i, hX⟩)
    (honestBlocks_subset_held hP) hXr
  subst X
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hQ, hQb, hHon⟩
  have hj := emittedAt_lt_length hv hb
  have ht : r.2.cutTime (j + 1) = Q.time := by
    obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
    simpa only [Model.Run.cutTime, he] using ht
  obtain ⟨st, hr, -, hs, -, hsub, -⟩ := castStore_of_cast hQ hQb
  have hFs : st.F ∈ HonestBlocks r := store_subset_honestBlocks hv hj (ht ▸ hHon)
    (hsub (Goldilocks.Store.cache_invariants _ _ _ _ hr).1)
  have hrs : st.F.root = Q.frame.F.root := by rw [hs]; rfl
  have hEq := hcoh.1 (honestBlocks_subset_held hFs) (honestBlocks_subset_held hF)
    (hrs.trans hFr.symm)
  rw [← hEq]
  exact castFinalized_comparable hv hnc hf hA hi hx hX hXh hj (ht ▸ hHon) hr hsub hLines

end Consensus.EpbsGoldilocks

end

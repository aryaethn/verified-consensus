module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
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

end Consensus.EpbsGoldilocks

end

module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun

/-! # Counted provenance of every source lock (`RefinedCountedBefore` for `SourceLock`)

`refinedCountedBefore_of_run` covers the fast (joint) locks: their writers count a committee
quorum, which the committee fault bound makes contain an honest ballot. A slow lock is written by
`AC.regular` (Spec/AC.lean:243-262) below a regular confirmation, a majority of the read's
participants, not of the committee: an honest supporter needs every honest awake ballot of the
slot in the read and an honest majority of the awake committee, as stock's clean results do
(Goldilocks/Lemmas/Growing/Obligations/Healthy/CurrentSources.lean:126-150, `ResultAt` covers).
That synchrony fact is the named input `RegularCounted`; from it every source lock, fast or slow,
has counted refined provenance. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Named input: an honest regular read after the GST has an honest supporter.** A regular
read of slot `s` by a node honest after the read, of a slot after `g` whose relay deadline is by
`z`, holds in its support a ballot of slot `s` above its confirmation, emitted by an honest node at
an event no later than the read. -/
def RegularCounted (r : (epbsSystem ep V).Run) (g z : Time) : Prop :=
  ∀ v i q s x, RegularRead r v i q s x → g ≤ 4 * r.1.ΔAC * s →
    4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
    ∃ a j, j ≤ i ∧ a ∈ q.heads.support ∧ EmittedAt r a j ∧ a.slot = s ∧
      Extends q.frame x a.target

theorem regularCounted_iff {g z : Time} : RegularCounted r g z ↔
    ∀ v i q s x, RegularRead r v i q s x → g ≤ 4 * r.1.ΔAC * s →
      4 * r.1.ΔAC * s + 3 * r.1.ΔAC ≤ z →
      ∃ a j, j ≤ i ∧ a ∈ q.heads.support ∧ EmittedAt r a j ∧ a.slot = s ∧
        Extends q.frame x a.target := Iff.rfl

/-- **Every source lock has counted refined provenance**: the joint locks by the committee fault
bound, the slow ones by `RegularCounted` at their writing read. -/
theorem refinedCountedBefore_sourceLock (hv : (epbsSystem ep V).Valid r) {σ : Nat}
    (hF : CommitteeHonestHalf r σ) {g z : Time} (hRC : RegularCounted r g z)
    (hg : ∀ l n, SourceLock r σ l n → g ≤ 4 * r.1.ΔAC * l.slot)
    (hz : ∀ l n, SourceLock r σ l n → 4 * r.1.ΔAC * l.slot + 3 * r.1.ΔAC ≤ z) :
    RefinedCountedBefore r (SourceLock r σ) := by
  rw [refinedCountedBefore_iff]
  intro l n h
  by_cases hf : l.fast = true
  · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n (h.joint_of_fast hf)
  rcases sourceLock_iff.mp h with hj | ⟨hn, v, hvn, hl, -⟩
  · exact refinedCountedBefore_iff.mp (refinedCountedBefore_of_run hv hF) l n hj
  have hsub := store_subset_honestBlocks hv hn hvn
  obtain ⟨R, hR, hRr⟩ := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r v n)).2.2.1 l hl
  obtain ⟨w, j, q, x, hW, hko⟩ := lock_writer_atCut hv hn hvn hl
  obtain ⟨hjn, hj, hwj, hq, hqs, -, hc, hx⟩ := writtenBy_iff.mp hW
  have hreg : RegularRead r w j q l.slot x := by
    rcases Compat.confirms_iff.mp hc with ⟨hk, hconf⟩ | ⟨hk, -⟩
    · exact regularRead_iff.mpr ⟨hj, hwj, hq, hk, hqs, hqs ▸ hconf⟩
    · exact (hf (hko hk)).elim
  obtain ⟨a, j', hj'j, -, ha, has, hxa⟩ := hRC w j q l.slot x hreg (hg l n h) (hz l n h)
  exact ⟨⟨R, hsub hR, hRr⟩, a, j', by omega, ha, has,
    runExtends_trans hx (runExtends_of_tally hv hj hwj hq hxa)⟩

end Consensus.EpbsGoldilocks

end

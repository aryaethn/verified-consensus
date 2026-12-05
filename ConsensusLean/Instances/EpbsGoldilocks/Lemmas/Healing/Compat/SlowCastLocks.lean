module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlotRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticSupporter
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # Locks above the slow source label in a successor walk -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

private theorem castNode {v : V} {j : Nat}
    {Q : Tally (Fintype.card V)} (hQ : Q ∈ Reads.talliesAt r v j)
    {e} (he : r.2.events[j]? = some e) : e.node = v := by
  by_contra hn
  have h := (atCut_succ_other (r := r) v (i := j) fun _ he' => by
    cases he.symm.trans he'
    exact hn).1
  unfold Reads.talliesAt at hQ
  dsimp only at hQ
  rw [h, Nat.sub_self, List.take_zero, List.reverse_nil] at hQ
  exact List.not_mem_nil hQ

/-- A pre-cast lock at or above the HEAD's slot is comparable with the slow source
if the earlier counted ballots of those slots are comparable. The actual cast's
own ballot is absent from the pre-cast pool and cannot witness this comparison. -/
theorem slowCarry_higherCastLock_comparable (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {P : Node}
    {v : V} {j : Nat} {b : HeadVote (Fintype.card V)} {Q : Tally (Fintype.card V)}
    (hQ : Q ∈ Reads.talliesAt r v j) (hQb : Q.emittedHead = some b) (hkey : r.2.key b.signer = v)
    (hHon : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    (hF : CommitteeHonestHalf r b.slot)
    (hLine : ∀ a jc, jc < j → EmittedAt r a jc →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      b.slot ≤ a.slot → NodesComparable r P a.target)
    {A : State (Fintype.card V)} (hOwn : ∀ t, (b, t) ∉ A.heads)
    {l : Lock} (hsl : b.slot ≤ l.slot)
    (hOrigin :
      (∃ l₀ ∈ (Reads.atCut r v j).node.ac.locks, l₀.slot = l.slot ∧
        LocalExtends (Reads.atCut r v (j + 1)) l.target l₀.target) ∨
      ∃ q ∈ Reads.talliesAt r v j, q.slot = l.slot ∧
        (∃ x, Compat.Confirms (params (Reads.atCut r v j)) q x ∧
          LocalExtends (Reads.atCut r v (j + 1)) l.target x) ∧
        ∀ c ∈ q.heads.support, ∃ t, (c, t) ∈ A.heads) : NodesComparable r P l.target := by
  classical
  obtain ⟨e, he, ht⟩ := cast_event r hv hQ hQb
  have hj : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he).1
  have hcut : r.2.cutTime (j + 1) = Q.time := by
    simp only [Model.Run.cutTime, he]; exact ht
  have hjH : r.2.cutTime (j + 1) ≤ r.2.horizon := by
    rw [hcut, ← ht]
    exact (hv.in_horizon e (List.mem_of_getElem? he)).2
  have hb : EmittedAt r b j := emittedAt_iff.mpr ⟨Q, hkey ▸ hQ, hQb, hkey ▸ hcut ▸ hHon⟩
  have hΔ := r.1.ΔAC_pos
  obtain ⟨-, htev, hlo, hhi⟩ := head_cast_sends hv hQ hQb
  have hsub := store_subset_honestBlocks hv hj hHon
  have hroot := (Goldilocks.Store.cache_invariants _ _ _ _
    (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1).1
  have below {x} (hx : LocalExtends (Reads.atCut r v (j + 1)) l.target x)
      (h : NodesComparable r P x) : NodesComparable r P l.target := by
    have hext := runExtends_of_local hsub (hsub hroot) hx
    rcases nodesComparable_iff.mp h with h | h
    · exact nodesComparable_of_common hv hnc h hext
    · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hext h))
  rcases hOrigin with ⟨l₀, hl₀, hls, hlx⟩ | ⟨q, hq, hqs, ⟨x, hx, hlx⟩, hpool⟩
  · apply below hlx
    have hvj : r.2.point.HonestAt v (r.2.cutTime j) :=
      fun h => hHon (r.2.point.faultyAt_mono (cutTime_le hv (Nat.le_succ j) hj) h)
    refine recentLock_comparable hv hnc hF hLine hj.le hvj ?_ hl₀ (hls ▸ hsl)
    intro k hk ev hev _ _
    have h := evtTime_le_evtTime hv hk.le hj
    rw [evtTime_of hev] at h
    push_cast
    linarith
  rcases Compat.confirms_iff.mp hx with ⟨hreg, -⟩ | ⟨hopt, -⟩
  · exfalso
    obtain ⟨-, -, -, hqt, B, hB, -⟩ := regular_event hv v hq hreg
    have hGate := (AC.regTally_iff.mp hB).1
    change q.time = 4 * r.1.ΔAC * ((q.slot + 1 : Nat) : Int) + 2 * r.1.ΔAC at hGate
    have hle := mul_le_mul_of_nonneg_left (show (b.slot : Int) ≤ q.slot by omega)
      (show 0 ≤ 4 * r.1.ΔAC by positivity)
    push_cast at hGate
    linarith
  · obtain ⟨hS3, hS⟩ := optimistic_quorum (L := Reads.atCut r v j) hopt hx
    have hEq : q.slot = b.slot := by
      have h := (AC.optTally_iff.mp (optimistic_event hv v hq hopt)).1
      obtain ⟨_, -, hs, -, -⟩ := walkInput_of_head_cast r hv hQ hQb
      rw [(tally_frame_retained r.2 hv v j hj q hq).1, hcut, ← hs] at h
      exact h
    have hFb := committeeHonestHalf_iff.mp hF b.slot le_rfl ((emittedAt_time hv hb).1.trans hjH)
    obtain ⟨a, k, hk, ha, has, hxa, haS, hah⟩ :=
      optimistic_supporter_emitted hv hj hHon hq hopt hjH (hEq ▸ hFb) hS3 hS
    apply below hlx
    have hab : a.slot = b.slot := has.trans hEq
    by_cases hlt : k < j
    · rcases nodesComparable_iff.mp (hLine a k hlt ha hah (emittedAt_seated hv ha)
        (hab ▸ le_rfl)) with hp | hp
      · exact nodesComparable_of_common hv hnc hp hxa
      · exact nodesComparable_iff.mpr (Or.inr (runExtends_trans hxa hp))
    · have hkj : k = j := by omega
      subst k
      obtain ⟨Qa, hQa, -, -⟩ := emittedAt_iff.mp ha
      have hka : r.2.key a.signer = v := (castNode hQa he).symm.trans (castNode hQ he)
      have hEq' := honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b j j ha hb
        (r.2.key.injective (hka.trans hkey.symm)) hab
      obtain ⟨t, hta⟩ := hpool a haS
      exact (hOwn t (hEq' ▸ hta)).elim

end Consensus.EpbsGoldilocks

end

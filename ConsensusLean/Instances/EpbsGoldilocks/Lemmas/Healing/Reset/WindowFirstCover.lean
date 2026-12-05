module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowFastVotes
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.StartPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastVoterCover
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposerSeats
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # The first-successor status cover for the window's written locks -/

public section

namespace Consensus.EpbsGoldilocks

open Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

set_option backward.isDefEq.respectTransparency false in
/-- The first successor's cast view covers the written lock's refined target. For a fast lock,
use the first transfer; for a slow lock, relay the regular writer's majority and carry support
down from its confirmation to the target. -/
theorem statusFirstCover_writtenAny (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {g z : Time} (hnet : NetService r g z)
    (hzH : z ≤ r.2.horizon)
    (hH : (epbsSystem ep V).Healthy (epbsProgress ep V).toExternal (epbsContract ep) g r)
    {σ : Nat} (hCH : CommitteeHonestHalf r σ) (_hσ1 : 1 ≤ σ)
    (hgσ : g ≤ 4 * r.1.ΔAC * (σ - 1 : Nat)) : StatusFirstCover r (WrittenAny r σ z) z := by
  refine statusFirstCover_of_count (statusFirstCount_iff.mpr ?_)
  intro L n hL _ c j hc hjz h1 hab q hq hqe hBf
  obtain ⟨P, hP, hPr⟩ := exists_of_ballotAbove hab
  obtain ⟨B, hB, hBr⟩ := hBf
  obtain ⟨A, hA⟩ := castState_of_tally hv hq hqe
  have hWI := (castState_iff.mp hA).2.2.2.2.2.2.1
  obtain ⟨aq, dq, hqd⟩ : ∃ aq dq, q.walkDomain = some (aq, dq) := by
    have hw := congrArg (fun l : List (Tally _) => l.head?.bind Tally.walkDomain) hWI
    unfold AC.walk at hw
    simp only [List.head?_cons, Option.bind_some] at hw
    exact ⟨_, _, hw.symm⟩
  have hM := (walk_head_eq hWI hqd).1
  have cut {p : Tally (Fintype.card V)}
      (hp : p ∈ Reads.talliesAt r (r.2.key c.signer) j) (hpc : p.emittedHead = some c) :
      r.2.cutTime (j + 1) = p.time := by
    obtain ⟨ev, hev, het⟩ := cast_event r hv hp hpc
    simp only [Model.Run.cutTime, hev]
    exact het
  have hqh : r.2.point.HonestAt (r.2.key c.signer) q.time := by
    obtain ⟨p, hp, hpc, hph⟩ := emittedAt_iff.mp hc
    rwa [← cut hq hqe, cut hp hpc]
  obtain ⟨⟨w, k, R, x, hW, hko, hFW⟩, hσL, hn, hnz⟩ := hL
  have hgσ' : g ≤ 4 * r.1.ΔAC * σ := by
    exact hgσ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le σ 1)
      (by have := r.1.ΔAC_pos; positivity))
  have hgL : g ≤ 4 * r.1.ΔAC * L.slot := by
    exact hgσ'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hσL)
      (by have := r.1.ΔAC_pos; positivity))
  have hrs := restarts_le_of_healthy hv hH hgL w k
  left
  by_cases hf : L.fast = true
  · obtain ⟨S, -, hS, hcount⟩ := first_transfer_cover_of_service hv hnc hnet hzH hCH hgσ'
      hσL hn hnz hW hFW hf hrs hP hPr hc hjz h1 hq hqe hqh hA hB (hBr.trans hPr.symm)
    rw [← hM] at hS hcount
    exact ⟨S, hS, hcount⟩
  obtain ⟨hkn, hkl, hwh, hR, hRs, -, hconf, hLx⟩ := writtenBy_iff.mp hW
  have hk : R.kind = .regular := by
    rcases Compat.confirms_iff.mp hconf with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact hk
    · exact (hf (hko hk)).elim
  have hRR := regularRead_of_confirms hkl hwh hR hk hRs hconf
  have hkz : evtTime r k ≤ z := (cutTime_le hv (Nat.succ_le_of_lt hkn) hn).trans hnz
  obtain ⟨S, hPart, -, hSm⟩ := regular_score_cover_at_including_genesis hv hnc hnet hRR hkz
    hgL hrs (f := x) .refl hLx hP hPr hc hjz h1 hq hqe hqh hA hB (hBr.trans hPr.symm)
  rw [← hM] at hPart hSm
  have hSsub : S ⊆ q.heads.participants := fun k hk =>
    let ⟨a, ha, hak, _⟩ := hSm k hk
    Finset.mem_image.mpr ⟨a, ha, hak⟩
  refine ⟨S, fun k hk => ?_, ?_⟩
  · obtain ⟨a, ha, hak, has, hext, -⟩ := hSm k hk
    exact ⟨hSsub hk, Or.inr ⟨a, ha, hak, has, hext⟩⟩
  · refine (Finset.card_le_card (t := q.heads.participants \ S) fun k hk => ?_).trans_lt ?_
    · obtain ⟨hkp, hko⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_sdiff.mpr ⟨hkp, fun hkS => ?_⟩
      rcases hko with h | h
      · exact h hkS
      · obtain ⟨a, -, -, -, -, hu⟩ := hSm k hkS
        exact (not_lt_of_ge (signer_filter_card_le_one _ k a hu)) h
    · have := Finset.card_sdiff_of_subset hSsub
      omega

end Consensus.EpbsGoldilocks

end

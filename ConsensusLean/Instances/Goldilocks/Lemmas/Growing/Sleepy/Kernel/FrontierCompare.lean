module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.FamilyMembers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Compare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Origin-frontier extension over selected execution facts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel
open AC (ACParams Payload Vote)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {ini}

theorem same_label_compatible_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {C C' : (goldilocksNode sp).Blk} {s : Nat}
    (hs₀ : σ₀ ≤ s) (ha : a ≤ sp.ts s) (hC : OriginWithin tr H C s b)
    (hC' : OriginWithin tr H C' s b) :
    Compatible (tr.HonestBlocksAt H) C C' := by
  have svc : AC.Growing.ServiceWindowBefore H (tr.HonestBlocksAt H) a b tr.projAC :=
    ⟨hsync.message, hsync.acRelay⟩
  obtain ⟨x, i, CV, hx, hi, hR | hO⟩ := originWithin_iff.1 hC <;>
    obtain ⟨y, k, DV, hy, hk, hR' | hO'⟩ := originWithin_iff.1 hC'
  · exact result_result_compatible_at hac svc ha hx hy hR hR' hi hk
  · exact result_optimistic_compatible_at hac hKB.hP hKB.hsize svc ha hx hy hR hO' hi
  · exact (result_optimistic_compatible_at hac hKB.hP hKB.hsize svc ha hy hx hR' hO hk).symm
  · have timing {x : Fin sp.n} {q : Nat} {B : (goldilocksNode sp).Blk} {BV : Set (Vote sp.n)}
        (h : AC.OptimisticLockAt tr.projAC x q s B BV) :
        sp.ts s ≤ tr.time q ∧ tr.time q < sp.ts s + 2 * sp.Δ := by
      obtain ⟨ell, A, _, hslot, hsel, _⟩ := h
      subst hslot
      exact ⟨(AC.ts_le_iff_le_slot sp (run.time_nonneg q) _).2 le_rfl,
        AC.optimisticSelect_time_lt hsel⟩
    obtain ⟨ht0, ht2⟩ := timing hO
    obtain ⟨_, ht2'⟩ := timing hO'
    have hf := hBK.twoK s (max (tr.time i) (tr.time k)) hs₀
      (ht0.trans (le_max_left _ _)) (max_le hi hk) (max_le ht2.le ht2'.le)
    rw [hKB.hsize s] at hf
    exact optimistic_sources_compatible_at hac hKB.hP hKB.hsize hx hy hf hO hO'

theorem compatible_of_voteExtends (coherent : Coherent (tr.HonestBlocksAt H)) {v : Vote sp.n}
    {C C' : (goldilocksNode sp).Blk} (h : AC.VoteExtends (tr.HonestBlocksAt H) v C)
    (h' : AC.VoteExtends (tr.HonestBlocksAt H) v C') :
    Compatible (tr.HonestBlocksAt H) C C' := by
  obtain ⟨Hd, hHd, hHdr, hC⟩ := h
  obtain ⟨Hd', hHd', hHd'r, hC'⟩ := h'
  obtain rfl : Hd = Hd' := coherent.1 hHd hHd' (hHdr.trans hHd'r.symm)
  exact Anc.total coherent hC hC'

theorem origins_below_succ_at
    (run : Goldilocks.Growing.GoldilocksRunWith law labels proposer dg H tr ini)
    (calendar : TickCalendar labels)
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (coherent : Coherent (tr.HonestBlocksAt H))
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    {a κ ΔF : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {g : Time} {rL rO s : Nat} (hs : σ₀ ≤ s)
    (ha : a ≤ sp.ts s)
    (hP : HealedOriginsBelow tr H g rL rO s b) (hV : HealedVotesBelow tr H g rL rO s b) :
    HealedOriginsBelow tr H g rL rO (s + 1) b := by
  rw [healedOriginsBelow_iff] at hP ⊢
  have hnew : ∀ C C' j, j < s → HealedOrigin tr H g rL rO C s b →
      HealedOrigin tr H g rL rO C' j b → Compatible (tr.HonestBlocksAt H) C C' := by
    intro C C' j hj hC hC'
    obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨x, i, e, hv, hib, hes, Hd, hHd, hHdr, hOH⟩ :=
      honest_supporter_at run calendar hac hKB hsync hBK hs ha hO
    exact compatible_of_voteExtends coherent ⟨Hd, hHd, hHdr, hCO.trans hOH⟩
      (healedVotesBelow_iff.1 hV C' j hC' x i e hv hib (by omega) (by omega))
  intro C j C' j' hj hj' hC hC'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact hP C j C' j' hj hj' hC hC'
  · exact Or.symm (hnew C' C j hj hC' hC)
  · exact hnew C C' j' hj' hC hC'
  · obtain ⟨O, hO, hCO⟩ := healed_below_origin_at run hac hC
    obtain ⟨O', hO', hC'O'⟩ := healed_below_origin_at run hac hC'
    rcases same_label_compatible_at run hac hKB hsync hBK hs ha hO hO' with h | h
    · exact Anc.total coherent (hCO.trans h) hC'O'
    · exact Anc.total coherent hCO (hC'O'.trans h)

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end

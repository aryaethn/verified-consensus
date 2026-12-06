module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.SlowVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.FastVotes
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Pivot.FoundationSources
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.SlowLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.ResultStoredLocks

public section

/-! # Older live locks compared with a clean result prefix

Lock provenance is read on the voter's own prefix. Each recovered writer is honest at its
write, and the result's supporter is transported back only to its actual voting cut.
-/

namespace Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a b : Time}
variable {hold : Time}

/-- Every older live stored lock compares with a clean raw-result prefix. -/
theorem result_prefix_stored_locks_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {x y : Fin sp.n} {r s i : Nat} (hx : x ∈ H (tr.time r)) (hy : y ∈ H (tr.time i))
    {B C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hres : AC.ResultAt tr.projAC x r s C CV) (hBC : Anc (tr.HonestBlocksAt H) B C)
    (hs : cleanLabel sp a + 2 * sp.k + 1 ≤ s) (hrb : tr.time r ≤ b) (hib : tr.time i ≤ b)
    (hi : s + 1 ≤ sp.slot (tr.time i)) :
    ∀ l ∈ (tr.projAC.state y i).locks,
      sp.slot (tr.time i) ≤ l.slot + sp.k → l.slot ≤ s →
      ∀ Y ∈ tr.HonestBlocksAt H, Y.root = l.block → Compatible (tr.HonestBlocksAt H) Y B := by
  have hm := hp.run.time_mono
  have hU := Compose.Growing.honest_blocks_coherent hp.run hp.noColl
  have hclean : cleanLabel sp a + sp.k + 2 ≤ s := by
    have := sp.two_le_k
    omega
  have hts := hp.clean_window_timing_at hclean s (by
    have := sp.two_le_k
    omega)
  apply AC.Growing.result_prefix_stored_locks_of_sources
    (Compose.Growing.goldilocks_ac_projection_from hp.run hp.noColl) hy hib hBC hi
  · intro n hn hns q D hyq hqb hsource
    have hclean : cleanLabel sp a + sp.k + 2 ≤ n := by omega
    obtain ⟨z, hz, j, hjr, e, ⟨ell, hcast⟩, _, hes, Hd, hHd, he, hCH⟩ :=
      ProposalImpl.result_supporter_at hp hx hres .refl hrb hts
    have hzj := hp.run.antitone (hm hjr.le) hz
    have hjb := (hm hjr.le).trans hrb
    have hv : AC.VoteExtends (tr.HonestBlocksAt H) e.msg D := by
      rcases hsource with ⟨CV', hfast⟩ | hslow
      · exact hp.fast_source_votes_before_at hyq hfast hclean hqb j hjb z hzj ell e
          hcast (by omega)
      · exact hp.slow_source_votes_before_at hyq hslow hclean hqb j hjb z hzj ell e
          hcast (by omega)
    obtain ⟨Hd', hHd', he', hDH⟩ := hv
    obtain rfl : Hd' = Hd := hU.1 hHd' hHd (he'.trans he.symm)
    exact AC.anc_total hU hCH hDH
  · intro q O CV' hyq hqb hO
    exact hp.result_source_compatible_at hx hyq hres hO hrb hqb hts

end Consensus.Goldilocks.Healing.Growing.ResetPremisesUpTo

end

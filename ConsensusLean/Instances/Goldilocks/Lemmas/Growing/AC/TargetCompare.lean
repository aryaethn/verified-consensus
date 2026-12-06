module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later

/-! # Target comparison from an AC fast lock

Earlier honest vote support compares a target with every ancestor of a later
fast lock. The honest-block universe is unchanged when taking the writer prefix.
-/

public section
namespace Consensus.Goldilocks.AC.Growing

/-- A later fast lock and its ancestor are compatible with a target supported
by every earlier honest vote above the target label. -/
theorem target_compatible_fast_lock
    {sp : ACParams} {FGP : Type} {tr : GTrace sp FGP}
    {H : Time → Set (Fin sp.n)} {U : Set (Blk sp.n FGP)}
    {proposer : Nat → Fin sp.n} {ini : Fin sp.n → ACState sp.n}
    (hac : ACRun proposer tr H U ini)
    {K : CommitteeDict sp.n} (hP : CommitteePAt K tr H)
    {x : Fin sp.n} {r m i l : Nat} {B O D : Blk sp.n FGP}
    {CV : Set (Vote sp.n)} (hx : x ∈ H (tr.time r))
    (hfl : FastLockAt tr x r m D CV) (hOD : Anc U O D)
    (hri : r < i) (hlm : l < m)
    (hf : 2 * (K.committee m ∩ (H (tr.time r))ᶜ).ncard < sp.committeeSize)
    (hsupport : ∀ z q e, q < i → z ∈ H (tr.time q) →
      VoteAt tr z q e → l < e.msg.slot → VoteExtends U e.msg B) :
    Compatible U B O := by
  have hr := hac.upTo (hac.localRun.time_nonneg r)
  have hcomp := fastLock_compatible_of_votes hr K
    (CommitteePAt.upTo hac.localRun.time_mono hac.localRun.antitone hP (tr.time r)) hx hri
    ((upTo_fastLockAt hac.localRun.time_mono).mpr ⟨le_rfl, hfl⟩) hf (B := B) (by
      intro z hz q hq e hv hs
      obtain ⟨hqt, hv⟩ := upTo_voteAt.mp hv
      exact hsupport z q e hq (hac.localRun.antitone hqt hz) hv (by omega))
  rcases hcomp with hDB | hBD
  · exact Or.inr (hOD.trans hDB)
  · exact anc_total hac.localRun.coherent hBD hOD

end Consensus.Goldilocks.AC.Growing
end

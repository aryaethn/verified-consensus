module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedCount
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transfer

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  (D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini)

include D

/-- A selected honest slot vote precedes every cut in the next slot. -/
theorem vote_cut_lt_with
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) {s : Nat} (hes : e.msg.slot = s)
    {i : Nat} (hi : sp.ts ((s + 1 : Nat) : Int) ≤ tr.time i) :
    tr.time j < sp.ts ((s + 1 : Nat) : Int) ∧ j < i := by
  exact SleepyKernel.vote_cut_lt D.acRun hv hes hi

/-- The selected committee tick supplies enough still-honest voters at one
charge cut; no fixed-population FG budget is used. -/
theorem faults_lt_voters_with
    {b : Time} {σ₀ : Nat} (hBK : CommitteeBoundsFrom tr H D.K σ₀ b)
    {s : Nat} {d : Time} (hs : σ₀ ≤ s) (h1 : sp.ts s + sp.Δ ≤ d)
    (hdb : d ≤ b) (h6 : d ≤ sp.ts s + 6 * sp.Δ) :
    (D.K.committee s ∩ (H d)ᶜ).ncard < (VotersAt tr H s d).ncard := by
  exact SleepyKernel.faults_lt_voters D.hrun D.calendar D.acRun D.facts hBK hs h1 hdb h6

end Consensus.Goldilocks.Compose.Growing

end

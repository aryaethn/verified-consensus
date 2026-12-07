module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.SelectedInvariant

public section

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload)

variable {sp : ACParams} {ι : Type} {Kfg : QuorumFamily ι sp.n}
  {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {horizon : Time}
  {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)} {proposer : Nat → Fin sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}
  {D : OutageLockPremisesWith Kfg law labels horizon tr H proposer dg ini}

/-- Restricting the cut bound preserves every bounded selected observation. -/
theorem OutageLockInvWith.mono {i k : Nat} (h : OutageLockInvWith D i) (hk : k ≤ i) :
    OutageLockInvWith D k where
  votes x k' hk' := h.votes x k' (by omega)
  late x k' hk' := h.late x k' (by omega)
  results y k' hk' := h.results y k' (by omega)
  locks y k' t hk' := h.locks y k' t (by omega)
  sources y k' hk' := h.sources y k' (by omega)
  caches y k' t hk' := h.caches y k' t (by omega)
  viable y k' t hk' := h.viable y k' t (by omega)
  protPrev x hx c ell hu hb k' hck hk' := h.protPrev x hx c ell hu hb k' hck (by omega)
  protCover x hx c ell hu hb k' hck hk' := h.protCover x hx c ell hu hb k' hck (by omega)

end Consensus.Goldilocks.Compose.Growing

end

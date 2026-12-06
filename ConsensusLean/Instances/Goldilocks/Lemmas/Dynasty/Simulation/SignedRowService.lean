module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueAdmission
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Own publication supplies actual local processing in the publishing event. -/
theorem released_attestation_processed (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} (hs : rho.SendsAt v i t)
    {a : FG.Att (Fintype.card V)}
    (ha : attObj (binding := S.vote) a ∈ rho.releasesAt i) :
    ∃ k, nativeCutMap S P rho hn i ≤ k ∧ k < nativeCutMap S P rho hn (i + 1) ∧
      (projectedTrace S P rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S P rho hn).time k = t := by
  rcases hs with he | ⟨o, he⟩
  · exact tick_released_attestation_admitted S P rho hn hv he ha
  · exact delivery_released_attestation_admitted S P rho hn hv he ha

/-- Network holding supplies service without an extra self-admission premise:
own releases and receipts both have real native processing witnesses. -/
theorem held_attestation_deliveredBy_native (hv : rho.ExecutionValid)
    {w : V} {r : Nat}
    {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[r]? = some e) {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d τ ΔF : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    (hd : d < e.time) (hdeadline : d < τ + ΔF) :
    (projectedTrace S P rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S P rho hn r) τ ΔF a := by
  apply held_attestation_deliveredBy S P rho hn hv he hwf hh hd hdeadline
  intro j hj u hu hs ho
  obtain ⟨k, _, hk, hp, ht⟩ := released_attestation_processed S P rho hn hv hs ho
  exact ⟨k, hk.trans_le (nativeCutMap_mono S P rho hn hj), hp,
    ht.symm ▸ hu.trans_lt hdeadline⟩

/-- Real publication and the raw network contract provide signed-row service.
Only the network's start, horizon, awake interval and deadline budget remain. -/
theorem publication_attestation_deliveredBy_native (hv : rho.ExecutionValid)
    {dl dlF : Time → Time} {cut : Time}
    (hnet : rho.log.Delivers rho.point dl dlF cut)
    {v w : V} {a : FG.Att (Fintype.card V)} {s b τ ΔF : Time}
    (hrel : rho.releases v (attObj (binding := S.vote) a) s)
    (hs : rho.point.HonestAt v s)
    (hrow : rho.log.fgAtt (attObj (binding := S.vote) a)) (hwf : a.WellFormed)
    (hsb : s ≤ b) (hcut : dlF b ≤ cut) (hhor : dlF b ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (dlF b)) (hawake : rho.point.AwakeOnClosed w b (dlF b))
    {r : Nat}
    {e : Model.Event V (protoOf (compiled (AsChainShape.goldilocks S P)) E).Object}
    (he : rho.events[r]? = some e) (hread : dlF b < e.time)
    (hdeadline : dlF b < τ + ΔF) :
    (projectedTrace S P rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S P rho hn r) τ ΔF a := by
  exact held_attestation_deliveredBy_native S P rho hn hv he hwf
    (hnet.fgAtts v _ s hrel hs hrow w b hsb hcut hhor hh hawake) hread hdeadline

end Consensus.Goldilocks.Dynasty.Simulation

end

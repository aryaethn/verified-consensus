module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.QueueAdmission
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldTick
import ConsensusLean.Lemmas.Tactic.Linarith

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Own publication supplies actual local processing in the publishing event. -/
theorem released_attestation_processed (hv : rho.ExecutionValid)
    {v : V} {i : Nat} {t : Time} (hs : rho.SendsAt v i t)
    {a : FG.Att (Fintype.card V)}
    (ha : attObj (binding := S.vote) a ∈ rho.releasesAt i) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  rcases hs with he | ⟨o, he⟩
  · exact tick_released_attestation_admitted S epochOf rho hn hv he ha
  · exact delivery_released_attestation_admitted S epochOf rho hn hv he ha

/-- A held row has a real processing cut strictly before a later reader.
The original processing clock is bounded by the holding time, including self releases. -/
theorem held_attestation_processed_before_reader (hv : rho.ExecutionValid)
    {w : V} {j : Nat} {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : d < (projectedTrace S epochOf rho hn).time j) :
    ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k ≤ d := by
  have hr := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, he, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hd : d < e.time := by
    simpa only [projectedTrace_time, hjt] using hread
  obtain ⟨i, hir, u, hud, hs | hrecv⟩ := held_before_origin S epochOf rho hv he hh hd
  · obtain ⟨k, _, hk, hp, ht⟩ := released_attestation_processed S epochOf rho hn hv hs.1 hs.2
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir).trans ?_), hp, ?_⟩
    · rw [hj]; exact Nat.le_add_right _ _
    · exact ht ▸ hud
  · obtain ⟨k, _, hk, hp, ht⟩ := received_attestation_processAt S epochOf rho hn hrecv hwf
    refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn hir).trans ?_), hp, ?_⟩
    · rw [hj]; exact Nat.le_add_right _ _
    · rw [ht]
      exact (now_le_event S epochOf rho hn hv w hrecv).trans hud

/-- PSync's half-open delivery interval preserves a non-strict reader deadline.
Its integer holding bound is one earlier, so processing is strictly before the reader cut. -/
theorem publication_attestation_processed_before_reader_psync (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {v w : V} {a : FG.Att (Fintype.card V)} {s b : Time}
    (hrel : rho.releases v (attObj (binding := S.vote) a) s)
    (hs : rho.point.HonestAt v s)
    (hrow : rho.log.fgAtt (attObj (binding := S.vote) a)) (hwf : a.WellFormed)
    (hsb : s ≤ b)
    (hhor : max b g + E.ΔFG - 1 ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (max b g + E.ΔFG - 1))
    (hawake : rho.point.AwakeOnClosed w b (max b g + E.ΔFG - 1))
    {j : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : max b g + E.ΔFG ≤ (projectedTrace S epochOf rho hn).time j) :
    ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k < max b g + E.ΔFG := by
  have hheld := hnet.fgAtts v _ s hrel hs hrow w b hsb hhor hhor hh hawake
  have hheld' : rho.log.Held rho.point w (attObj (binding := S.vote) a)
      (max b g + E.ΔFG - 1) := hheld
  obtain ⟨k, hk, hp, ht⟩ := held_attestation_processed_before_reader S epochOf rho hn hv
    hwf hheld' hreader (by linarith)
  exact ⟨k, hk, hp, by linarith⟩

/-- Actual signing, a permitted release opportunity and the healthy interval
produce processing before an actual reader, with a non-strict network budget. -/
theorem signed_attestation_processed_before_reader_psync (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    {y : Fin (Fintype.card V)} {i : Nat} {a : FG.Att (Fintype.card V)}
    (hsign : (projectedTrace S epochOf rho hn).SignAt y i a)
    (hwf : a.WellFormed) (hrow : rho.log.fgAtt (attObj (binding := S.vote) a))
    {b : Time} (hb : b ≤ rho.horizon)
    (hsource : rho.point.HonestAt (rho.key y) b)
    (hsourceAwake : ∀ t, (projectedTrace S epochOf rho hn).time i ≤ t → t ≤ b →
      E.awake (rho.key y) t = true)
    (hgap : ∃ t, (projectedTrace S epochOf rho hn).time i ≤ t ∧ t ≤ b ∧
      S.release (pubOf E) y t = true)
    {w : V} (hhor : max b g + E.ΔFG - 1 ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (max b g + E.ΔFG - 1))
    (hawake : rho.point.AwakeOnClosed w b (max b g + E.ΔFG - 1))
    {j : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : max b g + E.ΔFG ≤ (projectedTrace S epochOf rho hn).time j) :
    ∃ k < j, (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k < max b g + E.ΔFG := by
  obtain ⟨u, hub, hrelease⟩ := projectedTrace_sign_released_by_bound S epochOf rho hn hv
    hsign hb hsource hsourceAwake hgap
  exact publication_attestation_processed_before_reader_psync S epochOf rho hn hv hnet
    hrelease (fun hf => hsource (rho.faultyAt_mono hub hf)) hrow hwf hub
    hhor hh hawake hreader hread

/-- Network holding supplies service without an extra self-admission premise:
own releases and receipts both have real native processing witnesses. -/
theorem held_attestation_deliveredBy_native (hv : rho.ExecutionValid)
    {w : V} {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d τ ΔF : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    (hd : d < e.time) (hdeadline : d < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S epochOf rho hn r) τ ΔF a := by
  apply held_attestation_deliveredBy S epochOf rho hn hv he hwf hh hd hdeadline
  intro j hj u hu hs ho
  obtain ⟨k, _, hk, hp, ht⟩ := released_attestation_processed S epochOf rho hn hv hs ho
  exact ⟨k, hk.trans_le (nativeCutMap_mono S epochOf rho hn hj), hp,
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
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) (hread : dlF b < e.time)
    (hdeadline : dlF b < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S epochOf rho hn r) τ ΔF a := by
  exact held_attestation_deliveredBy_native S epochOf rho hn hv he hwf
    (hnet.fgAtts v _ s hrel hs hrow w b hsb hcut hhor hh hawake) hread hdeadline

/-- A real reader call consumes native signed-row service at its own index,
not merely at the start of its enclosing engine event. -/
theorem held_attestation_before_reader (hv : rho.ExecutionValid)
    {w : V} {j : Nat} {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d τ ΔF : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : d < (projectedTrace S epochOf rho hn).time j)
    (hdeadline : d < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w) j τ ΔF a := by
  have hr := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, he, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hd : d < e.time := by
    simpa only [projectedTrace_time, hjt] using hread
  obtain ⟨k, hk, hp, ht⟩ := held_attestation_deliveredBy_native S epochOf rho hn hv he hwf
    hh hd hdeadline
  exact ⟨k, hk.trans (hj ▸ Nat.le_add_right _ _), hp, ht⟩

/-- Publication service reaches an actual native reader call, including calls
strictly inside its engine event, without a self-admission supplier. -/
theorem publication_attestation_before_reader (hv : rho.ExecutionValid)
    {dl dlF : Time → Time} {cut : Time}
    (hnet : rho.log.Delivers rho.point dl dlF cut)
    {v w : V} {a : FG.Att (Fintype.card V)} {s b τ ΔF : Time}
    (hrel : rho.releases v (attObj (binding := S.vote) a) s)
    (hs : rho.point.HonestAt v s)
    (hrow : rho.log.fgAtt (attObj (binding := S.vote) a)) (hwf : a.WellFormed)
    (hsb : s ≤ b) (hcut : dlF b ≤ cut) (hhor : dlF b ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (dlF b)) (hawake : rho.point.AwakeOnClosed w b (dlF b))
    {j : Nat} {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey w) j c)
    (hread : dlF b < (projectedTrace S epochOf rho hn).time j)
    (hdeadline : dlF b < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w) j τ ΔF a := by
  exact held_attestation_before_reader S epochOf rho hn hv hwf
    (hnet.fgAtts v _ s hrel hs hrow w b hsb hcut hhor hh hawake)
    hreader hread hdeadline

end Consensus.Goldilocks.Dynasty.Simulation

end

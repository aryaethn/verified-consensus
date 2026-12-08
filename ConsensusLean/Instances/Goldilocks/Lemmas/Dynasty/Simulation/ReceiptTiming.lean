module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MessageReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Valid delivery schedules retain the receipt time in the native pre-store.
This equality, rather than only an upper bound, preserves service lower bounds. -/
theorem receipt_clock_eq (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) :
    (stateAt S epochOf rho hn v i).envelope.now = t := by
  rw [now_eq_lastClock]
  exact lastClock_of_deliver S epochOf rho hv v he

/-- A native message receipt preserves both service-time bounds. In particular
the processing lower bound is not inferred from network holding alone. -/
theorem received_message_between (hv : rho.ExecutionValid) {v : V} {i r : Nat}
    {o : Wire (Fintype.card V) S.vote} {t lo d : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote (stateAt S epochOf rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.message m))
    (hir : i < r) (hlo : lo ≤ t) (htd : t < d) :
    ∃ k < nativeCutMap S epochOf rho hn r, lo ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S epochOf rho hn).time k < d := by
  obtain ⟨k, _, hk, hp, ht⟩ := received_message_processAt S epochOf rho hn he hd
  rw [receipt_clock_eq S epochOf rho hn hv he] at ht
  exact ⟨k, hk.trans_le (nativeCutMap_mono S epochOf rho hn hir), ht.symm ▸ hlo, hp,
    ht.symm ▸ htd⟩

/-- Signed-row processing happens at the receipt time itself, not just at some
unrelated earlier time before the deadline. No ancestry or freshness is needed. -/
theorem received_attestation_time (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {a : FG.Att (Fintype.card V)} {t : Time}
    (he : rho.events[i]? = some (.deliver v (attObj (binding := S.vote) a) t))
    (hwf : a.WellFormed) :
    ∃ k, nativeCutMap S epochOf rho hn i ≤ k ∧ k < nativeCutMap S epochOf rho hn (i + 1) ∧
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k = t := by
  obtain ⟨k, hk, hk', hp, ht⟩ := received_attestation_processAt S epochOf rho hn he hwf
  exact ⟨k, hk, hk', hp, ht.trans (receipt_clock_eq S epochOf rho hn hv he)⟩

/-- Strictly earlier network clocks give strictly earlier engine events,
including the delivery/tick ordering at equal times. -/
theorem event_before_of_time_lt (hv : rho.ExecutionValid) {i r : Nat}
    {e f : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) (hf : rho.events[r]? = some f)
    (ht : e.time < f.time) : i < r := by
  by_contra h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with h | h
  · subst i
    cases Option.some.inj (he.symm.trans hf)
    exact (lt_irrefl _ ht).elim
  · have ho := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hf he h
    exact (not_lt_of_ge (ho.elim le_of_lt (fun h => h.1.le)) ht).elim

/-- Message service reaches an actual reader call, preserving the source
lower bound and the strict deadline at the processing cut itself. -/
theorem received_message_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {o : Wire (Fintype.card V) S.vote} {t τ : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote (stateAt S epochOf rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.message m))
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (nativeACTrace S epochOf rho hn).CallAt (rho.ownKey v) j l)
    (htime : t < (nativeACTrace S epochOf rho hn).time j)
    (hsource : τ ≤ t) (hbudget : t < τ + (S.params (pubOf E) hn).Δ) :
    ∃ k ≤ j, τ ≤ (nativeACTrace S epochOf rho hn).time k ∧
      (nativeACTrace S epochOf rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S epochOf rho hn).time k < (nativeACTrace S epochOf rho hn).deadline
        (rho.ownKey v) k τ := by
  have hr := (nativeACTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, her, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hir : i < r := event_before_of_time_lt S epochOf rho hv he her (by
    simpa only [nativeACTrace_time_eq, hjt, Model.Event.time] using htime)
  obtain ⟨k, hk, hlo, hp, hhi⟩ := received_message_between S epochOf rho hn hv he hd hir
    hsource hbudget
  refine ⟨k, hk.le.trans (hj ▸ Nat.le_add_right _ _), hlo, hp, hhi.trans_le ?_⟩
  unfold ACTrace.deadline
  cases (nativeACTrace S epochOf rho hn).lastWake (rho.ownKey v) k with
  | bot => exact le_rfl
  | coe w => exact add_le_add (le_max_left τ w) le_rfl

/-- Signed-row receipt also transports to an actual reader call. Earlier
processing is allowed; its own deadline remains strict after transport. -/
theorem received_attestation_before_reader (hv : rho.ExecutionValid)
    {v : V} {i j : Nat} {t τ ΔF : Time} {a : FG.Att (Fintype.card V)}
    (he : rho.events[i]? = some (.deliver v (attObj (binding := S.vote) a) t))
    (hwf : a.WellFormed) {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hreader : (projectedTrace S epochOf rho hn).CallAt (rho.ownKey v) j c)
    (htime : t < (projectedTrace S epochOf rho hn).time j)
    (hbudget : t < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey v) j τ ΔF a := by
  have hr := (projectedTrace_callAt S epochOf rho hn _ _ _).mp hreader
  obtain ⟨r, q, e, her, hj, hjt, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hr.2
  have hir : i < r := event_before_of_time_lt S epochOf rho hv he her (by
    simpa only [projectedTrace_time, hjt, Model.Event.time] using htime)
  obtain ⟨k, _, hk, hp, ht⟩ := received_attestation_time S epochOf rho hn hv he hwf
  refine ⟨k, (hk.trans_le (nativeCutMap_mono S epochOf rho hn hir)).le.trans
    (hj ▸ Nat.le_add_right _ _), hp, ?_⟩
  exact (ht ▸ hbudget).trans_le (RunTrace.self_add_le_deadline _ _ _ _ _)

end Consensus.Goldilocks.Dynasty.Simulation

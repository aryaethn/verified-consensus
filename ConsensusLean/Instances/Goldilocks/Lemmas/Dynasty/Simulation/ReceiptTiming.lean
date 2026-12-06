module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ReceiptService
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.MessageReceipt
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- Valid delivery schedules retain the receipt time in the native pre-store.
This equality, rather than only an upper bound, preserves service lower bounds. -/
theorem receipt_clock_eq (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {o : Wire (Fintype.card V) S.vote} {t : Time}
    (he : rho.events[i]? = some (.deliver v o t)) :
    (stateAt S P rho hn v i).envelope.now = t := by
  rw [now_eq_lastClock]
  exact lastClock_of_deliver S P rho hv v he

/-- A native message receipt preserves both service-time bounds. In particular
the processing lower bound is not inferred from network holding alone. -/
theorem received_message_between (hv : rho.ExecutionValid) {v : V} {i r : Nat}
    {o : Wire (Fintype.card V) S.vote} {t lo d : Time}
    (he : rho.events[i]? = some (.deliver v o t)) {m : AC.Vote (Fintype.card V)}
    (hd : Goldilocks.NodeAsChainShape.canonEvent
      (wireCodec (S.params (pubOf E) hn) S.vote (stateAt S P rho hn v i).envelope.voteIO)
      (Model.digests rho.hash o) o = some (.message m))
    (hir : i < r) (hlo : lo ≤ t) (htd : t < d) :
    ∃ k < nativeCutMap S P rho hn r, lo ≤ (nativeACTrace S P rho hn).time k ∧
      (nativeACTrace S P rho hn).ProcessAt (rho.ownKey v) k m ∧
      (nativeACTrace S P rho hn).time k < d := by
  obtain ⟨k, _, hk, hp, ht⟩ := received_message_processAt S P rho hn he hd
  rw [receipt_clock_eq S P rho hn hv he] at ht
  exact ⟨k, hk.trans_le (nativeCutMap_mono S P rho hn hir), ht.symm ▸ hlo, hp,
    ht.symm ▸ htd⟩

/-- Signed-row processing happens at the receipt time itself, not just at some
unrelated earlier time before the deadline. No ancestry or freshness is needed. -/
theorem received_attestation_time (hv : rho.ExecutionValid) {v : V} {i : Nat}
    {a : FG.Att (Fintype.card V)} {t : Time}
    (he : rho.events[i]? = some (.deliver v (attObj (binding := S.vote) a) t))
    (hwf : a.WellFormed) :
    ∃ k, nativeCutMap S P rho hn i ≤ k ∧ k < nativeCutMap S P rho hn (i + 1) ∧
      (projectedTrace S P rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S P rho hn).time k = t := by
  obtain ⟨k, hk, hk', hp, ht⟩ := received_attestation_processAt S P rho hn he hwf
  exact ⟨k, hk, hk', hp, ht.trans (receipt_clock_eq S P rho hn hv he)⟩

end Consensus.Goldilocks.Dynasty.Simulation

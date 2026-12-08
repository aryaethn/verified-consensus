module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.PSync
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Service
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Generic.CorrectLocal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.CatchProjection

public section

/-! # Receiver-scoped service from post-stop service under growing faults

`receiverServiceAfterAt_of_postStop`: on any Goldilocks run, post-stop service gives the
  receiver-scoped service of the AC projection; its AC acceptance relay is derived from the node
  relay (`acBlock_prev`, `accept_next`). -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape Blocks Generic
open Consensus.Model (pubOf)

section Run

open AC (ACParams)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Post-stop service on a Goldilocks run under any on-block law with paired event labels
gives every receiver honest at its call strict processing and acceptance relay on the AC
projection. Senders need be honest only at their source cuts. -/
theorem receiverServiceAfterAt_of_postStopWith {law : OnBlockLaw sp.toParams (AC.Payload sp.n)}
    {labels : RunTrace.EventLabels (goldilocksNode sp)} {ini}
    (hp : Compose.EventPairing labels)
    (h : Growing.GoldilocksRunWith law labels proposer dg H tr ini) {g : Time}
    (hs : PostStopService tr H g) (y : Fin sp.n) :
    Compose.Growing.ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC := by
  refine ⟨fun x i m hx hsa j ℓ hy hc hdl => ?_,
    fun x i B hx hacc j ℓ hy hc hdl hanc => ?_⟩
  · obtain ⟨ℓ₀, hc₀, hm⟩ := hsa
    have hsa' : tr.SendOrAdmitAt x i m := ⟨ℓ₀, Compose.projAC_callAt.mp hc₀, by
      rw [Compose.Growing.SleepyKernel.projAC_state_at h hx] at hm
      exact hm⟩
    have hc := Compose.projAC_callAt.mp hc
    obtain ⟨k, hkj, htk, hp, hlt⟩ := hs.message x i m hx hsa' y j hy ⟨_, hc⟩
      (by rw [← Compose.projAC_deadline]; exact hdl)
    refine ⟨k, hkj, htk, ?_, by rw [Compose.projAC_deadline]; exact hlt⟩
    rcases hp with ⟨ℓ', hc', hm'⟩ | ⟨ℓ', hc', hm'⟩
    · exact ⟨ℓ', Compose.projAC_callAt.mpr hc', Or.inl hm'⟩
    · exact ⟨ℓ', Compose.projAC_callAt.mpr hc', Or.inr hm'⟩
  · apply acRelayAt_of_trace h.antitone h.time_mono
      (fun hy hc hb => Compose.Growing.SleepyKernel.acBlock_prev_at hp h hy hc hb)
      (fun hy hc => Compose.Growing.SleepyKernel.accept_next_at hp h hy hc)
      (fun hy hc => by rw [(h.cutLaw _ _ _ (Compose.projAC_callAt.mp hc) hy).1]; rfl)
      (σ := max (tr.time i) g) hx hacc hy hc hanc
    intro k hki hx' hk hj hF
    rw [← hki]
    exact hs.relay x k B hx' hk y j hy hj
      (by rw [hki, ← Compose.projAC_deadline]; exact hdl) hF

/-- `receiverServiceAfterAt_of_postStopWith` for the stock law and labels. -/
theorem receiverServiceAfterAt_of_postStop {ini}
    (h : Growing.GoldilocksRun proposer dg H tr ini) {g : Time}
    (hs : PostStopService tr H g) (y : Fin sp.n) :
    Compose.Growing.ReceiverServiceAfterAt H (tr.HonestBlocksAt H) g y tr.projAC :=
  receiverServiceAfterAt_of_postStopWith Compose.stock_eventPairing h hs y

end Run

end Consensus.Goldilocks.Simulation

end

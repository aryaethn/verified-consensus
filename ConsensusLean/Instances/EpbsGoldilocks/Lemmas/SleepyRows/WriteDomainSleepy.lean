module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadDomainProof
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReady

/-! # The write domain of the earlier read on the Sleepy path

`WriteDomain r y j₀ q x` for the earlier read `x = confirmedReadAtCut r y i` of a reader ready at
`i`, whose record at `i` it selected at `(j₀, q)`: at every AC entry of the selection's event
from `q` on, `x` is in the walk domain of the call's erased frame for every payload-grown state.
This is `readDomainAlong_of_sleepy_le` at the selection's event (from the selection entry on), the
domain's FULL clause carried to grown payloads (`readyPayload_mono`). It needs `x` below the
record, `x` not the record at FULL, and the floor after the event not covering `x` (when FG
finalizes past `x` within the event, `x` leaves the later frames; that case is handled by the
lock consumer). No drained run. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The walk domain only grows with the payload. -/
theorem domain_of_growsPayload {sp : Goldilocks.AC.ACParams} {A A' : State sp.n}
    {Φ : Frame sp.n} {S : Set (Beacon sp.n)} {x : Node} (h : AC.domain sp A Φ S x)
    (hA : AC.GrowsPayload A A') : AC.domain sp A' Φ S x := by
  obtain ⟨B, hB, hBr, hcase⟩ := h
  refine ⟨B, hB, hBr, hcase.imp id fun ⟨hr, hh⟩ => ⟨fun hf => ?_, hh⟩⟩
  exact readyPayload_mono (hr hf) (AC.growsPayload_iff.mp hA).1 (AC.growsPayload_iff.mp hA).2

/-- **The Sleepy write domain of the earlier read.** -/
theorem writeDomain_of_sleepy (hrun : SleepyRun r) (hfr : AnchoredFrames r)
    (hsafe : ∀ i x y, i ≤ r.2.events.length → EventWithin r i x → EventWithin r i y →
      CompatibleNodes r x y)
    {y : V} {i j₀ q s : Nat} (hi : ReadyCut r y i) (hj₀ : j₀ < i)
    (hS : SlottedConfirmation r y j₀ q s (Reads.atCut r y i).node.ac.latestConfirmed)
    (hxc : RunExtends r (confirmedReadAtCut r y i) (Reads.atCut r y i).node.ac.latestConfirmed)
    (hres : confirmedReadAtCut r y i ≠ (Reads.atCut r y i).node.ac.latestConfirmed ∨
      (confirmedReadAtCut r y i).status ≠ .full)
    (hnf : ¬ RunExtends r (confirmedReadAtCut r y i)
      ⟨(Reads.atCut r y (j₀ + 1)).node.fg.F.root, .pending⟩) :
    WriteDomain r y j₀ q (confirmedReadAtCut r y i) := by
  rw [writeDomain_iff]
  intro p' e' ℓ' hpp he hc _ _ _ _ _ A' hA'
  exact domain_of_growsPayload (readDomainAlong_of_sleepy_le hrun hfr hsafe y i i le_rfl hi hi
    j₀ q s hj₀ hS hxc hres j₀ le_rfl hj₀ hnf p' e' he (fun _ => hpp) ℓ' hc).2 hA'

end Consensus.EpbsGoldilocks

end

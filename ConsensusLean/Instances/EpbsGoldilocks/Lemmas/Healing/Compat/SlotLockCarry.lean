module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.OptimisticRead
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Sleepy
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OptimisticWriteLock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay

public section

namespace Consensus.EpbsGoldilocks

open Family Goldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- Carry a lock satisfying `P` through one logged AC call before the regular cutoff.
The off-committee HEAD attempt needs a live witness even though it emits no ballot. -/
theorem acEntry_slotLock_carry (hv : (epbsSystem ep V).Valid r) {y : V} {j p : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : ACLabel (epbsAC (params (Reads.atCut r y j)))} (hc : e.cut = .ac ℓ)
    (P : Lock → Prop) :
    let sp := params (Reads.atCut r y j)
    let t := evtTime r j
    let Φ := eraseFrame ℓ.frame
    t < sp.ts (sp.slot t) + 2 * sp.Δ →
    (∀ U, OptimisticInput e ℓ t U →
      ∃ q, Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some q ∧
        ∀ ex, sp.slot t + 2 ≤ ex → P ⟨q, sp.slot t, true, ex⟩) →
    (¬ e.acPre.mayHead (sp.slot t) → AC.joined sp (eraseState e.acPre) t →
      t ≤ sp.ts (sp.slot t) + sp.Δ → e.acPre.voted ≠ sp.slot t →
      ∀ A', AC.GrowsPayload (eraseState e.acPre) A' → (∃ l ∈ A'.locks, P l) →
        ∃ l ∈ AC.live sp A' Φ t, P l ∧ l.slot = sp.slot t) →
    (∃ l ∈ e.acPre.locks, P l) → ∃ l ∈ e.acPost.locks, P l := by
  intro sp t Φ ht hsel hclip hpre
  obtain ⟨self, hstep⟩ := eventLog_ac_step r hv (List.mem_of_getElem? he) hc
  have hpost := AC.lockP_step (A := e.acPre) (Ψ := ℓ.frame) (t := t) (P := P)
    self ht ℓ.call hpre (fun U hU q hq => by
      have hi : OptimisticInput e ℓ t U := Or.inr hU
      obtain ⟨q', hq', hP⟩ := hsel U hi
      obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
      exact hP) (by
      rw [hstep]
      intro h hh b hb
      exact hsel _ (Or.inl ⟨h, hh, b, hb, rfl⟩)) hclip
  rw [hstep] at hpost
  exact hpost

end Consensus.EpbsGoldilocks

end

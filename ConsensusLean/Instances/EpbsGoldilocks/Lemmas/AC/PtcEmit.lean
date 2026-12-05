module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.OwnEmit

public section

namespace Consensus.EpbsGoldilocks.AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams}

/-- A PTC emission comes from the reassessment tick. Its YES bit certifies a binding
envelope and a sample already in the inputs of that tick. -/
theorem ptc_of_tick_emit (A : State sp.n) (Φ : Frame sp.n) (t : Time) (self : Fin sp.n)
    {e : Em sp} {w : PtcVote sp.n} (he : e ∈ (tick sp A Φ t self).2)
    (hw : e.msg = .ptc w) :
    w.signer = self ∧ w.slot = sp.slot t ∧ t = sp.ts w.slot + 2 * sp.Δ ∧
      ∃ B, e.head.map (·.head) = some B ∧
        w.target.root = B.root ∧ w.target.digest = B.acPayload.bid.digest ∧
        (w.target.yes = true → ReadyPayload B A.holds A.sampled id) := by
  classical
  have hr : (regular sp A Φ t (sp.slot t - 1)).envelopes = A.envelopes ∧
      (regular sp A Φ t (sp.slot t - 1)).observations = A.observations := by
    unfold regular
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · unfold record
        split <;> exact ⟨rfl, rfl⟩
  let U := if sp.slot t = 0 then A else regular sp A Φ t (sp.slot t - 1)
  have hU : U.envelopes = A.envelopes ∧ U.observations = A.observations := by
    unfold U
    split
    · exact ⟨rfl, rfl⟩
    · exact hr
  unfold tick at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · obtain ⟨a, ha, _, _⟩ := Family.tryHead_emits' A Φ t self e he
    rw [hw] at ha
    cases ha
  split at he
  swap
  · cases he
  rename_i ht
  change e ∈ (if U.mayPtc (sp.slot t) ∧ U.sampledSlot ≠ sp.slot t then _ else (U, [])).2 at he
  split at he
  swap
  · cases he
  obtain rfl := List.mem_singleton.mp he
  cases hw
  dsimp only [payloadBallot]
  refine ⟨rfl, rfl, ht, _, rfl, rfl, rfl, ?_⟩
  intro hy
  obtain ⟨P, hP, hbind, hs⟩ := of_decide_eq_true hy
  refine ⟨P, ?_, hbind, ?_⟩
  · change U.holds P at hP
    simpa only [State.holds, hU.1] using hP
  · change U.sampled P at hs
    simpa only [State.sampled, hU.2] using hs

end Consensus.EpbsGoldilocks.AC

end

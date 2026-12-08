module
public import ConsensusLean.Instances.Goldilocks.Results.Statements.ForwardSecureModel
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Unforgeable
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Release
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.EngineSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Endpoint.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace

public section

/-! # Forward-secure keys: from the execution model to the node-level law

* `ForwardSecure.forward_secure_votes_of_model : ForwardSecureVotesOfModel`
  (`Results/Statements/ForwardSecureModel`). As `Simulation.simTraceAt_msg_unforgeable`, with the
  model's forward-secure unforgeability in place of `Unforgeable`: a vote the canonical node trace
  receives at cut `k` was delivered by an engine delivery at the cut's time `t` whose object
  contains the canonical vote object `voteObj m z` (`Simulation.msgCall_delivered`). At a committee
  binding that object is signed by `m.val` in the committee duty role of slot `m.slot`, whose
  deadline is the node deadline `voteDeadline` of `m.slot`; the validator honest at the earlier of
  `t` and the deadline released it at an earlier event at a time `t' ≤` the deadline
  (`Model.Run.ForwardUnforgeable`); that release is an own emission cut of the event
  (`Simulation.released_vote_cut_of`), at a time `≤ t'` (`Simulation.cutMap_time_le`). -/

namespace Consensus.Goldilocks.Simulation

open AsChainShape Shape
open Consensus.Model (pubOf)
open AC (Vote)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- **The forward-secure release of a received vote**, at a committee binding: a vote received at
cut `k` of the canonical node trace, whose validator is honest at the earlier of the cut's time and
the vote's deadline, was emitted by that validator at an earlier cut by the deadline. -/
theorem msgCall_emit_by_deadline (hv : rho.ExecutionValid)
    (hfu : rho.ForwardUnforgeable (ForwardSecure.voteRoleDeadline E))
    {kk : S.vote.Kind} (hkk : S.vote.participationKind = some kk)
    {y : Fin (Fintype.card V)} {k : Nat} {m : Vote (Fintype.card V)}
    (hc : (simTraceAt S rho hn).MsgCallAt y k m)
    (hhon : rho.key m.val ∉ rho.faultyAt (min ((simTraceAt S rho hn).time k)
      (Growing.voteDeadline (S.params (pubOf E) hn) m.slot))) :
    ∃ j < k, (simTraceAt S rho hn).time j ≤
        Growing.voteDeadline (S.params (pubOf E) hn) m.slot ∧
      (simTraceAt S rho hn).EmitAt m.val j m := by
  rw [simTraceAt_eq] at hc
  obtain ⟨i, v, o, t, he, ⟨z, hw⟩, hstart, htime⟩ := msgCall_delivered S rho hn hc
  rw [simTraceAt_eq, htime] at hhon
  -- the canonical vote object: signed by the validator in the committee duty role of its slot
  have hrole : (voteObj (binding := S.vote) m z).auth = .signed m.val (.duty m.slot kk) := by
    simp [voteObj, VoteBinding.voteRole, hkk, Model.Obj.auth]
  have hτ : ForwardSecure.voteRoleDeadline E (ShapeRole.duty (Kind := S.vote.Kind) m.slot kk) =
      some (Growing.voteDeadline (S.params (pubOf E) hn) m.slot) := rfl
  have hsign : rho.signerOf (voteObj (binding := S.vote) m z) = some (rho.key m.val) := rfl
  obtain ⟨j, t', hj, hs, ht'd, hb⟩ :=
    hfu i v o t he _ hw m.val (.duty m.slot kk) hrole _ hτ _ hsign hhon
  -- the release is an own emission cut of the event, at a time no later than the event's
  obtain ⟨q, hq, hem⟩ := released_vote_cut_of S rho hn hv hs (event_honest_zero S rho hv)
    (preNode_releasable_at S rho hn hv) hb
  rw [ownKey_key] at hem
  have hjlen : j + 1 ≤ rho.events.length := by
    rcases hs with h | ⟨_, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hqt := cutMap_time_le S rho hn hv hjlen q hq
  have hct : rho.cutTime (j + 1) = t' := by
    rcases hs with h | ⟨_, h⟩ <;> simp [Model.Run.cutTime, h, Model.Event.time]
  refine ⟨q, ?_, ?_, ?_⟩
  · exact hq.trans_le ((cutMap_mono S rho hn (Nat.succ_le_of_lt hj)).trans hstart)
  · rw [hct] at hqt
    exact hqt.trans ht'd
  · rwa [simTraceAt_eq]

end Consensus.Goldilocks.Simulation

namespace Consensus.Goldilocks.ForwardSecure

open AsChainShape Shape
open Consensus.Model (pubOf)

/-- **The model's forward-secure unforgeability gives the node-level law.** -/
theorem forward_secure_votes_of_model : ForwardSecureVotesOfModel := by
  intro S hS V _ _ E rho hn hv hfu y i m _ hc hm
  obtain ⟨kk, hkk⟩ := Option.ne_none_iff_exists'.mp hS
  rw [Simulation.mem_honestKeysAt_iff] at hm
  have hhor : (Simulation.simTraceAt S rho hn).time i ≤ rho.horizon := by
    have hl : (Simulation.simTraceAt S rho hn).label i ≠ none := by
      obtain ⟨_, ⟨_, hl⟩, _⟩ := hc
      rw [hl]; simp
    exact Simulation.simTraceAt_labelled_time_le S rho hn hv hl
  rw [min_eq_left ((min_le_left _ _).trans hhor)] at hm
  exact Simulation.msgCall_emit_by_deadline S rho hn hv hfu hkk hc hm

end Consensus.Goldilocks.ForwardSecure

end

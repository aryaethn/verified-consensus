module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.HeldRelease
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EnvelopeInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.EngineState
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (compiled (AsChainShape.goldilocks S P)) E)
  (hn : 1 ≤ Fintype.card V)

/-- The public-tick duty arms the held flush. Own-publication recording
cannot undo that flag. -/
theorem proposalPrefix_ticked (v : V) (i : Nat) (t : Time)
    (hsel : rho.ownKey v ∈ rho.sel .poll) :
    ((proposalPrefix S P rho v i t).st.1 hn).envelope.ticked = true := by
  rw [proposalPrefix_eq]
  change (((rho.dutyStep v _ (.pollPropose t.toNat)).1.st.1 hn).envelope.ticked) = true
  rw [dutyStep_pollPropose_state S P rho hn v _ _ hsel]

omit [DecidableEq V] in
/-- A scheduled proposal retains the release flag and the exact clock/key.
It may accept its own block, but it does not consume delayed signatures. -/
theorem proposeAt_flush_identity (v : V)
    (nd : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E)) t :
    let post := (rho.runDuties v nd ((skeleton (pubOf E) S.vote).proposeAt t)).1.st.1 hn
    (post.envelope.self, post.envelope.now, post.envelope.ticked) =
      ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now,
        (nd.st.1 hn).envelope.ticked) := by
  rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
    ⟨he, _⟩ | ⟨s, hs, he, _⟩
  · rw [he]; rfl
  · rw [he]
    change let post := ((rho.dutyStep v nd (.propose s hs)).1.st.1 hn)
      (post.envelope.self, post.envelope.now, post.envelope.ticked) = _
    rw (config := { transparency := .default }) [rho.dutyStep_eq]
    split
    · apply Model.releaseAll_invariant
        (fun st : (protoOf (compiled (AsChainShape.goldilocks S P)) E).State =>
          ((st.1 hn).envelope.self, (st.1 hn).envelope.now, (st.1 hn).envelope.ticked) =
            ((nd.st.1 hn).envelope.self, (nd.st.1 hn).envelope.now,
              (nd.st.1 hn).envelope.ticked)) rho.hash (rho.ownKey v)
      · intro st o hd _ h
        have hi := recordOwn_identity (st.1 hn) o hd
        have hs := congrArg Prod.fst hi
        have ht := congrArg Prod.snd hi
        dsimp only at hs ht
        rw (config := { transparency := .default })
          [hs, ht, recordOwn_ticked (st.1 hn) o hd]
        exact h
      · dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        dsimp only [AsChainShape.nodeOps]
        have hi := propose_identity (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) s
        have hs := congrArg Prod.fst hi
        have ht := congrArg Prod.snd hi
        dsimp only at hs ht
        rw [hs, ht, propose_ticked]
    · rfl

/-- At an enabled tick, a held own row is published either by an earlier
duty or by the first trailing poll after the public tick and proposal. -/
theorem tick_held_released (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S P rho hn v i).envelope.held)
    (hkey : a.val = rho.ownKey v)
    (hr : S.release (pubOf E) (rho.ownKey v) t = true) :
    attObj (binding := S.vote) a ∈ rho.releasesAt i := by
  let clk : Model.Node (protoOf (compiled (AsChainShape.goldilocks S P)) E) :=
    ⟨(protoOf (compiled (AsChainShape.goldilocks S P)) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let pre : List (protoOf (compiled (AsChainShape.goldilocks S P)) E).Duty :=
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
      (skeleton (pubOf E) S.vote).proposeAt t
  let mid := (rho.runDuties v clk pre).1
  have hsel := engine_poll_selected S P rho hv v
  have ht := (hv.in_horizon _ (List.mem_of_getElem? he)).1
  change 0 ≤ t at ht
  have hds : (protoOf (compiled (AsChainShape.goldilocks S P)) E).duties t =
      pre ++ [.poll t.toNat, .poll t.toNat] := by
    change (skeleton (pubOf E) S.vote).duties t = _
    dsimp only [pre]
    simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
    rfl
  have hi := proposeAt_flush_identity S P rho hn v (proposalPrefix S P rho v i t) t
  have hmid : (mid.st.1 hn).envelope.self = rho.ownKey v ∧
      (mid.st.1 hn).envelope.now = t ∧ (mid.st.1 hn).envelope.ticked = true := by
    have hm : mid = (rho.runDuties v (proposalPrefix S P rho v i t)
        ((skeleton (pubOf E) S.vote).proposeAt t)).1 := by
      dsimp only [mid, pre]
      rw (config := { transparency := .default })
        [rho.runDuties_append_fst]
      have hp := proposalPrefix_eq S P rho v i t
      change proposalPrefix S P rho v i t =
        (rho.runDuties v clk [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 at hp
      rw [hp]
      rfl
    rw [hm]
    have hs := congrArg Prod.fst hi
    have hn' := congrArg (fun x => x.2.1) hi
    have ht' := congrArg (fun x => x.2.2) hi
    dsimp only at hs hn' ht'
    refine ⟨hs.trans ?_, hn'.trans (proposalPrefix_now S P rho hn v i t),
      ht'.trans (proposalPrefix_ticked S P rho hn v i t hsel)⟩
    rw [proposalPrefix_eq]
    apply rho.runDuties_invariant (fun st => (st.1 hn).envelope.self = rho.ownKey v)
    · intro st d _ hk
      cases d with
      | act s k => exact hk
      | propose s hs =>
        dsimp only [protoOf, compiled, compile, withMempool, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (propose_identity _ _ _ s)).trans hk
      | pollPropose n =>
        dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (nodeTick_identity _ _ _)).trans hk
      | poll n =>
        dsimp only [protoOf, compiled, compile, AsChainShape.goldilocks,
          Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
        rw [dite_eq_left hn]
        exact (congrArg Prod.fst (pollBatch_identity _ _ (n : Time))).trans hk
    · intro st o hd _ hk
      exact (congrArg Prod.fst (recordOwn_identity (st.1 hn) o hd)).trans hk
    · exact self_eq_ownKey S P rho hn v i
  simp only [Model.Run.releasesAt, he]
  rw [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  apply List.mem_append_left
  rw [hds, rho.runDuties_append]
  rcases runDuties_held_or_released S P rho hn v hsel hkey pre clk ha with hh | hr'
  · apply List.mem_append_right
    rw (config := { transparency := .default }) [rho.runDuties_cons]
    apply List.mem_append_left
    apply poll_att_released S P rho hn v mid t.toNat hsel a hkey
    apply pollBatch_att_of_held
    · rw [hmid.1, hmid.2.1, hmid.2.2, hr]
      rfl
    · exact hh
  · exact List.mem_append_left _ hr'

end Consensus.Goldilocks.Dynasty.Simulation

end

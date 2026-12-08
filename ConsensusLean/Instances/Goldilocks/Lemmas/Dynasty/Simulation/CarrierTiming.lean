module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierRelease
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ScheduledPublication
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.ProposalPrefix
import ConsensusLean.Lemmas.Model.DutyFold

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Durable parent carriers survive the clock write and the actual leading
duties of the scheduled proposal, without extra execution assumptions. -/
theorem proposalPrefix_wrappersCover (v : V) (i : Nat) (t : Time) :
    WrappersCover ((proposalPrefix S epochOf rho v i t).st.1 hn) := by
  rw [proposalPrefix_eq]
  apply duties_wrappersCover S epochOf rho hn
  rw [wrappersCover_iff]
  have h := stateAt_wrappersCover S epochOf rho hn v i
  rw [wrappersCover_iff] at h
  exact h

omit [DecidableEq V] in
/-- Recording the single successful own candidate queues a carrier for the
exact accepted block. The following poll can publish that carrier. -/
theorem singleton_acceptance_pending
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (x : Fin (Fintype.card V)) (o : Wire (Fintype.card V) S.vote)
    (B : Blk (S.params (pubOf E) hn))
    (hcover : WrappersCover (nd.st.1 hn))
    (hr : Model.releasable nd.seen o = true)
    (hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).dependencies.ready
      (Model.closure nd.seen) o = true)
    (hc : .fg (.block B true) ∈ recordOwnCuts (nd.st.1 hn) o (Model.digests rho.hash o)) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      forwardObj (S.params (pubOf E) hn) (nd.st.1 hn).envelope.self
        (nd.st.1 hn).envelope.now p B ∈ pendingWrappers
          ((Model.releaseAll _ rho.hash x nd [o]).1.st.1 hn).envelope := by
  obtain ⟨p, hp⟩ := recordOwnCuts_acceptance_pending (nd.st.1 hn) o
    (Model.digests rho.hash o) B hcover hc
  refine ⟨p, ?_⟩
  rw (config := { transparency := .default }) [Model.releaseAll, hr, hd]
  simp only [Bool.and_self, ↓reduceIte]
  change _ ∈ pendingWrappers (AsChainShape.recordOwn (nd.st.1 hn) o
    (Model.digests rho.hash o)).envelope
  have hk := congrArg Prod.fst (recordOwn_identity (nd.st.1 hn) o (Model.digests rho.hash o))
  dsimp only at hk
  rw [pendingWrappers_eq, hk]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

omit [DecidableEq V] in
/-- The native selected proposal's singleton recording retains its exact
acceptance carrier in the duty poststate. -/
theorem proposal_duty_acceptance_pending (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (s : Nat) (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (o : Wire (Fintype.card V) S.vote) (B : Blk (S.params (pubOf E) hn))
    (hcand : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.propose s hs)).2 = [o])
    (hcover : WrappersCover (nd.st.1 hn))
    (hr : Model.releasable nd.seen o = true)
    (hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).dependencies.ready
      (Model.closure nd.seen) o = true)
    (hc : let acted := ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).act
        nd.st (.propose s hs)).1.1 hn
      .fg (.block B true) ∈ recordOwnCuts acted o (Model.digests rho.hash o)) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      forwardObj (S.params (pubOf E) hn) (nd.st.1 hn).envelope.self
        (nd.st.1 hn).envelope.now p B ∈ pendingWrappers
          ((rho.dutyStep v nd (.propose s hs)).1.st.1 hn).envelope := by
  let acted : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
        (.propose s hs)).1,
      nd.seen⟩
  have hact : acted.st.1 hn = (NodeAsChainShape.propose
      (wireCodec (S.params (pubOf E) hn) S.vote (nd.st.1 hn).envelope.voteIO)
      (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E))) (nd.st.1 hn) s).1 := by
    dsimp only [acted, protoOf, compiled, compile, withMempool,
      Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
      Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  have hcover' : WrappersCover (acted.st.1 hn) := by
    rw [hact]
    exact wrappersCover_propose _ _ _ s hcover
  obtain ⟨p, hp⟩ := singleton_acceptance_pending S epochOf rho hn acted (rho.ownKey v) o B
    hcover' hr hd hc
  have hi := propose_identity (nd.st.1 hn) (S.sign (pubOf E)) (S.release (pubOf E)) s
  have hk := congrArg Prod.fst hi
  have ht := congrArg Prod.snd hi
  dsimp only at hk ht
  rw [hact, hk, ht] at hp
  refine ⟨p, ?_⟩
  rw (config := { transparency := .default }) [rho.dutyStep_eq,
    ite_eq_left (show rho.ownKey v ∈ rho.sel
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
          (.propose s hs))
          from hsel),
    hcand]
  exact hp

/-- A ready canonical carrier at an actual tick's poll prefix is published at
that tick, including carriers queued by earlier duties of the same event. -/
theorem pending_carrier_tick_released (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t)) (u : Nat)
    (pre post : List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).Duty)
    (hschedule : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).duties t =
      pre ++ .poll u :: post)
    {o : Wire (Fintype.card V) S.vote}
    (ho : let nd := (rho.runDuties v
        ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
          (rho.stateBefore i v).seen⟩ pre).1
      o ∈ pendingWrappers (nd.st.1 hn).envelope) :
    rho.releases v o t := by
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
      (rho.stateBefore i v).st t (Model.mempool rho.inbox v t),
      (rho.stateBefore i v).seen⟩
  let nd := (rho.runDuties v clk pre).1
  have hclk : ForwardInventory S epochOf hn clk := by
    rw [forwardInventory_iff, wrappersAccounted_iff, pendingWrappers_eq]
    have h := (forwardInventory_iff S epochOf hn _).mp
      (engine_forwardInventory S epochOf rho hn v i)
    rw [wrappersAccounted_iff, pendingWrappers_eq] at h
    exact h
  have hqclk : ForwardQueueCanonical (clk.st.1 hn).envelope := by
    rw [forwardQueueCanonical_iff]
    have h := stateAt_forwardQueueCanonical S epochOf rho hn v i
    rw [forwardQueueCanonical_iff] at h
    exact h
  have hkclk : (clk.st.1 hn).envelope.self = rho.ownKey v := self_eq_ownKey S epochOf rho hn v i
  have hk : (nd.st.1 hn).envelope.self = rho.ownKey v :=
    (duties_self S epochOf rho hn v clk pre).trans hkclk
  have hc := duties_forwardQueueCanonical S epochOf rho hn v clk pre hqclk
  have hr := ((forwardInventory_iff S epochOf hn nd).mp
    (duties_forwardInventory S epochOf rho hn v clk pre hkclk hqclk hclk)).2
  have hshape := pending_forwardQueueCanonical (nd.st.1 hn).envelope hc
  rw [hk] at hshape
  have hpub := dutyStep_poll_pending S epochOf rho hn v nd u
    (engine_poll_selected S epochOf rho hv v) hk hr hshape o ho
  refine ⟨i, Or.inl he, ?_⟩
  simp only [Model.Run.releasesAt, he]
  rw (config := { transparency := .default })
    [rho.tick_of_awake _ v t (hv.tick_awake v t (List.mem_of_getElem? he))]
  change o ∈ (rho.runDuties v clk _).2 ++ _
  apply List.mem_append_left
  rw [hschedule, rho.runDuties_append]
  apply List.mem_append_right
  rw (config := { transparency := .default }) [rho.runDuties_cons]
  exact List.mem_append_left _ hpub

/-- A wrapper queued by the scheduled proposal is released by its first
trailing poll at that same slot time, with no extra network-delay interval. -/
theorem scheduled_proposal_carrier_released (hv : rho.ExecutionValid)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    {o : Wire (Fintype.card V) S.vote}
    (ho : o ∈ pendingWrappers
      ((rho.dutyStep v (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s))
        (.propose s hs)).1.st.1 hn).envelope) :
    rho.releases v o ((S.params (pubOf E) hn).ts s) := by
  let t := (S.params (pubOf E) hn).ts s
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat, .propose s hs] ++
        .poll t.toNat :: [.poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  apply pending_carrier_tick_released S epochOf rho hn hv he t.toNat
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat, .propose s hs]
    [.poll t.toNat] hd
  dsimp only
  rw (config := { transparency := .default }) [show
    ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat, .propose s hs] :
      List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Duty) =
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++ [.propose s hs] from rfl,
    rho.runDuties_append_fst]
  rw (config := { transparency := .default }) [rho.runDuties_cons, rho.runDuties_nil]
  simpa only [proposalPrefix_eq] using ho

/-- Successful recording at the actual scheduled proposal produces a signed
carrier for that exact block, published without waiting for another tick. -/
theorem scheduled_recording_carrier_released (hv : rho.ExecutionValid)
    {v : V} {i s : Nat} (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (o : Wire (Fintype.card V) S.vote) (B : Blk (S.params (pubOf E) hn))
    (hcand : rho.signedCandidate v (.propose s hs)
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act
        (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st
        (.propose s hs)).2 = [o])
    (hr : Model.releasable
      (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).seen o = true)
    (hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).dependencies.ready
      (Model.closure (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).seen)
        o = true)
    (hc : let acted := ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E).act
        (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st
        (.propose s hs)).1.1 hn
      .fg (.block B true) ∈ recordOwnCuts acted o (Model.digests rho.hash o)) :
    ∃ p : Option (Wire (Fintype.card V) S.vote),
      rho.releases v (forwardObj (S.params (pubOf E) hn) (rho.ownKey v)
        ((S.params (pubOf E) hn).ts s) p B) ((S.params (pubOf E) hn).ts s) := by
  obtain ⟨p, hp⟩ := proposal_duty_acceptance_pending S epochOf rho hn v _ s hs hsel o B
    hcand (proposalPrefix_wrappersCover S epochOf rho hn v i _) hr hd hc
  have hk : ((proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.1
      hn).envelope.self =
      rho.ownKey v := by
    rw [proposalPrefix_eq, duties_self]
    exact self_eq_ownKey S epochOf rho hn v i
  rw [hk, proposalPrefix_now S epochOf rho hn] at hp
  exact ⟨p, scheduled_proposal_carrier_released S epochOf rho hn hv hs he hp⟩

end Consensus.Goldilocks.Dynasty.Simulation

end

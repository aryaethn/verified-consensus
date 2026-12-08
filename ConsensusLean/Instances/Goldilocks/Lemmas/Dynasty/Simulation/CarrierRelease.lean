module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierPending
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Forwarding

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Dynasty uses the stock wire release guards; only its handler state differs. -/
theorem forward_release_guards
    (seen : List (Wire (Fintype.card V) S.vote))
    (x : Fin (Fintype.card V)) (t : Time)
    (p : Option (Wire (Fintype.card V) S.vote)) (B : Blk (S.params (pubOf E) hn))
    (h : ∀ c ∈ p.toList ++ [blockObj _ B], c ∈ seen.flatMap Model.Obj.parts) :
    Model.releasable (P := protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
        E)
        seen
        (forwardObj _ x t p B) = true ∧
      (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
          E).dependencies.ready
        (Model.closure seen) (forwardObj _ x t p B) = true := by
  exact forwardObj_release_guards S hn seen x t p B h

/-- A ready canonical native forwarding batch drains completely, independently
of the dynasty state threaded through successful own-publication handlers. -/
theorem release_forward_batch
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (x : Fin (Fintype.card V))
    (cs : List (Wire (Fintype.card V) S.vote)) (hr : PendingReady nd.seen cs)
    (hc : ∀ o ∈ cs, ∃ t p B, o = forwardObj (S.params (pubOf E) hn) x t p B) :
    (Model.releaseAll _ rho.hash x nd cs).2 = cs ∧
      (Model.releaseAll _ rho.hash x nd cs).1.seen =
        @HAppend.hAppend _
            (List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
                E).Object)
          _ _ nd.seen cs := by
  apply releaseAll_of_prefix_guards
  intro i o hi
  obtain ⟨t, p, B, he⟩ := hc o (List.mem_of_getElem? hi)
  have hh := (pendingReady_iff nd.seen cs).mp hr i o hi
  subst o
  exact forward_release_guards S epochOf hn
    (List.append (α := Wire (Fintype.card V) S.vote) nd.seen (cs.take i))
    x t p B hh

/-- Failure of an ordinary candidate cannot block the ready native block queue. -/
theorem release_forward_suffix
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (x : Fin (Fintype.card V)) (pre cs : List (Wire (Fintype.card V) S.vote))
    (hr : PendingReady nd.seen cs)
    (hc : ∀ o ∈ cs, ∃ t p B, o = forwardObj (S.params (pubOf E) hn) x t p B) :
    (Model.releaseAll _ rho.hash x nd (pre ++ cs)).2 =
      @HAppend.hAppend _
          (List (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
              E).Object)
        _ _ (Model.releaseAll _ rho.hash x nd pre).2 cs := by
  rw (config := { transparency := .default }) [Model.releaseAll_append]
  have hr' : PendingReady (Model.releaseAll _ rho.hash x nd pre).1.seen cs := by
    rw (config := { transparency := .default }) [Model.releaseAll_seen]
    apply pendingReady_mono (h := hr)
    intro o ho
    obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp ho
    exact List.mem_flatMap.mpr ⟨c, List.mem_append_left _ hc, ho⟩
  rw (config := { transparency := .default })
    [(release_forward_batch S epochOf rho hn _ x cs hr' hc).1]

private theorem queue_suffix {α : Type} (a b c d q : List α) (h : b = q) :
    ∃ pre post, ((a ++ b) ++ c) ++ d = (pre ++ q) ++ post := by
  subst b
  exact ⟨a, c ++ d, List.append_assoc _ _ _⟩

/-- The native selected poll retains the exact signed block queue, after the
ordinary emission and before the vote/attestation suffix. -/
theorem signedCandidate_poll_pending (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v) :
    ∃ pre post : List (Wire (Fintype.card V) S.vote),
      rho.signedCandidate v (.poll t)
        ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
            (.poll t)).2 =
          (pre ++ pendingWrappers (nd.st.1 hn).envelope) ++ post := by
  classical
  have ha :
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
      (.poll t)).2 =
      (AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).2.map
        (fun q => (Model.Msg.data q.1, q.2)) := by
    dsimp only [protoOf, compiled, compile, Shape.unweighted, AsChainShape.goldilocks,
      Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
    rw [dite_eq_left hn]
    rfl
  rw [ha]
  unfold Model.Run.signedCandidate
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  change ∃ pre post, List.filterMap _
    ((AsChainShape.pollBatch (S.release (pubOf E)) (nd.st.1 hn) (t : Time)).2.map
      (fun q => (Model.Msg.data q.1, q.2))) = _
  dsimp only [AsChainShape.pollBatch]
  rw (config := { transparency := .default })
    [List.map_append, List.map_append, List.map_append,
    List.filterMap_append, List.filterMap_append, List.filterMap_append]
  apply queue_suffix
  rw (config := { transparency := .default })
    [pendingWrappers_eq, List.filterMap_map, List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  rintro ⟨τ, cs⟩ _
  dsimp only [Function.comp]
  have hr : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E).candidateRole
      (.poll t) (.data (.forward τ)) = .poll :=
    VoteBinding.candidateRole_poll_nonvote S.vote _ t (.forward τ)
      (fun _ _ h => by cases h)
  rw (config := { transparency := .default }) [hr, ite_eq_left hsel, hk]
  rfl

/-- A selected native poll actually releases every ordered-ready canonical
pending wrapper. Neither ordinary-candidate failure nor the later suffix can
erase a release from the forwarding batch. -/
theorem dutyStep_poll_pending (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
        (t : Nat)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hk : (nd.st.1 hn).envelope.self = rho.ownKey v)
    (hr : PendingReady nd.seen (pendingWrappers (nd.st.1 hn).envelope))
    (hc : ∀ o ∈ pendingWrappers (nd.st.1 hn).envelope, ∃ τ p B,
      o = forwardObj (S.params (pubOf E) hn) (rho.ownKey v) τ p B) :
    ∀ o ∈ pendingWrappers (nd.st.1 hn).envelope,
      o ∈ (rho.dutyStep v nd (.poll t)).2 := by
  obtain ⟨pre, post, he⟩ := signedCandidate_poll_pending S epochOf rho hn v nd t hsel hk
  intro o ho
  unfold Model.Run.dutyStep
  rw [ite_eq_left (show rho.ownKey v ∈ rho.sel
    ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).role
        (.poll t)) from
        hsel)]
  dsimp only
  rw (config := { transparency := .default }) [he]
  rw (config := { transparency := .default }) [Model.releaseAll_append]
  apply List.mem_append_left
  rw (config := { transparency := .default })
    [release_forward_suffix S epochOf rho hn
      ⟨((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).act nd.st
          (.poll t)).1,
        nd.seen⟩ (rho.ownKey v) pre _ hr hc]
  exact List.mem_append_right _ ho

end Consensus.Goldilocks.Dynasty.Simulation

end

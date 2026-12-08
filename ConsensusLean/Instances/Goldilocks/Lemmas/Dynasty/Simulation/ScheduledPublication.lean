module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.EngineQueue
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.PublicationInventory
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Clock

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Blocks
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- The actual proposal prefix after the clock write and the three leading duties. -/
noncomputable def proposalPrefix (v : V) (i : Nat) (t : Time) :
    Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E) :=
  (rho.runDuties v
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1

theorem proposalPrefix_eq (v : V) (i : Nat) (t : Time) : proposalPrefix S epochOf rho v i t =
    (rho.runDuties v
      ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
          (rho.stateBefore i v).st t
        (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]).1 := by rfl

/-- At the scheduled proposal prefix every pool attestation has already been published. -/
theorem proposalPrefix_published (hv : rho.ExecutionValid) (v : V) (i s : Nat) :
    let t := (S.params (pubOf E) hn).ts s
    let nd := proposalPrefix S epochOf rho v i t
    ∀ a ∈ (nd.st.1 hn).fg.atts, attObj a ∈ nd.seen.flatMap Model.Obj.parts := by
  dsimp only
  let t := (S.params (pubOf E) hn).ts s
  let clk : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf)))
      E) :=
    ⟨(protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).clock
        (rho.stateBefore i v).st t
      (Model.mempool rho.inbox v t), (rho.stateBefore i v).seen⟩
  have hi := engine_attInventory S epochOf rho hn v i
  have hclk : AttInventory (AttAvailable clk.seen (clk.st.1 hn)) (clk.st.1 hn).fg := by
    apply attInventory_mono hi
    intro o ho
    rw (config := { transparency := .default }) [attAvailable_iff] at ho ⊢
    exact ho
  have hq : OwnAttQueue (clk.st.1 hn).envelope := by
    have h := engine_ownAttQueue S epochOf rho hn v i
    rw [ownAttQueue_iff] at h ⊢
    exact h
  have hk : (clk.st.1 hn).envelope.self = rho.ownKey v := self_eq_ownKey S epochOf rho hn v i
  have hp := duties_publicationInventory S epochOf rho hn v clk
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] hk hq hclk
  have he := preDuties_outbox_empty S epochOf rho hn v clk t.toNat s
    (engine_poll_selected S epochOf rho hv v) rfl
    (by change (stateAt S epochOf rho hn v i).envelope.outbox.length ≤ 1
        rw [engine_outbox_empty S epochOf rho hn hv v i]; decide)
  intro a ha
  rw [attInventory_iff] at hp
  have hav := (attAvailable_iff _ _ _).mp (hp a ha)
  rcases hav with hav | ⟨b, _, hb⟩
  · exact hav
  · rw [he] at hb
    exact False.elim (List.not_mem_nil hb)

/-- A successful selected proposal at its actual scheduled prefix is released;
no queue, carried-publication or dependency-readiness supplier is required. -/
theorem proposalPrefix_duty_released (hv : rho.ExecutionValid) (v : V) (i s : Nat)
    (hs : 0 < s) (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs)) :
    let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
    (rho.dutyStep v nd (.propose s hs)).2 =
      [Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
        (.item ⟨par, s, encodeTxs nd.st.2, info⟩) cs] := by
  have hg := proposal_guards _ (S.sign (pubOf E)) (S.release (pubOf E)) s _
    (proposalPrefix_published S epochOf rho hn hv v i s) hp (rho.ownKey v)
    (encodeTxs (proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)).st.2)
  exact proposal_duty_released S epochOf rho hn v _ s hs hsel par info cs hp hg.1 hg.2

/-- A successful selected slot proposal is released with the scheduled prefix's
encoded transactions as its header input. -/
theorem scheduled_proposal_released_txs (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs)) :
    rho.releases v (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨par, s, encodeTxs (proposalPrefix S epochOf rho v i
        ((S.params (pubOf E) hn).ts s)).st.2, info⟩) cs) ((S.params (pubOf E) hn).ts s) := by
  let t := (S.params (pubOf E) hn).ts s
  have ht : 0 ≤ t := le_trans (Int.natCast_nonneg s)
    (Goldilocks.Simulation.le_slotTime (S.params (pubOf E) hn).toParams s)
  have hslot : (skeleton (pubOf E) S.vote).grid.slotAt? 0 t = some s :=
    (Goldilocks.Simulation.slotAt?_zero_iff _ _ _).mpr
      ((S.params (pubOf E) hn).slotTime_eq s |>.symm |>.trans
        (Goldilocks.Simulation.slotTime_eq S hn s))
  have hd : (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
      [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat] ++
        .propose s hs :: [.poll t.toNat, .poll t.toNat] := by
    have hd := Goldilocks.Simulation.duties_eq (E := E) S t ht
    change (skeleton (pubOf E) S.vote).duties t = _ at hd ⊢
    rw [hd]
    dsimp only [Goldilocks.Simulation.dutiesInit]
    simp only [Skeleton.proposeAt, hslot, hs, dite_true]
    rfl
  apply proposal_released_of_guards_txs S epochOf rho hn hv he s hs
    [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat]
    [.poll t.toNat, .poll t.toNat] hd hsel par info cs hp
  exact proposal_guards _ (S.sign (pubOf E)) (S.release (pubOf E)) s _
    (proposalPrefix_published S epochOf rho hn hv v i s) hp (rho.ownKey v) _

/-- A successful selected slot proposal belongs to the actual timed release history. -/
theorem scheduled_proposal_released (hv : rho.ExecutionValid) {v : V} {i s : Nat}
    (hs : 0 < s)
    (he : rho.events[i]? = some (.tick v ((S.params (pubOf E) hn).ts s)))
    (hsel : rho.ownKey v ∈ rho.sel (.proposer s))
    (par : ParentRef) (info : Info) (cs : List (Wire (Fintype.card V) S.vote))
    (hp : let nd := proposalPrefix S epochOf rho v i ((S.params (pubOf E) hn).ts s)
      (NodeAsChainShape.propose (wireCodec (S.params (pubOf E) hn) S.vote
          (nd.st.1 hn).envelope.voteIO)
        (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
        (nd.st.1 hn) s).2 = some (par, info, cs)) :
    ∃ x, rho.releases v (Model.Obj.mk (.signed (rho.ownKey v) (.proposer s))
      (.item ⟨par, s, x, info⟩) cs) ((S.params (pubOf E) hn).ts s) := by
  exact ⟨_, scheduled_proposal_released_txs S epochOf rho hn hv hs he hsel par info cs hp⟩

end Consensus.Goldilocks.Dynasty.Simulation

end

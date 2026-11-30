module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.HandlerCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Outbox
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Lemmas.Problem.Constant
public import Mathlib.Tactic.IntervalCases

public section

/-! # Vote-forward envelopes in the vote pool

Every pending admission envelope keeps its vote in the stored pool: through the shape handlers,
every duty prefix (`runDuties_voteForward_in_pool`) and delivery processing
(`delivery_voteForward_in_pool`); the stored pool only grows along a duty prefix
(`runDuties_pool_subset`). -/

namespace Consensus.Goldilocks.Simulation
open AsChainShape

open Blocks Shape Node
open Consensus.Model (pubOf)
open AC (ACParams Vote Payload ACState)

variable {binding : VoteBinding}

section ShapeInventory

variable {sp : ACParams}

/-- Every pending admission envelope still has its vote in the stored pool. -/
private def QueuedInPool (st : State sp binding) : Prop :=
  ∀ tv ∈ st.voteForwards, tv.2.1 ∈ st.node.ac.pool tv.2.1.slot

private theorem apply_queuedInPool (st : State sp binding) origin r (h : QueuedInPool st)
    (hg : ∀ σ, st.node.ac.pool σ ⊆ r.1.ac.pool σ) : QueuedInPool (apply st origin r) := by
  intro tv htv
  by_cases hold : tv ∈ st.voteForwards
  · exact hg _ (h tv hold)
  · exact (apply_voteForward_fresh st origin r tv.1 tv.2.1 tv.2.2 htv hold).2.2

private theorem block_queuedInPool (st : State sp binding) (B : Blk sp) (h : QueuedInPool st) :
    QueuedInPool (apply st none (Node.onBlock st.self st.node st.now B)) := by
  apply apply_queuedInPool st _ _ h
  rcases Node.onBlock_cuts st.self st.node st.now B with
    ⟨_, he⟩ | ⟨_, ⟨_, he⟩ | ⟨_, ℓ, _, hl, he⟩⟩
  · rw [he]
    exact fun _ => List.Subset.refl _
  · rw [he]
    exact fun _ => List.Subset.refl _
  · have hc := Node.onBlock_chain st.self st.node st.now B
    rw [he] at hc
    cases hc with
    | cons hs hc =>
      cases hc with
      | cons hs' hc =>
        cases hc
        have hp := AC.step_pool_subset st.self st.node.ac ℓ.frame st.now (.block B) (by simp)
        rw [← hs.2.2.1, ← hl, hs'.2.1] at hp
        simpa only [hs.2.2.1] using hp

private theorem processOne_queuedInPool io hs (st : State sp binding) o
    (h : QueuedInPool st) : QueuedInPool (processOne io hs st o) := by
  rw [AsChainShape.processOne_eq]
  split
  · dsimp only
    unfold relayIf
    split <;> exact block_queuedInPool st _ h
  · apply apply_queuedInPool st _ _ h
    exact AC.step_pool_subset st.self st.node.ac _ st.now (.message _) (by simp)
  · unfold relayIf
    split <;> apply apply_queuedInPool st _ _ h <;> exact fun _ => List.Subset.refl _
  · exact h

private theorem process_queuedInPool (st : State sp binding) o hs (h : QueuedInPool st) :
    QueuedInPool (process st o hs) := by
  rw [process_eq]
  generalize delivered st.voteIO hs st o = os
  generalize st.voteIO = io
  induction os generalizing st with
  | nil => exact h
  | cons o os ih => exact ih _ (processOne_queuedInPool io hs st o h)

private theorem record_queuedInPool (st : State sp binding) o hs (h : QueuedInPool st) :
    QueuedInPool (recordOwn st o hs) := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact h
  · split
    · exact block_queuedInPool st _ h
    · exact h
  · exact h

private theorem propose_queuedInPool (st : State sp binding) s (h : QueuedInPool st) :
    QueuedInPool (propose st s).1 := by
  have hp : (Node.acProposal st.node st.now).1.ac.pool = st.node.ac.pool := by
    change (AC.acProposal sp st.node.ac (frame st.node) st.now).1.pool = _
    rw [AC.acProposal_state]
  rw [propose_eq]
  dsimp only
  split <;> intro tv htv <;> rw [hp] <;> exact h tv htv

private theorem nodeTick_queuedInPool {sign : Fin sp.n → Time → Bool} (st : State sp binding)
    (h : QueuedInPool st) :
    QueuedInPool (nodeTick st sign) := by
  rw [nodeTick_eq (sign := _)]
  split
  · apply apply_queuedInPool st _ _ h
    exact AC.step_pool_subset st.self st.node.ac _ st.now .tick (by simp)
  · exact h

private theorem poll_queuedInPool {release : Fin sp.n → Time → Bool} (st : State sp binding) t :
    QueuedInPool (pollBatch st t release).1 := by
  intro tv htv
  rw [pollBatch_voteForwards] at htv
  cases htv

private theorem block_pool_subset (st : State sp binding) (B : Blk sp) (σ : Nat) :
    st.node.ac.pool σ ⊆ (apply st none (Node.onBlock st.self st.node st.now B)).node.ac.pool σ := by
  unfold apply Node.onBlock
  dsimp only
  split_ifs
  · exact List.Subset.refl _
  · split
    · exact List.Subset.refl _
    · exact AC.step_pool_subset st.self st.node.ac _ st.now (.block B) (by simp) σ

private theorem record_pool_subset (st : State sp binding) o hs (σ : Nat) :
    st.node.ac.pool σ ⊆ (recordOwn st o hs).node.ac.pool σ := by
  rw [AsChainShape.recordOwn_eq]
  split
  · exact List.Subset.refl _
  · split
    · exact block_pool_subset st _ σ
    · exact List.Subset.refl _
  · exact List.Subset.refl _

private theorem propose_pool_eq (st : State sp binding) s :
    (propose st s).1.node.ac.pool = st.node.ac.pool := by
  have hp : (Node.acProposal st.node st.now).1.ac.pool = st.node.ac.pool := by
    change (AC.acProposal sp st.node.ac (frame st.node) st.now).1.pool = _
    rw [AC.acProposal_state]
  rw [propose_eq]
  dsimp only
  split <;> exact hp

private theorem nodeTick_pool_subset {sign : Fin sp.n → Time → Bool} (st : State sp binding)
    (σ : Nat) :
    st.node.ac.pool σ ⊆ (nodeTick st sign).node.ac.pool σ := by
  rw [nodeTick_eq (sign := _)]
  split
  · exact AC.step_pool_subset st.self st.node.ac _ st.now .tick (by simp) σ
  · exact List.Subset.refl _

/-- Polling, including the due FG update, leaves vote pools unchanged. -/
theorem poll_pool_eq {release : Fin sp.n → Time → Bool} (st : State sp binding) t :
    (pollBatch st t release).1.node.ac.pool = st.node.ac.pool := by
  refine pollBatch_pres (Q := fun x => x.node.ac.pool = st.node.ac.pool) (fun x hx => ?_)
    (fun x h => by obtain ⟨_, hd⟩ := heldDrain_eq x; rw [hd]; exact h) rfl
  refine Eq.trans ?_ hx
  clear hx
  generalize x = st
  have hp : (Node.acToFG st.node st.now).1.ac.pool = st.node.ac.pool := by
    change (AC.acToFG sp st.node.ac (frame st.node) st.now).1.pool = _
    rw [AC.acToFG_state]
  have hg : (fgUpdate st release).node.ac.pool = st.node.ac.pool := by
    rw [fgUpdate_eq st release]
    dsimp only
    split
    · exact hp
    · split
      · exact hp
      · split <;> exact hp
  unfold poll
  split_ifs <;> dsimp only <;> split <;> first | exact hg | rfl
end ShapeInventory

section EngineInventory

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
/-- Every duty prefix preserves the fact that queued vote envelopes name stored
votes. In particular this applies to the polls of a tick, not only deliveries. -/
theorem runDuties_voteForward_in_pool (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty)
    (h : ∀ tv ∈ (shapeOf S hn nd).voteForwards,
      tv.2.1 ∈ (shapeOf S hn nd).node.ac.pool tv.2.1.slot) :
    ∀ tv ∈ (shapeOf S hn (rho.runDuties v nd ds).1).voteForwards,
      tv.2.1 ∈ (shapeOf S hn (rho.runDuties v nd ds).1).node.ac.pool tv.2.1.slot := by
  exact runDuties_pres S rho hn QueuedInPool record_queuedInPool propose_queuedInPool
    nodeTick_queuedInPool (fun st t _ => poll_queuedInPool st t) v nd ds h

omit [DecidableEq V] in
/-- A single duty preserves queue backing, including its own released blocks. -/
theorem dutyStep_voteForward_in_pool (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty)
    (h : ∀ tv ∈ (shapeOf S hn nd).voteForwards,
      tv.2.1 ∈ (shapeOf S hn nd).node.ac.pool tv.2.1.slot) :
    ∀ tv ∈ (shapeOf S hn (rho.dutyStep v nd d).1).voteForwards,
      tv.2.1 ∈ (shapeOf S hn (rho.dutyStep v nd d).1).node.ac.pool tv.2.1.slot := by
  exact dutyStep_pres S rho hn QueuedInPool record_queuedInPool propose_queuedInPool
    nodeTick_queuedInPool (fun st t _ => poll_queuedInPool st t) v nd d h

omit [DecidableEq V] in
/-- A single duty retains stored votes through its own-object release callbacks. -/
theorem dutyStep_pool_subset (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (d : (Model.protoOf (compiled (goldilocks S)) E).Duty) (σ : Nat) :
    (shapeOf S hn nd).node.ac.pool σ ⊆
      (shapeOf S hn (rho.dutyStep v nd d).1).node.ac.pool σ := by
  intro m hm
  exact dutyStep_pres S rho hn (fun st => m ∈ st.node.ac.pool σ)
    (fun st o hs h => record_pool_subset st o hs σ h)
    (fun st s h => by rw [propose_pool_eq]; exact h)
    (fun st h => nodeTick_pool_subset st σ h)
    (fun st t h => by rw [poll_pool_eq]; exact h) v nd d hm

omit [DecidableEq V] in
/-- Duty execution never removes a stored vote; only restart can do so. -/
theorem runDuties_pool_subset (v : V)
    (nd : Model.Node (Model.protoOf (compiled (goldilocks S)) E))
    (ds : List (Model.protoOf (compiled (goldilocks S)) E).Duty) (σ : Nat) :
    (shapeOf S hn nd).node.ac.pool σ ⊆
      (shapeOf S hn (rho.runDuties v nd ds).1).node.ac.pool σ := by
  intro m hm
  exact runDuties_pres S rho hn (fun st => m ∈ st.node.ac.pool σ)
    (fun st o hs h => record_pool_subset st o hs σ h)
    (fun st s h => by rw [propose_pool_eq]; exact h)
    (fun st h => nodeTick_pool_subset st σ h)
    (fun st t h => by rw [poll_pool_eq]; exact h) v nd ds hm

/-- Delivery processing keeps every queued admission's vote in the final pool. The actual
event-boundary queue is empty, and none of the delivery handlers restarts the AC. -/
theorem delivery_voteForward_in_pool (hv : rho.ExecutionValid) (v : V) (i : Nat)
    (o : (Model.protoOf (compiled (goldilocks S)) E).Object)
    (tv : Time × Vote (Fintype.card V) × Wire (Fintype.card V) S.vote)
    (htv : tv ∈ (process (stateAt S rho hn v i) o (Model.digests rho.hash o)).voteForwards) :
    tv.2.1 ∈ (process (stateAt S rho hn v i) o
      (Model.digests rho.hash o)).node.ac.pool tv.2.1.slot := by
  apply process_queuedInPool (stateAt S rho hn v i) o (Model.digests rho.hash o) ?_ tv htv
  intro q hq
  rw [voteForwards_empty S rho hn hv v i] at hq
  cases hq
end EngineInventory

end Consensus.Goldilocks.Simulation

end

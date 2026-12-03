module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Trace
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.Model
public import ConsensusLean.Spec.Model.Conditions

public section

/-! # The FG laws of an ePBS run trace

The fields of `Growing.FGLocalRun` for the run trace of an ePBS run (`RunCuts.runTrace`), at the
honesty horizon of the run's validators (`honestAt`: the keys whose validator is not compromised
by the time), cut by cut. -/

namespace Consensus.EpbsGoldilocks.FGProjection.RunCuts

open Goldilocks Model Consensus.EpbsGoldilocks.Family Calls

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E) (hn : 0 < (pubOf E).n)

/-- The keys honest at time `t`: those whose validator is not compromised by `t`. -/
def honestAt (t : Time) : Set (Fin (Fintype.card V)) := {k | rho.key k ∉ rho.faultyAt t}

omit [DecidableEq V] in
/-- Compromise is permanent. -/
theorem honestAt_antitone : Antitone (honestAt rho) := fun _ _ h _ hk hf =>
  hk (rho.faultyAt_mono h hf)

/-- The FG projection's state is the `(Σ, Λ)` part of the run trace's state. -/
theorem projFG_state (y : Fin (Fintype.card V)) (i : Nat) :
    (runTrace rho hn).projFG.state y i =
      (((runTrace rho hn).state y i).fg, ((runTrace rho hn).state y i).record) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [Trace.state.eq_2, Trace.state.eq_2]
    rcases hc : (cuts rho hn)[i]? with _ | c
    · have hl : (runTrace rho hn).label i = none := label_none hc
      have hl' : (runTrace rho hn).projFG.label i = none := by
        simp [RunTrace.projFG, hl]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl'])),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp [hl])), ih]
    · have hl : (runTrace rho hn).label i = some (.fg c.2.2) := label_of hc
      have hl' : (runTrace rho hn).projFG.label i = some c.2.2 := by
        simp only [RunTrace.projFG, hl, Option.bind_some, RunTrace.fgLabel]
        rfl
      by_cases hy : (runTrace rho hn).node i = y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, by rw [hl']; exact Option.some_ne_none _⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, by rw [hl]; exact Option.some_ne_none _⟩)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy h.1)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy h.1)), ih]

/-- **Init.** Every node starts from the initial FG state and the empty record. -/
theorem fg_init (y : Fin (Fintype.card V)) :
    (runTrace rho hn).projFG.init y =
      (Store.init (epbsAC (sp ep E hn)).genesisPayload, FG.Record.empty) := by
  change (((runTrace rho hn).init y).fg, ((runTrace rho hn).init y).record) = _
  rw [init_eq]
  rfl

/-- **Execution.** Every cut executes its FG call on the node's pre-state. -/
theorem fg_exec (i : Nat) (ℓ : FGLabel (sp ep E hn).toParams (epbsAC (sp ep E hn)).Payload)
    (hl : (runTrace rho hn).projFG.label i = some ℓ) :
    FGLabel.Step ((runTrace rho hn).projFG.node i)
      ((runTrace rho hn).projFG.state ((runTrace rho hn).projFG.node i) i) ℓ
      ((runTrace rho hn).projFG.post i) := by
  rcases hc : (cuts rho hn)[i]? with _ | c
  · simp [RunTrace.projFG, label_none hc] at hl
  obtain ⟨he, hj, hi, hℓ⟩ := cuts_inv rho hn hc
  have hl' : ℓ = c.2.2 := by
    simp only [RunTrace.projFG, label_of hc, Option.bind_some, RunTrace.fgLabel] at hl
    exact (Option.some.inj hl).symm
  obtain ⟨e, j, ℓ'⟩ := c
  dsimp only at he hj hi hℓ hl'
  subst hl' hℓ hi
  obtain ⟨ev, hev⟩ : ∃ ev, rho.events[e]? = some ev :=
    ⟨rho.events[e], List.getElem?_eq_getElem he⟩
  have hnode : (runTrace rho hn).projFG.node (offs rho hn e + j) =
      rho.ownKey (evNode rho hn e) := node_of hc
  have hpost : (runTrace rho hn).projFG.post (offs rho hn e + j) =
      fgFold (key' hn (rho.stateBefore e (evNode rho hn e)).st)
        (fgState hn (rho.stateBefore e (evNode rho hn e)).st)
        ((calls rho hn e).take (j + 1)) := post_of hc
  have h0 : ∀ y, (runTrace rho hn).projFG.state y (offs rho hn e) =
      fgState hn (rho.stateBefore e (rho.key y)).st := fun y => state_offs rho hn he.le y
  rw [hnode, hpost, state_within rho hn he h0 hj.le,
    ite_eq_left_of_eq_true _ _ (eq_true (show rho.key (rho.ownKey (evNode rho hn e)) =
      evNode rho hn e from rho.key.apply_symm_apply _))]
  have hch := (event_fgChain rho hn (rho.stateBefore e) ev).1
  rw [← calls_of rho hn hev, ← evNode_of rho hn hev] at hch
  have hk : key' hn (rho.stateBefore e (evNode rho hn e)).st = rho.ownKey (evNode rho hn e) := by
    erw [key'_eq]; exact key_stateBefore rho hn e _
  rw [hk] at hch
  rw [hk]
  exact hch.step_at (List.getElem?_eq_getElem hj)

end Consensus.EpbsGoldilocks.FGProjection.RunCuts

end

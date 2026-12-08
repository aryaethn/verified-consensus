module
public import ConsensusLean.Instances.Goldilocks.Results.Statements.OptimisticInclusionForwardSecure
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Restart

public section

/-! # Honest votes meet their deadline

* `Regimes.Growing.honest_votes_by_deadline : HonestVotesByDeadline`
  (`Results/Statements/OptimisticInclusionForwardSecure`): the emissions of an honest node's AC
  call at a cut are those of its AC step at the cut's time (the cut law), and every emission of
  the step is `try_vote`'s vote of the slot of that time, which `try_vote` casts only when
  `t ≤ t_{slot(t)} + Δ` (`Spec/AC/Actions`); a restart, a proposal and the FG hand-over emit
  nothing. The step form is `step_emits_by_deadline`. -/

namespace Consensus.Goldilocks.Regimes.Growing

open AC (ACParams Vote)

variable {sp : ACParams}

/-- Every emission of `try_vote` at `t` is a vote of the slot of `t`, cast by that slot's
deadline. -/
private theorem tryVote_slot_deadline {FGP : Type} (self : Fin sp.n) (A : AC.ACState sp.n) (Φ)
    (t : Time) : ∀ e ∈ (AC.tryVote (FGP := FGP) sp self A Φ t).2,
      e.msg.slot = sp.slot t ∧ ¬ sp.ts (sp.slot t : Int) + sp.Δ < t := by
  unfold AC.tryVote
  dsimp only
  split_ifs <;> simp_all

/-- Every emission of `try_vote` at `t` meets its deadline: `t ≤ voteDeadline sp e.msg.slot`. -/
private theorem tryVote_by_deadline {FGP : Type} (self : Fin sp.n) (A : AC.ACState sp.n) (Φ)
    (t : Time) : ∀ e ∈ (AC.tryVote (FGP := FGP) sp self A Φ t).2,
      t ≤ Goldilocks.Growing.voteDeadline sp e.msg.slot := by
  intro e he
  obtain ⟨hs, hle⟩ := tryVote_slot_deadline self A Φ t e he
  change t ≤ sp.ts (e.msg.slot : Int) + sp.Δ
  rw [hs]
  exact not_lt.mp hle

/-- Every emission of the node's AC step at `t` meets its deadline, in every state, frame and call:
`t ≤ voteDeadline sp e.msg.slot`. -/
theorem step_emits_by_deadline (self : Fin sp.n) (s : (goldilocksNode sp).State)
    (Φ : (goldilocksNode sp).Frm) (t : Time) (c : (goldilocksNode sp).Call) :
    ∀ e ∈ ((goldilocksNode sp).step self s Φ t c).2,
      t ≤ Goldilocks.Growing.voteDeadline sp e.msg.slot := by
  cases c with
  | tick =>
    change ∀ e ∈ (AC.acOnTick sp self s Φ t).2, _
    rw [AC.acOnTick_emissions_eq]
    split <;> first | exact tryVote_by_deadline _ _ _ _ | simp
  | proposal => simp [ACInterface.step]
  | toFG => simp [ACInterface.step]
  | message m => exact tryVote_by_deadline _ _ _ _
  | block B => exact tryVote_by_deadline _ _ _ _
  | restart =>
    change ∀ e ∈ (AC.acRestart sp self s Φ t).2, _
    simp only [AC.acRestart_emissions_eq, List.not_mem_nil, false_implies, implies_true]

/-- **Honest votes meet their deadline.** -/
theorem honest_votes_by_deadline : HonestVotesByDeadline := by
  intro sp proposer dg H tr ini hrun y j m hy hem
  obtain ⟨ℓ, hc, e, he, rfl⟩ := hem
  obtain ⟨-, hstep, -, -⟩ := hrun.cutLaw y j (.ac ℓ) hc hy
  have he' : e ∈ ((goldilocksNode sp).step y (tr.state y j).ac ℓ.frame (tr.time j) ℓ.call).2 := by
    rw [hstep]
    exact he
  exact step_emits_by_deadline y _ _ _ _ e he'

end Consensus.Goldilocks.Regimes.Growing

end

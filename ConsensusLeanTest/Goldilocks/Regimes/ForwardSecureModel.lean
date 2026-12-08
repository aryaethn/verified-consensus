module
public import ConsensusLean.Instances.Goldilocks.Results.Statements.ForwardSecureModel
@[expose] public section

/-! # Forward-secure keys in the execution model: how the conditions relate

`Model.Run.ForwardUnforgeable` and `Model.Run.SignsByDeadline` (`Results/Spec/ForwardSecureModel`)
on their own (CONTRIBUTING "Statements", kind (a): the conditions are satisfiable and remove only
what they should):

* `forwardUnforgeable_none`, `signsByDeadline_none`: with no deadline both hold on every run, so
  ordinary keys are the special case.
* `forwardUnforgeable_of_const`: at constant faults a valid run whose honest signing meets the
  deadlines is forward-secure unforgeable: `Unforgeable` gives the earlier release, by a signer
  honest throughout, which `SignsByDeadline` bounds. So the static adversary loses nothing.
* `voteRoleDeadline_duty`: the Goldilocks deadline of a committee vote role of slot `s` is the
  node-level `Growing.voteDeadline` of slot `s` at the setup's parameters, so the model and node
  deadlines agree. -/

namespace Consensus.Goldilocks.Test.ForwardSecureModel

open Consensus.Model (pubOf)
open AsChainShape Shape

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : Model.ProtocolFamily O}
    {E : Env V}

/-- With no deadline, forward-secure unforgeability holds on every run. -/
theorem forwardUnforgeable_none (rho : Model.Run F E) :
    rho.ForwardUnforgeable (fun _ => none) := by
  intro _ _ _ _ _ _ _ _ _ _ _ hτ
  exact absurd hτ (by simp)

/-- With no deadline, honest signing meets every deadline on every run. -/
theorem signsByDeadline_none (rho : Model.Run F E) :
    rho.SignsByDeadline (fun _ => none) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hτ
  exact absurd hτ (by simp)

/-- **The static adversary loses nothing.** At constant faults, a valid run whose honest signing
meets the deadlines `τ` is forward-secure unforgeable at `τ`. -/
theorem forwardUnforgeable_of_const (rho : Model.Run F E) (hv : rho.ExecutionValid)
    (hc : ∀ t, rho.faultyAt t = rho.faultyAt 0) {τ : (Model.protoOf F E).Role → Option Time}
    (hs : rho.SignsByDeadline τ) : rho.ForwardUnforgeable τ := by
  intro i w o t he o' hco k r hauth d hτ u hu hhon
  rw [hc] at hhon
  have hhont : u ∉ rho.faultyAt t := by rw [hc]; exact hhon
  obtain ⟨j, t', hj, hsend, hrel⟩ := hv.unforgeable i w o t he o' hco u hu hhont
  have hhont' : u ∉ rho.faultyAt t' := by rw [hc]; exact hhon
  exact ⟨j, t', hj, hsend, hs j u t' hsend hhont' o' hrel k r hauth hu d hτ, hrel⟩

omit [DecidableEq V] in
/-- **The model and node deadlines agree**: the deadline of the committee vote role of slot `s`
is `Growing.voteDeadline` of slot `s` at the setup's AC parameters. -/
theorem voteRoleDeadline_duty (S : Setup) (E : Env V) (hn : 1 ≤ Fintype.card V) (s : Nat)
    (k : S.vote.Kind) :
    ForwardSecure.voteRoleDeadline E (ShapeRole.duty s k) =
      some (Growing.voteDeadline (S.params (pubOf E) hn) s) := by
  rfl

end Consensus.Goldilocks.Test.ForwardSecureModel

end

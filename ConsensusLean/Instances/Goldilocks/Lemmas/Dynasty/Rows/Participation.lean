module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.CommitteeSelection
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (Shape.compiled (AsChainShape.goldilocks S P)) E)

/-- Committees are the run's actual role selections, not a second choice of keys. -/
def voteK : AC.CommitteeDict (Fintype.card V) :=
  NodeAsChainShape.CanonicalTrace.voteK (rho.sel ∘ S.vote.voteRole)

theorem voteK_bindsSel : (voteK S P rho).BindsSel rho S.vote.voteRole :=
  NodeAsChainShape.CanonicalTrace.voteK_bindsSel rho S.vote.voteRole

private theorem voteRole_size (pub : Model.Public) (B : VoteBinding) (s : Nat) :
    (match (skeleton pub B).selSpec (B.voteRole s) with
    | .fixed T => T.card
    | .sized m => min m pub.n) = B.committeeSize pub := by
  unfold VoteBinding.voteRole VoteBinding.committeeSize
  cases B.participationKind with
  | none => exact Finset.card_univ.trans (Fintype.card_fin _)
  | some k =>
    dsimp only [Skeleton.selSpec, skeleton]
    cases B.kindSel pub k <;> rfl

/-- PKI selection admissibility gives the exact AC committee denominator. -/
theorem voteK_ncard [DecidableEq V] (hn : 1 ≤ Fintype.card V)
    (hv : rho.ExecutionValid) (s : Nat) :
    ((voteK S P rho).committee s).ncard =
      (S.params (Model.pubOf E) hn).committeeSize := by
  refine (NodeAsChainShape.CanonicalTrace.voteK_ncard rho S.vote.voteRole hv.selValid s).trans ?_
  change (match (skeleton (Model.pubOf E) S.vote).selSpec (S.vote.voteRole s) with
    | .fixed T => T.card
    | .sized m => min m (Model.pubOf E).n) = S.vote.committeeSize (Model.pubOf E)
  convert voteRole_size (Model.pubOf E) S.vote s using 1
  cases (skeleton (Model.pubOf E) S.vote).selSpec (S.vote.voteRole s) <;> rfl

end Consensus.Goldilocks.Dynasty

namespace Consensus.Goldilocks.Dynasty.Node

variable {sp : AC.ACParams} {R : Registry sp.n}

/-- Native FG cuts never alter the installed vote gate; AC cuts preserve it by
the AC handler law, independently of the block-acceptance law. -/
theorem cutPost_mayVote (encode : AC.Payload sp.n → Nat) (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (c : Cut (goldilocksNode sp)) :
    (cutPost encode self t st c).ac.mayVote = st.ac.mayVote := by
  cases c with
  | ac l =>
    rw [cutPost_ac]
    exact AC.step_mayVote self st.ac l.frame t l.call
  | fg l => rw [cutPost_fg_ac]

/-- The installed gate is unchanged at every finite prefix of native micro-cuts. -/
theorem foldl_cutPost_mayVote (encode : AC.Payload sp.n → Nat) (self : Fin sp.n) (t : Time)
    (st : NodeState (goldilocksNode sp) R) (cs : List (Cut (goldilocksNode sp))) :
    (cs.foldl (cutPost encode self t) st).ac.mayVote = st.ac.mayVote := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, cutPost_mayVote]

end Consensus.Goldilocks.Dynasty.Node
end

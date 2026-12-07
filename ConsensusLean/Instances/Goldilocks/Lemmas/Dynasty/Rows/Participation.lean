module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedCuts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedTrace
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.CommitteeSelection
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.Premises
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HandlerFields
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant

public section

namespace Consensus.Goldilocks.Dynasty

open Shape Goldilocks.AsChainShape

variable {V : Type} [Fintype V] {E : Env V}
  (S : Setup) (P : ∀ n, Valset.FGPolicy n)
  (rho : Model.Run (Shape.compiled (Shape.unweighted (AsChainShape.goldilocks S P))) E)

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

variable [DecidableEq V] (hn : 1 ≤ Fintype.card V)

/-- Installed participation only changes permission, not the empty initial pools. -/
theorem nativeACTrace_init_pool (x : Fin (Fintype.card V)) (s : Nat) :
    ((Simulation.nativeACTrace S P rho hn).init x).pool s = [] := by
  rw [Simulation.nativeACTrace_init_eq, Simulation.nativeTrace_init_eq]
  change (((rho.initWorld (rho.key x)).st.1 hn).node.ac).pool s = []
  dsimp only [Model.Run.initWorld, Model.protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  change (S.vote.installVote
    (fun r => decide (rho.ownKey (rho.key x) ∈ rho.sel r))
    (goldilocksNode (S.params (Model.pubOf E) hn)).initial).pool s = []
  unfold VoteBinding.installVote
  split <;> rfl

/-- Native initialization is a valid AC start with only the vote gate installed. -/
theorem nativeACTrace_voteStart (x : Fin (Fintype.card V)) :
    AC.VoteStart (S.params (Model.pubOf E) hn).genesisRoot
      ((Simulation.nativeACTrace S P rho hn).init x) := by
  rw [Simulation.nativeACTrace_init_eq, Simulation.nativeTrace_init_eq]
  change AC.VoteStart _ (((rho.initWorld (rho.key x)).st.1 hn).node.ac)
  dsimp only [Model.Run.initWorld, Model.protoOf, compiled, compile, withMempool,
    Shape.unweighted, AsChainShape.goldilocks, Goldilocks.NodeAsChainShape.shape,
    Goldilocks.NodeAsChainShape.familyOps]
  change AC.VoteStart _ (S.vote.installVote
    (fun r => decide (rho.ownKey (rho.key x) ∈ rho.sel r))
    (goldilocksNode (S.params (Model.pubOf E) hn)).initial)
  unfold VoteBinding.installVote
  split
  · exact AC.voteStart_initial _
  · exact ⟨_, rfl⟩

/-- Native pools retain their slot form and the two-vote signer cap. -/
theorem nativeACTrace_pool_cap (x : Fin (Fintype.card V)) (k : Nat) :
    ∀ s, (∀ m ∈ ((Simulation.nativeACTrace S P rho hn).state x k).pool s, m.slot = s) ∧
      ∀ y : Fin (Fintype.card V),
        ((((Simulation.nativeACTrace S P rho hn).state x k).pool s).filter
          (fun m => m.val = y)).dedup.length ≤ 2 := by
  induction k with
  | zero =>
    intro s
    simp only [Trace.state, nativeACTrace_init_pool, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, List.filter_nil, List.dedup_nil,
      List.length_nil, Nat.reduceLeDiff, and_self]
  | succ k ih =>
    by_cases hc : ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt x k l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc]
      have he := Simulation.nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hp := AC.step_pool_cap x
        ((Simulation.nativeACTrace S P rho hn).state x k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call ih
      rw [he] at hp
      exact hp
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)]
      exact ih

/-- Initialization installs exactly the selected own-key voting permission. -/
theorem nativeACTrace_init_gate (hv : rho.ExecutionValid)
    (x : Fin (Fintype.card V)) (s : Nat) :
    ((Simulation.nativeACTrace S P rho hn).init x).mayVote s = true ↔
      x ∈ (voteK S P rho).committee s := by
  rw [((voteK S P rho).bindsSel_iff rho S.vote.voteRole).mp (voteK_bindsSel S P rho) s x]
  have hi := Simulation.nativeTrace_state_boundary S P rho hn 0 x
  rw [Simulation.nativeCutMap_zero] at hi
  have ha := Simulation.nativeACTrace_state S P rho hn x 0
  rw [hi] at ha
  change ((Simulation.nativeACTrace S P rho hn).state x 0).mayVote s = true ↔ _
  rw [ha]
  change (((rho.initWorld (rho.key x)).st.1 hn).node.ac).mayVote s = true ↔ _
  dsimp only [Model.Run.initWorld,
    Model.protoOf, compiled, compile, withMempool, Shape.unweighted, AsChainShape.goldilocks,
    Goldilocks.NodeAsChainShape.shape, Goldilocks.NodeAsChainShape.familyOps]
  change (S.vote.installVote
    (fun r => decide (rho.ownKey (rho.key x) ∈ rho.sel r))
    (goldilocksNode (S.params (Model.pubOf E) hn)).initial).mayVote s = true ↔ _
  have hkey : rho.ownKey (rho.key x) = x := rho.key.symm_apply_apply x
  rw [hkey]
  cases hp : S.vote.participationKind with
  | none =>
    have hr : S.vote.voteRole s = .poll := by simp [VoteBinding.voteRole, hp]
    have hs := NodeAsChainShape.CanonicalTrace.selValid_poll rho hv.selValid (by rfl)
    simp only [VoteBinding.installVote, hp, AC.ACState.initial]
    exact ⟨fun _ => by rw [hr]; exact hs ▸ Finset.mem_univ x, fun _ => trivial⟩
  | some k =>
    rw [S.vote.installVote_mayVote (by simp [hp])]
    change decide (x ∈ rho.sel (S.vote.voteRole s)) = true ↔
      x ∈ rho.sel (S.vote.voteRole s)
    simp only [decide_eq_true_eq]

/-- The native AC trace retains its initially installed permission at all cuts,
including cuts after the finite engine history. -/
theorem nativeACTrace_mayVote (x : Fin (Fintype.card V)) (k : Nat) :
    ((Simulation.nativeACTrace S P rho hn).state x k).mayVote =
      ((Simulation.nativeACTrace S P rho hn).init x).mayVote := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hc : ∃ l, (Simulation.nativeACTrace S P rho hn).CallAt x k l
    · obtain ⟨l, hc⟩ := hc
      rw [Trace.state_succ_of_call _ hc]
      have he := Simulation.nativeACTrace_exec S P rho hn hc.2
      rw [hc.1] at he
      have hm := AC.step_mayVote x
        ((Simulation.nativeACTrace S P rho hn).state x k) l.frame
        ((Simulation.nativeACTrace S P rho hn).time k) l.call
      rw [he] at hm
      exact hm.trans ih
    · rw [Trace.state_succ_of_not _ (fun l h => hc ⟨l, h⟩)]
      exact ih

/-- The native gate is the actual selected committee at every flattened cut. -/
theorem nativeACTrace_gate (hv : rho.ExecutionValid)
    (x : Fin (Fintype.card V)) (k s : Nat) :
    ((Simulation.nativeACTrace S P rho hn).state x k).mayVote s = true ↔
      x ∈ (voteK S P rho).committee s := by
  rw [nativeACTrace_mayVote]
  exact nativeACTrace_init_gate S P rho hn hv x s

/-- Every native AC emission is gated by its caster's selected committee. -/
theorem nativeACTrace_vote_member (hv : rho.ExecutionValid)
    {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    {e : AC.Em (S.params (Model.pubOf E) hn) (List (FG.Att (Fintype.card V)))}
    (hc : (Simulation.nativeACTrace S P rho hn).CallAt x k l) (he : e ∈ l.emits) :
    x ∈ (voteK S P rho).committee e.msg.slot := by
  have hs := Simulation.nativeACTrace_exec S P rho hn hc.2
  rw [hc.1] at hs
  apply (nativeACTrace_gate S P rho hn hv x k e.msg.slot).mp
  exact AC.emits_mayVote x _ l.frame _ l.call e (by rw [hs]; exact he)

/-- Every native AC call observes a reachable dynasty frame. -/
theorem nativeACTrace_frame_ok {x : Fin (Fintype.card V)} {k : Nat}
    {l : ACLabel (goldilocksNode (S.params (Model.pubOf E) hn))}
    (hc : (Simulation.nativeACTrace S P rho hn).CallAt x k l) : FrameOK l.frame := by
  have hcall := (Simulation.nativeACTrace_callAt S P rho hn x k l).mp hc
  obtain ⟨i, j, e, _, hg, _, _⟩ := Simulation.nativeTrace_origin S P rho hn hcall.2
  rw [(Simulation.timedMicroState_ac_law S P rho hn e.node i j _ l hg).1]
  exact Simulation.timedMicroState_frame_ok S P rho hn e.node i j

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

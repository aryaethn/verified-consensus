module
public import ConsensusLean.Instances.Goldilocks.Dynasty.Spec.FG.State

public section

namespace Consensus.Goldilocks.Dynasty

theorem policyRegistry_seed_consistent {n : Nat} (epochOf : Nat → Nat) :
    PolicyApp.Consistent (P := P) (canonicalRegistry _ epochOf).seed := by
  rfl

theorem policyRegistry_update_consistent {n : Nat} (epochOf : Nat → Nat)
    (a : PolicyApp P) (ha : a.Consistent) (B : FGBlock n) (s : FG.ChainState n) :
    PolicyApp.Consistent (P := P) ((canonicalRegistry _ epochOf).update a B s) := by
  simpa [PolicyApp.Consistent, policyRegistry, Valset.Policy.replay, List.foldl_append]
    using congrArg
      (fun state => ((P.decode B.input).map
        (fun x => Valset.Entry.request x (P.epochOf B.slot))).foldl P.policy.step state) ha

theorem policyRegistry_handoff_consistent {n : Nat} (epochOf : Nat → Nat)
    (a : PolicyApp P) (ha : a.Consistent) (w : Weight (Fin n)) :
    PolicyApp.Consistent (P := P) ((canonicalRegistry _ epochOf).activate ((canonicalRegistry _ epochOf).pop a) w) := by
  simp only [PolicyApp.Consistent] at ha ⊢
  simp only [Valset.Policy.replay] at ha
  simp [policyRegistry, Valset.Policy.replay, List.foldl_append, Valset.Policy.step, ← ha]

/-- Capture before activation agrees with the snapshot of the completed committed marker. -/
theorem policyRegistry_capture_eq {n : Nat} (epochOf : Nat → Nat)
    (rotation : ∀ s h f, P.policy.captured (P.policy.rotate s h f) = P.policy.captured s)
    (activation : ∀ s h f, P.policy.captured (P.policy.activate s h f) = P.policy.captured s)
    (a : PolicyApp P) (ha : a.Consistent) :
    (canonicalRegistry _ epochOf).capture ((canonicalRegistry _ epochOf).pop a) =
      (P.policy.snapshot (a.log ++ [.handoff a.epoch a.finalizedEpoch])).2 := by
  simp only [PolicyApp.Consistent] at ha
  simp only [Valset.Policy.replay] at ha
  simp [policyRegistry, Valset.Policy.snapshot, Valset.Policy.replay, List.foldl_append,
    Valset.Policy.step, ← ha, activation, rotation]

theorem stateTransition_policy_consistent (base : FG.FGParams) (epochOf : Nat → Nat)
    (s t : ChainState base.n (PolicyApp P)) (B : FGBlock base.n)
    (hs : s.cfg.app.Consistent)
    (ht : stateTransition ({ base with registry := canonicalRegistry _ epochOf } : FGParams)
      s B = some t) : t.cfg.app.Consistent := by
  unfold stateTransition at ht
  split at ht
  · cases Option.some.inj ht
    dsimp only
    unfold rotate
    split
    · exact policyRegistry_handoff_consistent P _
        (policyRegistry_update_consistent P _ hs _ _) s.cfg.next.weights
    · exact policyRegistry_update_consistent P _ hs _ _
  · cases ht

theorem replay_policy_consistent (base : FG.FGParams) (epochOf : Nat → Nat)
    (blocks : List (FGBlock base.n)) (s : ChainState base.n (PolicyApp P))
    (hs : replay ({ base with registry := canonicalRegistry _ epochOf } : FGParams) blocks = some s) :
    s.cfg.app.Consistent := by
  let gp : FGParams := { base with registry := canonicalRegistry _ epochOf }
  change replay gp blocks = some s at hs
  induction blocks using List.reverseRecOn generalizing s with
  | nil =>
      simp only [replay, List.foldl_nil] at hs
      cases hs
      exact policyRegistry_seed_consistent P
  | append_singleton blocks B ih =>
      have snoc : replay gp (blocks ++ [B]) =
          (replay gp blocks).bind (fun t => stateTransition gp t B) := by
        simp only [replay, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [snoc] at hs
      cases pre : replay gp blocks with
      | none => simp [pre] at hs
      | some t =>
          simp only [pre, Option.bind_some] at hs
          exact stateTransition_policy_consistent base P t s B (ih t pre) hs

end Consensus.Goldilocks.Dynasty

end

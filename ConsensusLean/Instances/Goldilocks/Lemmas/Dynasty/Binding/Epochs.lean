module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Binding.Governing
public section
namespace Consensus.Goldilocks.Dynasty.Binding
open Consensus

/-- Every entry appended by one transition has that block's epoch. -/
private theorem transition_epochs (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    {s t : ChainState gp.n (PolicyApp P)} {B : FGBlock gp.n}
    (ht : stateTransition ⟨gp, policyRegistry P⟩ s B = some t) :
    ∀ e ∈ t.cfg.app.log.drop s.cfg.app.log.length, e.epoch = P.epochOf B.slot := by
  obtain ⟨_, rfl⟩ := (stateTransition_eq_some _).mp ht
  dsimp only
  unfold rotate
  split <;> simp [policyRegistry, Valset.Entry.epoch]
  rintro e (⟨x, hx, rfl⟩ | rfl) <;> rfl

theorem replay_epochs_ordered (gp : FG.FGParams) (P : Valset.FGPolicy gp.n)
    (hm : Monotone P.epochOf) {chain : List (FGBlock gp.n)}
    {s : ChainState gp.n (PolicyApp P)}
    (hr : replay ⟨gp, policyRegistry P⟩ chain = some s) :
    s.cfg.app.log.Pairwise (fun a b => a.epoch ≤ b.epoch) ∧
      ∀ e ∈ s.cfg.app.log, e.epoch ≤ P.epochOf s.s := by
  apply replay_induction ⟨gp, policyRegistry P⟩ (P := fun _ s =>
    s.cfg.app.log.Pairwise (fun a b => a.epoch ≤ b.epoch) ∧
      ∀ e ∈ s.cfg.app.log, e.epoch ≤ P.epochOf s.s) ?_ ?_ hr
  · exact ⟨by simp [initial, policyRegistry], by simp [initial, policyRegistry]⟩
  · intro chain s B t hp ih ht
    have hs := Store.stateTransition_slot ht
    have he := transition_epochs gp P ht
    have hlog := transition_log gp P ht
    let tail := (P.decode B.input).map (fun x => Valset.Entry.request x (P.epochOf B.slot)) ++
      ((if s.cfg.dynasty < t.cfg.dynasty then
        some (t.cfg.app.epoch, t.cfg.app.finalizedEpoch) else none).toList.map
        (fun hf => Valset.Entry.handoff hf.1 hf.2))
    have htlog : t.cfg.app.log = s.cfg.app.log ++ tail := by
      simpa only [List.append_assoc] using hlog
    have het : ∀ e ∈ tail, e.epoch = P.epochOf B.slot := by
      simpa only [htlog, List.drop_left] using he
    rw [htlog, List.pairwise_append]
    refine ⟨⟨ih.1, ?_, ?_⟩, ?_⟩
    · apply List.pairwise_of_reflexive_of_forall_ne
      intro a ha b hb _
      rw [het a ha, het b hb]
    · intro a ha b hb
      rw [het b hb]
      exact (ih.2 a ha).trans (hm (Nat.le_of_lt hs.2.2))
    · intro e he
      rw [hs.1]
      rcases List.mem_append.mp he with he | he
      · exact (ih.2 e he).trans (hm (Nat.le_of_lt hs.2.2))
      · exact (het e he).le

set_option backward.isDefEq.respectTransparency false in
theorem read_epochs_ordered (S : Goldilocks.AsChainShape.Setup)
    (P : ∀ n, PolicyConfig n) {V : Type} [Fintype V] [DecidableEq V]
    (hm : Monotone (P (Fintype.card V)).epochOf)
    (r : (Shape.WSys (AsChainShape.goldilocks S (fun n => (P n).toFGPolicy)) V).Run)
    (hv : r.2.ExecutionValid) (hcol : ¬ r.2.HashCollision)
    (g : Goldilocks.AsChainShape.Out) (v : V) (i : Nat) (hi : i ≤ r.2.events.length) :
    ((AsChainShape.interface S P).finalLog r g v i).Pairwise
      (fun a b => a.epoch ≤ b.epoch) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let Q := fun n => (P n).toFGPolicy
  obtain ⟨B, _, _, hread⟩ := read_stored S Q r hn g v i
  have hs := Simulation.engine_reachable S Q r.2 hn v i
  have replayed := Store.chains_replay hs B.root
  have ordered := (replay_epochs_ordered
    (S.params (Model.pubOf r.1) hn).toParams.fg (P _).toFGPolicy hm replayed).1
  have logs := stored_log_clean S P r hn hv hcol v i hi B.root
  change ((AsChainShape.readChain S Q r g v i).flatMap
    (AsChainShape.decoder S P r).entries).Pairwise _
  rw [hread, ← logs]
  exact ordered

end Consensus.Goldilocks.Dynasty.Binding
end

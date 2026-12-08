module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedDeliveryCoverage

public section
namespace Consensus.Goldilocks.Dynasty.Simulation
open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)
variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

omit [DecidableEq V] in
private theorem no_admission_append {cs ds : List (Cut (goldilocksNode
    (S.params (pubOf E) hn)))} (h : deliveryTag (cs ++ ds) = none) :
    deliveryTag cs = none ∧ deliveryTag ds = none := by
  rw [deliveryTag_eq, List.filterMap_append, List.head?_eq_none_iff,
    List.append_eq_nil_iff] at h
  exact ⟨by rw [deliveryTag_eq, List.head?_eq_none_iff]; exact h.1,
    by rw [deliveryTag_eq, List.head?_eq_none_iff]; exact h.2⟩

omit [DecidableEq V] in
theorem dutyCuts_private_tick_eq_nil_of_no_admission (v : V)
    (nd : Model.Node
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)) t
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now)
    (h : deliveryTag (dutyCuts S epochOf rho hn v nd (.pollPropose t)) = none) :
    dutyCuts S epochOf rho hn v nd (.pollPropose t) = [] := by
  rw (config := { transparency := .default }) [dutyCuts_eq] at h ⊢
  split at h
  · rename_i hr
    rw [ite_eq_left hr]
    obtain ⟨_, ht⟩ := no_admission_append S hn h
    dsimp only
    rw (config := { transparency := .default }) [actCuts_pollPropose, tickCuts_eq, ite_eq_right hp,
      releaseCuts_eq_nil_of_no_admission S epochOf rho hn _ _ _ ht, List.nil_append]
  · rename_i hr
    rw [ite_eq_right hr]

omit [DecidableEq V] in
theorem privateDuties_eq_nil_of_no_admission (v : V)
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ds : List (ShapeDuty S.vote.Kind))
    (hds : ∀ d ∈ ds, (∃ t, d = .poll t) ∨ ∃ t, d = .pollPropose t)
    (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic (nd.st.1 hn).envelope.now)
    (hd : (nd.st.1 hn).envelope.fgDue = false)
    (h : deliveryTag (dutiesCuts S epochOf rho hn v nd ds) = none) :
    dutiesCuts S epochOf rho hn v nd ds = [] := by
  induction ds generalizing nd with
  | nil => exact dutiesCuts_nil S epochOf rho hn v nd
  | cons d ds ih =>
    rw (config := { transparency := .default }) [dutiesCuts_cons] at h ⊢
    obtain ⟨hc, ht⟩ := no_admission_append S hn h
    have htail : ∀ d ∈ ds, (∃ t, d = .poll t) ∨ ∃ t, d = .pollPropose t :=
      fun d hm => hds d (List.mem_cons_of_mem _ hm)
    rcases hds d List.mem_cons_self with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw (config := { transparency := .default })
        [dutyCuts_poll_eq_nil_of_no_admission S epochOf rho hn _ _ _ hd hc, List.nil_append]
      apply ih _ htail _ _ ht
      · rw (config := { transparency := .default }) [dutyStep_poll_now S epochOf rho hn _ _ _ hsel]
        exact hp
      · exact dutyStep_poll_due S epochOf rho hn _ _ _ hsel
    · rw (config := { transparency := .default })
        [dutyCuts_private_tick_eq_nil_of_no_admission S epochOf rho hn _ _ _ hp hc,
        List.nil_append]
      have he : NodeAsChainShape.nodeTick
          (AsChainShape.adapter (S.sign (pubOf E)) (S.release (pubOf E)))
          (nd.st.1 hn) = nd.st.1 hn := by
        unfold NodeAsChainShape.nodeTick
        dsimp only [AsChainShape.adapter]
        rw (config := { transparency := .default }) [ite_eq_right hp]
      apply ih _ htail _ _ ht
      · rw (config := { transparency := .default })
          [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel, he]
        exact hp
      · rw (config := { transparency := .default })
          [dutyStep_pollPropose_state S epochOf rho hn _ _ _ hsel, he]
        exact hd

omit [DecidableEq V] in
theorem enginePrivateTick_eq_nil_of_no_admission (v : V) t
    (nd : Model.Node (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E))
    (ht : 0 ≤ t) (hsel : rho.ownKey v ∈ rho.sel .poll)
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    (hd : (nd.st.1 hn).envelope.fgDue = false)
    (h : deliveryTag (engineTickCuts S epochOf rho hn v t nd) = none) :
    engineTickCuts S epochOf rho hn v t nd = [] := by
  rw [engineTickCuts_eq] at h ⊢
  split at h
  · rename_i hw
    rw [ite_eq_left hw, dutiesGossipCuts_eq]
    rw [dutiesGossipCuts_eq] at h
    obtain ⟨hds, hg⟩ := no_admission_append S hn h
    dsimp only
    rw [releaseCuts_eq_nil_of_no_admission S epochOf rho hn _ _ _ hg, List.append_nil]
    have hprop : (skeleton (pubOf E) S.vote).proposeAt t = [] := by
      rcases Goldilocks.Simulation.Skeleton.proposeAt_cases (skeleton (pubOf E) S.vote) t with
        ⟨he, _⟩ | ⟨s, _, _, hs⟩
      · exact he
      · apply (hp _).elim
        rw [hs, ← Goldilocks.Simulation.slotTime_eq S hn s]
        exact (S.params (pubOf E) hn).toParams.slotTime_public s
    have hlist : (protoOf
        (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t =
        [.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
          .poll t.toNat, .poll t.toNat] := by
      change (skeleton (pubOf E) S.vote).duties t = _
      simp only [Skeleton.duties, Skeleton.stepAt, skeleton, ht, ite_true,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]
      simp only [List.nil_append]
      rw (config := { transparency := .default }) [hprop]
      rfl
    refine privateDuties_eq_nil_of_no_admission S epochOf rho hn v _
      ((protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).duties t) ?_
          hsel ?_
          ?_ hds
    · rw [hlist]
      intro d hm
      change d ∈ ([.poll t.toNat, .poll t.toNat, .pollPropose t.toNat,
        .poll t.toNat, .poll t.toNat] : List (ShapeDuty S.vote.Kind)) at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩
    · exact hp
    · exact hd
  · rename_i hw
    rw [ite_eq_right hw]

theorem timedPrivateTick_has_admission (hv : rho.ExecutionValid) {v : V} {i : Nat} {t : Time}
    (he : rho.events[i]? = some (.tick v t))
    (hp : ¬ (S.params (pubOf E) hn).toParams.IsPublic t)
    (hne : timedCutsAt S epochOf rho hn v i ≠ []) :
    ∃ tag, deliveryTag ((timedCutsAt S epochOf rho hn v i).map Prod.snd) = some tag := by
  apply Option.ne_none_iff_exists'.mp
  intro h
  have hl := timedCutsAt_labels S epochOf rho hn he
  change (timedCutsAt S epochOf rho hn v i).map Prod.snd = _ at hl
  rw [hl, engineEventCuts_tick] at h
  simp only [Model.Event.node, ite_true] at h
  have hz := enginePrivateTick_eq_nil_of_no_admission S epochOf rho hn v t _
    (hv.in_horizon _ (List.mem_of_getElem? he)).1 (engine_poll_selected S epochOf rho hv v)
    hp (engine_outbox_due S epochOf rho hn hv v i).2 h
  have hmap : (timedCutsAt S epochOf rho hn v i).map Prod.snd = [] := by
    rw [hl, engineEventCuts_tick]
    simp only [Model.Event.node, ite_true, hz]
  exact hne (List.map_eq_nil_iff.mp hmap)

end Consensus.Goldilocks.Dynasty.Simulation
end

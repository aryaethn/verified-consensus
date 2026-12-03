module
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Blocked
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Tick
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # What the engine steps keep

The engine steps keep the shape of a node's output queue (`OutAc`, with the delivery queue
emptied by `.receive`), and grow its `seen`. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Consensus.EpbsGoldilocks.Family

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

/-! ## The output queue along engine steps -/

theorem releaseAll_keeps (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) : Keeps nd.st (releaseAll (Pr ep E) rho.hash k nd cs).1.st := by
  induction cs generalizing nd with
  | nil => exact Keeps.refl _
  | cons c cs ih =>
    unfold releaseAll
    split
    · exact (keeps_recordOwn nd.st c (digests rho.hash c)).trans
        (ih ⟨(Pr ep E).recordOwn nd.st c (digests rho.hash c), nd.seen ++ [c]⟩)
    · exact ih nd

/-- One duty: `OutAc` is kept; the delivery queue is kept, except that a running `.receive`
empties it. -/
theorem dutyStep_queues (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E))
    (hO : OutAc nd.st) :
    OutAc (rho.dutyStep v nd d).1.st ∧
      ((∀ t, d ≠ .receive t) → (rho.dutyStep v nd d).1.st.inbox = nd.st.inbox) ∧
      (∀ t, d = .receive t → rho.ownKey v ∈ rho.sel ((Pr ep E).role d) →
        (rho.dutyStep v nd d).1.st.inbox = []) ∧
      (rho.ownKey v ∉ rho.sel ((Pr ep E).role d) → (rho.dutyStep v nd d).1 = nd) := by
  rw [Run.dutyStep_eq]
  by_cases hs : rho.ownKey v ∈ rho.sel ((Pr ep E).role d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hR := keeps_iff.mp (releaseAll_keeps rho (rho.ownKey v)
      (rho.signedCandidate v d ((Pr ep E).act nd.st d).2) ⟨((Pr ep E).act nd.st d).1, nd.seen⟩)
    by_cases hr : ∃ t, d = .receive t
    · obtain ⟨t, rfl⟩ := hr
      obtain ⟨-, h2, h3⟩ := act_receive nd.st t
      exact ⟨hR.2.2 h3, fun h => absurd rfl (h t), fun _ _ _ => hR.2.1.trans h2,
        fun h => absurd hs h⟩
    · push Not at hr
      have hk := keeps_iff.mp (keeps_act nd.st hr)
      exact ⟨hR.2.2 (hk.2.2 hO), fun _ => hR.2.1.trans hk.2.1, fun t h => absurd h (hr t),
        fun h => absurd hs h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact ⟨hO, fun _ => rfl, fun _ _ h => absurd h hs, fun _ => rfl⟩

/-! ## `seen` only grows along engine steps -/

theorem seen_releaseAll (k : Key (pubOf E)) (cs : List (Pr ep E).Object)
    (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (releaseAll (Pr ep E) rho.hash k nd cs).1.st.seen := by
  induction cs generalizing nd with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    unfold releaseAll
    split
    · exact fun w hw => ih _ (seen_recordOwn nd.st c _ hw)
    · exact ih nd

theorem seen_dutyStep (v : V) (d : (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (rho.dutyStep v nd d).1.st.seen := by
  rw [Run.dutyStep_eq]
  split
  · exact fun w hw => seen_releaseAll rho _ _ ⟨_, nd.seen⟩ (seen_act nd.st d hw)
  · exact fun _ h => h

theorem seen_runDuties (v : V) (ds : List (Pr ep E).Duty) (nd : Model.Node (Pr ep E)) :
    nd.st.seen ⊆ (rho.runDuties v nd ds).1.st.seen := by
  induction ds generalizing nd with
  | nil => exact fun _ h => h
  | cons d ds ih =>
    rw [Run.runDuties_cons]
    exact fun w hw => ih _ (seen_dutyStep rho v d nd hw)

theorem seen_tick (nd : Model.Node (Pr ep E)) (v : V) (t : Time) :
    nd.st.seen ⊆ (rho.tick nd v t).1.st.seen := by
  cases hw : E.awake v t
  · rw [Run.tick_of_asleep rho nd v t hw]; exact fun _ h => h
  · rw [Run.tick_of_awake rho nd v t hw]
    exact fun w hw => seen_releaseAll rho _ _ _ (seen_runDuties rho v _ ⟨_, nd.seen⟩ hw)

theorem seen_deliver (nd : Model.Node (Pr ep E)) (v : V) (o : (Pr ep E).Object) (t : Time) :
    nd.st.seen ⊆ (rho.deliver nd v o t).1.st.seen := by
  rw [Run.deliver_eq]
  exact fun w hw => seen_releaseAll rho _ _ _ (seen_runDuties rho v _ ⟨_, nd.seen ++ [o]⟩ hw)


end Consensus.EpbsGoldilocks.FGProjection.Calls

end

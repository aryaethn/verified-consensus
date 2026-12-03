module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Blocked
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Held
public import ConsensusLean.Lemmas.Model.Candidates

public section

/-! # What the engine steps keep

The engine steps grow a node's `seen`. -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Goldilocks Model Consensus.EpbsGoldilocks.Family

variable {V : Type} [Fintype V] {ep : EpbsParams} {E : Env V}
  (rho : Model.Run (epbsFamily ep) E)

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

module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.LocalAdmission
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedFGRun
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Pool membership comes from an earlier actual processing cut, including
accepted block payloads. Queue emission does not create a new admission. -/
theorem nativeFGTrace_pooled_processed (y : Fin (Fintype.card V)) (k : Nat)
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ ((nativeFGTrace S epochOf rho hn).state y k).1.atts) :
    ∃ j < k, (nativeFGTrace S epochOf rho hn).ProcessAt y j a := by
  classical
  induction k with
  | zero =>
    rw [Trace.state, nativeFGTrace_eq] at ha
    dsimp only at ha
    rw [nativeTrace_init_eq] at ha
    change a ∈ ([] : List (FG.Att (Fintype.card V))) at ha
    cases ha
  | succ k ih =>
    by_cases hold : a ∈ ((nativeFGTrace S epochOf rho hn).state y k).1.atts
    · obtain ⟨j, hj, hp⟩ := ih hold
      exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
    · rw [Trace.state] at ha
      split at ha
      · rename_i h
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h.2
        have hs := nativeFGTrace_exec S epochOf rho hn hl
        rw [h.1] at hs
        rcases fgStep_new_attestation_origin hs hold ha with he | ⟨B, he, hm⟩
        · subst l
          exact ⟨k, Nat.lt_succ_self k, .attestation a, ⟨h.1, hl⟩,
            List.mem_singleton_self _⟩
        · subst l
          exact ⟨k, Nat.lt_succ_self k, .block B true, ⟨h.1, hl⟩, hm⟩
      · exact (hold ha).elim

/-- The native pool's processing witness is usable by the projected service
interface without changing its cut index. -/
theorem projectedTrace_pooled_processed (y : Fin (Fintype.card V)) (k : Nat)
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ ((projectedTrace S epochOf rho hn).state y k).fg.atts) :
    ∃ j < k, (projectedTrace S epochOf rho hn).ProcessAttAt y j a := by
  have ha' : a ∈ ((nativeFGTrace S epochOf rho hn).state y k).1.atts := by
    rw [nativeFGTrace_state]
    rw [projectedTrace_state, project_eq] at ha
    exact ha
  obtain ⟨j, hj, l, hc, hm⟩ := nativeFGTrace_pooled_processed S epochOf rho hn y k ha'
  have hc' := (projectedTrace_callAt S epochOf rho hn y j (.fg l)).mpr
    ((nativeFGTrace_callAt S epochOf rho hn y j l).mp hc)
  refine ⟨j, hj, ?_⟩
  cases l with
  | attestation b =>
    have he : a = b := List.mem_singleton.mp hm
    subst b
    exact Or.inl hc'
  | attest B signed => cases hm
  | block B accepted =>
    cases accepted with
    | false => cases hm
    | true => exact Or.inr ⟨B, hc', hm⟩

/-- Pool membership at an engine boundary recovers a genuine earlier
processing cut on the common native index carrier. -/
theorem pooled_attestation_processed_before (v : V) (i : Nat)
    {a : FG.Att (Fintype.card V)}
    (ha : a ∈ (stateAt S epochOf rho hn v i).fg.atts) :
    ∃ k < nativeCutMap S epochOf rho hn i,
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a := by
  apply projectedTrace_pooled_processed S epochOf rho hn (rho.ownKey v)
  rw [projectedTrace_state_boundary, project_eq]
  simpa only [Model.Run.ownKey, rho.key.apply_symm_apply, AsChainShape.State.node] using ha

/-- Earlier pooled rows retain their original processing clock, bounded by
the actual boundary event rather than by a fabricated receipt time. -/
theorem pooled_attestation_processed_before_deadline (hv : rho.ExecutionValid)
    {v : V} {i : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[i]? = some e) {a : FG.Att (Fintype.card V)} {d : Time}
    (ha : a ∈ (stateAt S epochOf rho hn v i).fg.atts) (hd : e.time < d) :
    ∃ k < nativeCutMap S epochOf rho hn i,
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey v) k a ∧
      (projectedTrace S epochOf rho hn).time k < d := by
  obtain ⟨k, hk, hp⟩ := pooled_attestation_processed_before S epochOf rho hn v i ha
  have hl : ∃ c, (nativeTrace S epochOf rho hn).label k = some c := by
    rcases hp with hp | ⟨B, hp, _⟩
    · exact ⟨_, ((projectedTrace_callAt S epochOf rho hn _ _ _).mp hp).2⟩
    · exact ⟨_, ((projectedTrace_callAt S epochOf rho hn _ _ _).mp hp).2⟩
  obtain ⟨c, hc⟩ := hl
  obtain ⟨j, q, f, hf, heq, ht, _⟩ := nativeTrace_time_event S epochOf rho hn hv hc
  have hji : j < i := by
    by_contra hnlt
    have hm := nativeCutMap_mono S epochOf rho hn (Nat.le_of_not_gt hnlt)
    omega
  have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv hf he hji
  refine ⟨k, hk, hp, ?_⟩
  rw [projectedTrace_time, ht]
  exact (horder.elim le_of_lt (fun h => h.1.le)).trans_lt hd

end Consensus.Goldilocks.Dynasty.Simulation

end

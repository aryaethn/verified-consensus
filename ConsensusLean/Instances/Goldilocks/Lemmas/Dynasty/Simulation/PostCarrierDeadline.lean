module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierDeadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.CarrierStamp

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape Goldilocks.Simulation
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Source holdings after an event include that event's own acceptances.
Their time is bounded by the source event, not by the next event's clock. -/
theorem post_held_nativeACTrace_before (hv : rho.ExecutionValid) {v : V} {a : Nat}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) {D : Time} (hD : ea.time < D)
    (B : Blk (S.params (pubOf E) hn))
    (hg : B.root ≠ (S.params (pubOf E) hn).genesisRoot)
    (hb : B ∈ (stateAt S epochOf rho hn v (a + 1)).fg.tree) :
    ∃ k < nativeCutMap S epochOf rho hn (a + 1),
      (nativeACTrace S epochOf rho hn).AcceptAt (rho.ownKey v) k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨i, hia, k, t, hk⟩ := held_accepted_before S epochOf rho hn v (a + 1) B hg hb
  cases hi : rho.events[i]? with
  | none =>
    rw [timedCutsAt_none S epochOf rho hn v hi] at hk
    cases hk
  | some e =>
    have hmem := List.mem_of_getElem? hk
    have hnode := timedCutsAt_node S epochOf rho hn hi hmem
    have hclock := timedCutsAt_clock S epochOf rho hn hv hi hnode hmem
    have htime : e.time ≤ ea.time := by
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hia)) with hlt | rfl
      · exact (Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt
          rho hv hi hea hlt).elim le_of_lt (fun h => h.1.le)
      · rw [hea] at hi
        cases hi
        exact le_rfl
    have hk' : (timedCutsAt S epochOf rho hn e.node i)[k]? = some (t, .fg (.block B true)) := by
      rwa [hnode]
    have h := accepted_nativeACTrace_before S epochOf rho hn hi hk' hia
      ((hclock.le.trans htime).trans_lt hD)
    simpa only [hnode] using h

/-- A post-publication source universe reaches every later native reader
call. The publication event is strictly before the deadline; no next event
before the deadline is required, including for self-service. -/
theorem post_carrier_service_before_native_call (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {d t D : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hh : rho.log.Held rho.point (rho.key y) o d) (hdD : d < D)
    {c : Cut (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeTrace S epochOf rho hn).CallAt y j c)
    (hread : D ≤ (nativeTrace S epochOf rho hn).time j)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  obtain ⟨r, q, e, he, hj, ht, _, _⟩ := nativeTrace_time_event S epochOf rho hn hv hcall.2
  have hDe : D ≤ e.time := by
    rwa [ht] at hread
  have har : a < r := by
    by_contra hnlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt hnlt) with hlt | rfl
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hea hlt
      exact (not_lt_of_ge (hDe.trans (horder.elim le_of_lt (fun h => h.1.le)))
        hsourceTime).elim
    · rw [he] at hea
      cases hea
      exact (not_lt_of_ge hDe hsourceTime).elim
  have hrj : nativeCutMap S epochOf rho hn r ≤ j := hj ▸ Nat.le_add_right _ _
  apply carrier_service_reader_accepts_before_of_own S epochOf rho hn hv v (a + 1)
    he ho hd hs hh hdD hDe ha hrj _ hU hsrc hreader hFB
  intro hvy
  have hb := carrier_decoded_child_held S epochOf rho hn hv v (a + 1) ho (.refl _) hd
  have hg := held_positive_nonGenesis S epochOf rho hn v (a + 1) hb hs
  obtain ⟨k, hk, hac, ht⟩ := post_held_nativeACTrace_before S epochOf rho hn hv
    hea hsourceTime B hg hb
  refine ⟨k, hk.trans_le ((nativeCutMap_mono S epochOf rho hn
    (Nat.succ_le_of_lt har)).trans hrj), ?_, ht⟩
  simpa only [hvy, Model.Run.ownKey, rho.key.symm_apply_apply] using hac

/-- The AC-reader specialization retains the same native carrier service. -/
theorem post_carrier_service_before_call (hv : rho.ExecutionValid)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {d t D : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hh : rho.log.Held rho.point (rho.key y) o d) (hdD : d < D)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    (ha : ∀ (i : Nat) (u : Time),
      rho.events[i]? = some (.deliver (rho.key y) o u) → t ≤ u)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  exact post_carrier_service_before_native_call S epochOf rho hn hv v a hea hsourceTime ho hd hs
    hh hdD ((nativeACTrace_callAt S epochOf rho hn _ _ _).mp hcall)
    ((nativeACTrace_time_eq S epochOf rho hn j) ▸ hread) ha hU hsrc hreader hFB

/-- Normal service of a published post-event carrier yields native acceptance
before the ready deadline. Receipt stamp bounds follow from native honesty,
so callers do not supply a separate causal-delivery assumption. -/
theorem post_published_carrier_ready_before_call (hv : rho.ExecutionValid)
    {g : Time} (hnet : rho.log.PSync rho.point g)
    (v : V) (a : Nat) {y : Fin (Fintype.card V)} {j : Nat} {t τ D c : Time}
    {ea : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (hea : rho.events[a]? = some ea) (hsourceTime : ea.time < D)
    {o : Wire (Fintype.card V) S.vote}
    (ho : CarrierBlocks (stateAt S epochOf rho hn v (a + 1)).fg.tree o)
    {B : Blk (S.params (pubOf E) hn)} {p : Option (Wire (Fintype.card V) S.vote)}
    (hd : decodeForward (S.params (pubOf E) hn) (Model.digests rho.hash o) o =
      some (rho.ownKey v, t, p, B))
    (hs : 0 < B.slot) (hrel : rho.releases v o τ)
    (hhonest : rho.point.HonestAt v τ) (hstamp : v ∉ rho.faultyAt t)
    (hhor : D ≤ rho.horizon) (hdelay : E.ΔAC ≤ c + 1)
    (hτ : τ ≤ D - E.ΔAC) (hstart : max 0 g + E.ΔAC ≤ D)
    (hready : rho.point.Ready c (rho.key y) D)
    {l : ACLabel (goldilocksNode (S.params (pubOf E) hn))}
    (hcall : (nativeACTrace S epochOf rho hn).CallAt y j l)
    (hread : D ≤ (nativeACTrace S epochOf rho hn).time j)
    {U : Set (Blk (S.params (pubOf E) hn))} (hU : Goldilocks.Coherent U)
    (hsrc : (stateAt S epochOf rho hn v (a + 1)).fg.tree ⊆ U)
    (hreader : ((nativeTrace S epochOf rho hn).state y j).fg.tree ⊆ U)
    (hFB : Goldilocks.Anc U ((nativeTrace S epochOf rho hn).state y j).fg.F B) :
    ∃ k < j, (nativeACTrace S epochOf rho hn).AcceptAt y k B ∧
      (nativeACTrace S epochOf rho hn).time k < D := by
  have hrow : ¬ rho.log.fgAtt o := by
    rw [forwardObj_of_decodeForward _ _ _ _ _ _ hd]
    change ¬ isFGAtt (forwardObj (S.params (pubOf E) hn) (rho.ownKey v) t p B)
    simp only [forwardObj, isFGAtt, IsAttObj, not_false_eq_true]
  have hh := publication_held_ready S epochOf rho hnet hrel hhonest hrow hhor
    hdelay hτ hstart hready
  apply post_carrier_service_before_call S epochOf rho hn hv v a hea hsourceTime ho hd hs hh
    (sub_lt_self D zero_lt_one) hcall hread _ hU hsrc hreader hFB
  intro i u he
  apply received_forward_stamp_le_of_stamp_at S epochOf rho hn hv
    (x := rho.ownKey v) he (.refl _)
  · simpa only [Model.Run.ownKey, rho.key.apply_symm_apply] using hstamp
  · exact hd

end Consensus.Goldilocks.Dynasty.Simulation

end

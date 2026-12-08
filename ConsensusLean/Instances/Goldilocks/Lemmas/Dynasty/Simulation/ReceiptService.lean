module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Network
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.AttestationReceipt
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.GenericPremises
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.NodeInventorySchedule

public section

namespace Consensus.Goldilocks.Dynasty.Simulation

open Shape Goldilocks.AsChainShape
open Consensus.Model (pubOf protoOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E)
  (hn : 1 ≤ Fintype.card V)

/-- Holding before a reader comes from an actual earlier release or receipt.
The release case cannot be replaced by a fictitious network delivery. -/
theorem held_before_origin (hv : rho.ExecutionValid) {w : V} {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) {o : Wire (Fintype.card V) S.vote} {d : Time}
    (hh : rho.log.Held rho.point w o d) (hd : d < e.time) :
    ∃ j < r, ∃ u ≤ d, (rho.SendsAt w j u ∧ o ∈ rho.releasesAt j) ∨
      rho.events[j]? = some (.deliver w o u) := by
  obtain ⟨u, hu, hs, _⟩ := hh
  have before {j : Nat} {f} (hf : rho.events[j]? = some f) (ht : f.time = u) : j < r := by
    by_contra hnlt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hnlt) with h | h
    · subst j
      rw [he] at hf
      cases hf
      exact (not_lt_of_ge hu (ht ▸ hd)).elim
    · have horder := Goldilocks.NodeAsChainShape.CanonicalTrace.keyLe_of_lt rho hv he hf h
      have hle : e.time ≤ f.time := horder.elim le_of_lt (fun h => h.1.le)
      exact (not_lt_of_ge (ht ▸ hle) (hu.trans_lt hd)).elim
  rcases hs with ⟨j, hj, ho⟩ | ⟨j, hj⟩
  · refine ⟨j, ?_, u, hu, Or.inl ⟨hj, ho⟩⟩
    rcases hj with hj | ⟨q, hj⟩ <;> exact before hj rfl
  · exact ⟨j, before hj rfl, u, hu, Or.inr hj⟩

/-- A network-held signed row is processed before the reader and within its
own processing-cut deadline. Own releases retain an explicit local-admission
obligation; received rows use the actual native handler, even if already held. -/
theorem held_attestation_deliveredBy (hv : rho.ExecutionValid)
    {w : V} {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) {a : FG.Att (Fintype.card V)}
    (hwf : a.WellFormed) {d τ ΔF : Time}
    (hh : rho.log.Held rho.point w (attObj (binding := S.vote) a) d)
    (hd : d < e.time) (hdeadline : d < τ + ΔF)
    (hown : ∀ j < r, ∀ u ≤ d, rho.SendsAt w j u →
      attObj (binding := S.vote) a ∈ rho.releasesAt j →
      ∃ k < nativeCutMap S epochOf rho hn r,
        (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
        (projectedTrace S epochOf rho hn).time k < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S epochOf rho hn r) τ ΔF a := by
  obtain ⟨j, hj, u, hu, horigin⟩ := held_before_origin S epochOf rho hv he hh hd
  have hp : ∃ k < nativeCutMap S epochOf rho hn r,
      (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
      (projectedTrace S epochOf rho hn).time k < τ + ΔF := by
    rcases horigin with ⟨hs, ho⟩ | hrecv
    · exact hown j hj u hu hs ho
    · exact received_attestation_before S epochOf rho hn hv hrecv hwf hj
        (hu.trans_lt hdeadline)
  obtain ⟨k, hk, ha, ht⟩ := hp
  exact ⟨k, hk.le, ha, ht.trans_le
    (RunTrace.self_add_le_deadline _ _ _ _ _)⟩

/-- End-to-end signed-row service from a real publication through the raw
network contract to native processing. Start, horizon, awake interval and the
strict deadline budget stay explicit, as does local admission on self release. -/
theorem publication_attestation_deliveredBy (hv : rho.ExecutionValid)
    {dl dlF : Time → Time} {cut : Time}
    (hnet : rho.log.Delivers rho.point dl dlF cut)
    {v w : V} {a : FG.Att (Fintype.card V)} {s b τ ΔF : Time}
    (hrel : rho.releases v (attObj (binding := S.vote) a) s)
    (hs : rho.point.HonestAt v s)
    (hrow : rho.log.fgAtt (attObj (binding := S.vote) a)) (hwf : a.WellFormed)
    (hsb : s ≤ b) (hcut : dlF b ≤ cut) (hhor : dlF b ≤ rho.point.horizon)
    (hh : rho.point.HonestAt w (dlF b)) (hawake : rho.point.AwakeOnClosed w b (dlF b))
    {r : Nat}
    {e : Model.Event V
        (protoOf (compiled (Shape.unweighted (AsChainShape.goldilocks S epochOf))) E).Object}
    (he : rho.events[r]? = some e) (hread : dlF b < e.time)
    (hdeadline : dlF b < τ + ΔF)
    (hown : ∀ j < r, ∀ u ≤ dlF b, rho.SendsAt w j u →
      attObj (binding := S.vote) a ∈ rho.releasesAt j →
      ∃ k < nativeCutMap S epochOf rho hn r,
        (projectedTrace S epochOf rho hn).ProcessAttAt (rho.ownKey w) k a ∧
        (projectedTrace S epochOf rho hn).time k < τ + ΔF) :
    (projectedTrace S epochOf rho hn).AttDeliveredBy (rho.ownKey w)
      (nativeCutMap S epochOf rho hn r) τ ΔF a := by
  exact held_attestation_deliveredBy S epochOf rho hn hv he hwf
    (hnet.fgAtts v _ s hrel hs hrow w b hsb hcut hhor hh hawake)
    hread hdeadline hown

end Consensus.Goldilocks.Dynasty.Simulation
